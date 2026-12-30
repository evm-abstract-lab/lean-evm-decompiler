import Decompiler.High.ArgumentPositions

/-!
Recover the occurrence tree expected by the physical site trace. An
outlined body owns the internal operation spans. The invocation owns
the leading prices, and the continuation follows the optional assignment
of the new buffer. Keep both coordinates for every declaration and call.
-/
namespace Decompiler.High.Positions
open EvmLang.High

abbrev Pair := Span × Span

structure Call where
  function : Nat
  location : Pair
  statements : Nat

structure Index where
  root : SpanIndex
  calls : Array Call := #[]

/-- The first price list is on the first argument. All later lists are
    on the corresponding expression in the declaration. Rebind only
    the internal syntax path used for local data-flow facts. -/
private def attach (path : Path) (meter body : SpanIndex) : Nat → SpanIndex
  | 0 => body
  | n+1 =>
    match meter with
    | .price f r a b next =>
      .price {f with reversePath := path} {r with reversePath := path}
        a b (attach path next body n)
    | _ => .missing

private structure Inside where
  remaining : Nat
  after : SpanIndex
  changesBuffer : Bool
  direct : Bool
  terminal : Bool
  choiceAt : Nat

/-- The final primitive stays at its call site. The argument and the
    prices immediately before it now occupy the function's last term. -/
private def finalOperand (statement : SpanIndex) : SpanIndex → SpanIndex
  | .price f r a b next => .price f r a b (finalOperand statement next)
  | term => group statement [term]

private structure State where
  pos : Nat := 0
  pending : List Outline.Replacement
  active : Option Inside := none
  links : Array Call := #[]

private structure Line where
  value : SpanIndex
  tail : SpanIndex
  state : State

private def line (path : Path) (defPos : SpanIndex) (within : Inside) (first : Option SpanIndex)
    (state : State) (e : EvmLang.High.Expr) (writes : Bool) : Line :=
  let price := defPos.child 0
  let fees := (Outline.Occurrences.unmeter e).1
  let body := if first.isSome || fees.isEmpty then price else price.afterMeter fees
  let payload := if writes then group body [body] else body
  let rhs := attach (0::path) (first.getD price) payload fees.length
  let dirty := writes || within.changesBuffer
  if within.remaining == 1 then
    let tail := if within.terminal then finalOperand within.after (defPos.child 1)
      else if dirty && !within.direct then within.after.child 1 else within.after
    ⟨rhs,tail,{state with active := none}⟩
  else
    let next := {within with remaining := within.remaining-1, changesBuffer := dirty}
    ⟨rhs,defPos.child 1,{state with active := some next}⟩

/-- The old outer charge is now on the read. The former guard
    payments are on its right operand, so they still follow the native
    operation. Restore one meter per checkpoint for the site walker. -/
private def accountGuard (path : Path) (test : SpanIndex) : SpanIndex → SpanIndex
  | .price f r first past next =>
    .price {f with reversePath := path} {r with reversePath := path}
      first past (accountGuard path test next)
  | last =>
    let cmp := test.child 0
    let condition := group cmp [cmp.child 0,last]
    group test [condition,test.child 1,test.child 2]

/-- A shared decoder returns (word, success). Its result words are in
    tuple slot zero. The caller owns the real REVERT. Restore each source
    guard before its continuation, with the guard and failure prices still
    pointing into the helper, in the same lexical payment order. -/
private def checkedBody (failure : SpanIndex) (path : Path) (index : SpanIndex) :
    EvmLang.High.Expr → SpanIndex
  | .meter fs source =>
    attach path index (checkedBody failure (0::path) (index.afterMeter fs) source) fs.length
  | .bind _ _ _ body =>
    group index [index.child 0,checkedBody failure (1::path) (index.child 1) body]
  | .branch _ a b => group index [index.child 0,
    checkedBody failure (1::path) (index.child 1) a,
    checkedBody failure (2::path) (index.child 2) b]
  | .seq (.meter fs (.branch _ _ exit)) tail =>
    let check := index.afterMeter fs
    let rejected := checkedBody failure (2::0::0::path) (check.child 1) exit
    let decision := group check [check.down [0,0],.missing,rejected]
    group index [attach (0::path) index decision fs.length,
      checkedBody failure (1::path) (check.child 2) tail]
  | .apply "revert" .. => failure
  | _ => index.child 0
termination_by structural e => e

/-- The index update owns the back-edge prices. The last private
    assignment installs the next image before the implicit repetition. -/
private def indexLines (path : Path) (pos : SpanIndex) (fs : List Fee) :
    List Outline.Line → SpanIndex × SpanIndex
  | [] =>
    let update := pos.child 0
    let paid := update.child 0
    let value := if fs.isEmpty then paid else paid.afterMeter fs
    (attach path paid value fs.length,group pos [group update [value],pos.child 1])
  | line::rest =>
    let first := pos.child 0
    let value := if line.fees.isEmpty then first else first.afterMeter line.fees
    let rhs := if line.name.isSome then value else group value [value]
    let (tail,update) := indexLines (1::path) (pos.child 1) fs rest
    (group pos [attach (0::path) first rhs line.fees.length,tail],update)

/-- Rebuild the source branch under its while test. Inverted comparisons
    keep the original operand paths. An explicit negation has one extra
    layer, while a returned index now sits outside the loop. -/
private def indexHead (path : Path) (head : SpanIndex) (source : EvmLang.High.Expr)
    (imageOnly : Bool) : SpanIndex :=
  match Outline.IndexLoop.parse? source with
  | none => .missing
  | some ⟨p,_⟩ =>
    let loop := head.down [1,0]
    let meter := loop.child 0
    let test := if p.checks.isEmpty then meter else meter.afterMeter p.checks
    let condition := if (Outline.IndexLoop.gate p.onTrue p.test).wrapped then
        match test.child 0 with
        | .node _ _ children => group test children
        | _ => test
      else test
    let atTest := 0::0::1::path
    let go := if p.onTrue then 2 else 1
    let exit := head.down [1,1]
    let done := group exit [if imageOnly then .missing else exit.child 0]
    let (step,update) := indexLines (go::0::atTest) (loop.child 1) p.prices p.lines
    let arms := if p.onTrue then [done,step] else [step,done]
    let check := attach atTest meter (group test (condition::arms)) p.checks.length
    group head [head.down [0,1],group loop [group loop [check,update]]]

/-- Restore the source loop tree without manufacturing a second
    tuple. The grouped advance prices stay before the first assignment,
    but each ADD or SUB links to its own right-hand side. Only a
    standalone helper still materializes the three returned words. -/
private def wordHead (path : Path) (head call : SpanIndex) (source : EvmLang.High.Expr)
    (standalone : Bool) : SpanIndex :=
  match Outline.WordLoop.parse? source with
  | none => .missing
  | some p =>
    let seed := group call [call.child 1,call.child 2,call.child 3]
    let loop := head.down [1,0]
    let meter := loop.child 0
    let test := meter.afterMeter (p.template.guard.map Fee.fixed)
    let atTest := 0::0::1::path
    let payload := loop.child 1
    let write := payload.child 1
    let moves := write.child 1
    let first := (moves.child 0).afterMeter (p.template.advance.map Fee.fixed)
    let second := moves.down [1,0]
    let third := moves.down [1,1]
    let terms := group moves [first.child 0,second.child 0,third.child 0]
    let step := attach (1::1::2::0::atTest) (moves.child 0) terms p.template.advance.length
    let copy := group payload [payload.child 0,group write [write.child 0,step]]
    let result := if standalone then head.down [1,1] else .missing
    let gate := attach atTest meter (group test [test,group result [result],copy]) p.template.guard.length
    let update := group moves [first,group second [second,group third [third,.missing]]]
    group head [seed,group loop [group loop [gate,update]]]

/-- Each source byte write has become a private binding in its
    original arm. Rebuild the setter node for the physical site walker.
    The appended image has no source operation or charge of its own. -/
private def imageArm (path : Path) (pos : SpanIndex) : EvmLang.High.Expr → SpanIndex
  | .bind _ _ rhs tail | .seq rhs tail =>
    let (fees,body) := Outline.Occurrences.unmeter rhs
    let price := pos.child 0
    let value := if fees.isEmpty then price else price.afterMeter fees
    let moved := match body with | .setBuffer _ => group value [value] | _ => value
    let first := attach (0::path) price moved fees.length
    group pos [first,imageArm (1::path) (pos.child 1) tail]
  | .meter fees last =>
    attach path pos (imageArm (0::path) (pos.afterMeter fees) last) fees.length
  | .tuple _ | .literal .unit => pos
  -- A bare word is the first result. The appended byte image is
  -- private to the helper and must not receive that word's source.
  | _ => pos.child 0

/-- The source was one straight-line block. Visit each original
    expression at its owning declaration and omit the private return
    tuple inserted between them. -/
private def splice (tail : SpanIndex) : Nat → SpanIndex → SpanIndex
  | 0,_ => tail
  | n+1,head => group head [head.child 0,splice tail n (head.child 1)]

/-- Keep the arity of a shortened statement. The later traversal
    uses the original unit arm to put the failure back on its side. -/
private def checkedTest (branch test : SpanIndex) : SpanIndex :=
  match branch with
  | .node _ _ [_,exit] => group branch [test,exit]
  | _ => group branch [test,branch.child 1,branch.child 2]

private def relocated (defs : Array Helper) (path : Path) (pos : SpanIndex)
    (st : State) (statement : @& EvmLang.High.Expr) (e : EvmLang.High.Expr) (writes : Bool) :
    Option Line := do
  if let some within := st.active then
    if within.choiceAt == st.pos then
      -- Both original arms and the single join price belong to this
      -- declaration. Skip the arm-local sites exactly once.
      let (fees,raw) := Outline.Occurrences.unmeter e
      let .branch _ yes no := raw | none
      -- The enclosing binding counts the source words. The helper's
      -- extra byte result has no physical operation of its own.
      let .bind false names .. := statement | none
      let p ← Outline.ImageChoice.propose? names.length raw
      let price := pos.child 0
      let head := price.afterMeter fees
      let branch := 0::0::path
      let choice := group head [head.child 0,imageArm (1::branch) (head.child 1) yes,
        imageArm (2::branch) (head.child 2) no]
      let rest := {within with remaining := within.remaining-p.span,changesBuffer := true,choiceAt := 0}
      return ⟨attach (0::path) price choice fees.length,pos.child 1,
        {st with pos := st.pos+p.span-1,active := some rest}⟩
    return line path pos within none st e writes
  let edit::pending := st.pending | none
  if let .account i := edit then
    guard (i+1 == st.pos)
    let test := pos.child 0
    let compare := test.child 0
    let meter := accountGuard (0::1::path) test (compare.child 1)
    -- Pre-read AND evidence is indexed by the original binding path.
    -- Its price now sits two levels deeper on the left of the test.
    let read := compare.child 0
    let fees := (Outline.Occurrences.unmeter e).1
    let atRead := if fees.isEmpty then read else attach (0::path) read (read.afterMeter fees) fees.length
    return ⟨atRead,group pos [meter,pos.child 1],{st with pending}⟩
  let .call site := edit | none
  guard (site.first + 1 == st.pos)
  let helper ← defs[site.function]?
  let head := helper.root
  if let .lastIndex middleWidth gate := site.form then
    -- The result tuple owns both the nonempty check and the predecessor.
    -- All three charges and the actual failure remain at the use.
    let call := pos.child 0
    let loc ← firstSpan call
    let body := helper.atCall call
    let nonempty := body.down [1,0]
    let previous := body.down [1,1]
    let front := (Outline.Occurrences.unmeter e).1
    let price := call.child 0
    let middle := price.afterMeter front
    let finalPrice := middle.down (List.replicate middleWidth 0)
    let read := attach (0::path) price (body.child 0) front.length
    let derived := attach (0::1::path) middle previous middleWidth
    let branch := pos.down [1,0]
    let comparison := group nonempty [previous,nonempty.child 0]
    let test := checkedTest branch comparison
    let before := attach (0::1::1::path) finalPrice test gate
    let tail := group pos [derived,group (pos.child 1) [before,pos.down [1,1]]]
    return ⟨read,tail,{st with pending,links := st.links.push ⟨site.function,loc,site.count⟩}⟩
  if let .predicate width := site.form then
    -- The read and comparison belong to the helper. Both original
    -- price lists precede the first argument, and the caller retains
    -- the branch and both outcomes. The old sequence consumes its
    -- own cursor on the next visit.
    let branch := pos.child 0
    let call := branch.child 0
    let loc ← firstSpan call
    let body := helper.atCall call
    let price := call.child 0
    let front := (Outline.Occurrences.unmeter e).1
    let read := attach (0::path) price (body.child 0) front.length
    let check := checkedTest branch (body.child 1)
    let gate := attach (0::1::path) (price.afterMeter front) check width
    return ⟨read,group pos [gate,pos.child 1],{st with
      pending,links := st.links.push ⟨site.function,loc,site.count⟩}⟩
  if let .nested id count _ _ := site.form then
    let caller := pos.child 0
    let loc ← firstSpan caller
    let earlier ← defs[id]?
    let callee := helper.atCall caller
    let nested := earlier.atCall (callee.child 0)
    let source := splice (callee.child 1) count nested
    let next := {st with pending, links := st.links.push ⟨site.function,loc,site.count⟩}
    return line path source ⟨site.count,pos.child 1,false,false,false,0⟩ (some (caller.child 0)) next e writes
  if site.form == .imageChoice then
    let (fees,.branch _ yes no) := Outline.Occurrences.unmeter e | none
    -- With a scoped installation the first child is a binding, whose
    -- RHS is the invocation. A direct tuple call instead starts with a
    -- buffer leaf or a meter on that leaf.
    let inner := site.live.isEmpty || (pos.down [0,0] matches .node _ _ (_::_))
    let call := if inner then pos.down [0,0] else pos.child 0
    let loc ← firstSpan call
    let root := helper.atCall call
    let atChoice := if fees.isEmpty then 0::path else 0::0::path
    let choice := group root [root.child 0,imageArm (1::atChoice) (root.child 1) yes,
      imageArm (2::atChoice) (root.child 2) no]
    let next := {st with
      pending,pos := site.first + site.count,
      links := st.links.push ⟨site.function,loc,site.count⟩}
    let tail := if inner then pos.child 1 else pos.down [1,1]
    return ⟨attach (0::path) (call.child 0) choice fees.length,tail,next⟩
  if site.form == .forwarded then
    -- The actual size read and any prefix prices stay on argument zero.
    -- The strict copy and terminal prices are inside the declaration.
    let call := pos.child 0
    let loc ← firstSpan call
    let next := {st with pending,links := st.links.push ⟨site.function,loc,1⟩}
    return ⟨call.child 0,finalOperand pos head,next⟩
  if site.form == .wordSuffix || site.form == .wordWindow || site.form == .wordImage then
    -- The original loop and suffix form a single declaration, with
    -- one commit in the caller. Only the seed and prefix remain there.
    let imageOnly := site.form == .wordImage
    let call := if imageOnly then pos.down [0,0] else pos.child 0
    let loc ← firstSpan call
    let prices := call.child 0
    let head := if imageOnly then head else helper.atCall call
    let (fs,old) := Outline.Occurrences.unmeter e
    let source := wordHead (0::0::path) head call old false
    let amount := fs.length
    let next := {st with
      pending, pos := site.first+8,
      links := st.links.push ⟨site.function,loc,site.count⟩}
    let start := attach (0::path) prices source amount
    if imageOnly then return ⟨start,pos.child 1,next⟩
    return ⟨start,head.down [1,1],{next with active := some ⟨site.count-8,pos.child 1,true,false,false,0⟩}⟩
  if site.form == .selection || site.form == .checked ||
      site.form == .wordLoop || site.form == .indexLoop || site.form == .indexImage then
    let imageOnly := site.form == .indexImage
    let fees := (Outline.Occurrences.unmeter e).1
    let outer := if imageOnly then pos.down [0,0] else pos.child 0
    -- The direct call carries its nonempty prefix on argument zero.
    -- A nested call keeps the meter outside its installation block.
    let direct := if imageOnly then true
      else if site.form == .indexLoop then outer matches .node ..
      else if site.form == .checked then !fees.isEmpty && (outer matches .node ..)
      else site.form == .wordLoop && (outer matches .node _ _ [_,_,_,_])
    let prices := if direct then outer.child 0 else outer
    let value := if fees.isEmpty then outer else outer.afterMeter fees
    let nested := site.form == .wordLoop || site.form == .indexLoop || site.form == .checked
    let call := if direct then outer else if nested then value.child 0 else value
    -- The seed tuple still belongs to this caller. Only the loop
    -- resides in the function. Argument zero captures the byte image.
    let head := if site.inputs.isEmpty then head else helper.atCall call
    let head := if site.form == .wordLoop then
        wordHead (if fees.isEmpty then 0::path else 0::0::path) head call
          (Outline.Occurrences.unmeter e).2 true
      else if site.form == .indexLoop || imageOnly then
        indexHead (0::0::path) head (Outline.Occurrences.unmeter e).2 imageOnly
      else if site.form == .checked then
        let source := (Outline.Occurrences.unmeter e).2
        let caller := if direct then pos else value
        checkedBody (caller.down [1,0,2]) (if fees.isEmpty then 0::path else 0::0::path) head source
      else head
    let loc ← firstSpan call
    let next := {st with
      pending,pos := site.first + site.count,
      links := st.links.push ⟨site.function,loc,site.count⟩}
    let tail := if direct && !imageOnly then pos.down [1,1] else pos.child 1
    return ⟨attach (0::path) prices head fees.length,tail,next⟩
  let direct := site.live.isEmpty && site.form != .payload
  let call := if direct then pos.down [0,0] else pos.child 0
  let endAt := if site.form == .payload then pos else pos.child 1
  let loc ← firstSpan call
  let next := {st with pending, links := st.links.push ⟨site.function,loc,site.count⟩}
  -- Literal offsets have no free local names, but their argument
  -- spans belong to this caller just like those of captured words.
  let head := if site.inputs.isEmpty && site.form != .literalRead then head else helper.atCall call
  let atChoice := match site.form with
    | .imageChain width => st.pos + width
    | _ => 0
  return line path head ⟨site.count,endAt,false,direct,site.form == .payload,atChoice⟩ (some (call.child 0)) next e writes

/-- A single word argument introduces no bindings. Its primitive, the
    word itself, and all charges remain in the caller's projection. -/
private def packed (pos : SpanIndex) (st : State) : State := Id.run do
  let next := {st with pos := st.pos+1}
  let .call site::pending := st.pending | return next
  unless site.first == st.pos && site.form == .packing do return next
  let some loc := firstSpan (pos.child 0) | return next
  return {next with pending, links := st.links.push ⟨site.function,loc,1⟩}

/-- The original branch has children [test, yes, no]. Short-circuit
    syntax has [test, failure]. Restore the absent, unpriced unit slot
    before walking the source paths, keeping the actual failure span
    for both its helper invocation and the charges on the arguments. -/
private def branchArms (pos : SpanIndex) (yes no : EvmLang.High.Expr) : SpanIndex × SpanIndex :=
  match pos,yes,no with
  | .node _ _ [_,failure],.literal .unit,_ => (.missing,failure)
  | .node _ _ [_,failure],_,.literal .unit => (failure,.missing)
  | _,_,_ => (pos.child 1,pos.child 2)

private def afterGroup (first : Nat) : SpanIndex → SpanIndex
  | .price f r a b next =>
    if f.first == first then afterGroup first next else .price f r a b next
  | other => other

private def replyValue : SpanIndex → SpanIndex
  | p@(.price f ..) => afterGroup f.first p
  | p => p

/-- The former length binding owns its outer price group. The actual
    use of the captured length supplies its value and reading locations.
    Stop before the separate meter of the next operation. -/
private def replySample (path : Path) (start : Nat) (use : SpanIndex) : SpanIndex → SpanIndex
  | .price f r first past rest =>
    if f.first != start then .moved use else
      let reading := ((firstSpan use).map Prod.snd).getD r
      .price {f with reversePath := path} {reading with reversePath := path}
        first past (replySample path start use rest)
  | _ => .moved use

/-- Restore the assignment around each of the three image expressions. -/
private def replyOperand (path : Path) (store : Bool) : SpanIndex → SpanIndex
  | .price f r first past rest =>
    .price {f with reversePath := path} {r with reversePath := path}
      first past (replyOperand path store rest)
  | pos => if store then group pos [pos] else pos

/-- Each removed size read precedes a surviving binding. Its length
    operand is in the allocation's dynamic size, the packed header or
    the strict slice after the destination has been computed. -/
private def replyStatements (path : Path) (pos : SpanIndex) : Nat → SpanIndex
  | 0 => pos
  | i+1 =>
    let head := pos.child 0
    if i == 6 || i == 4 || i == 2 then
      match head with
      | .price f .. =>
        let next := replyValue head
        let use := if i == 6 then (replyValue next).down [2,0,1,0]
          else if i == 4 then (replyValue next).down [2,0]
          else (replyValue (pos.down [1,0])).down [2,2]
        let sample := replySample (0::path) f.first use head
        let tail := group pos [next,pos.child 1]
        group pos [sample,replyStatements (1::path) tail i]
      | _ => .missing
    else
      let write := i == 5 || i == 3 || i == 0
      let value := replyOperand (0::path) write head
      group pos [value,replyStatements (1::path) (pos.child 1) i]

private def replyDecision (path : Path) : SpanIndex → SpanIndex
  | .price f r first past next => .price {f with reversePath := path} {r with reversePath := path}
      first past (replyDecision (0::path) next)
  | choice => group choice [choice.child 0,choice.child 1,replyStatements (2::path) (choice.child 2) 8]

/-- The original two assignments share one call. Only the first size
    sample and its leading prices live in the caller. -/
private def replyCall? (defs : Array Helper) (path : Path) (pos : SpanIndex) (st : State) :
    Option (SpanIndex × SpanIndex × State) := do
  let .call site::pending := st.pending | none
  guard (st.active.isNone && site.first == st.pos && site.form == .replyBuffer)
  let defPos ← defs[site.function]?
  let call := pos.child 0
  let loc ← firstSpan call
  let next := {st with
    pending,pos := site.first + site.count,
    links := st.links.push ⟨site.function,loc,site.count⟩}
  return (call.child 0,replyDecision (0::1::path) defPos.root,next)

/-- The native exit is shared by both failures in the caller. The
    selected payload's own bindings and prices stay in its arm. -/
private def guardedFailure (path : Path) (exit pos : SpanIndex) : EvmLang.High.Expr → SpanIndex
  | .bind _ _ rhs tail =>
    let fees := (Outline.Occurrences.unmeter rhs).1
    let head := pos.child 0
    let value := if fees.isEmpty then head else head.afterMeter fees
    group pos [attach (0::path) head value fees.length,guardedFailure (1::path) exit (pos.child 1) tail]
  | .meter fs _ => attach path pos (group exit [pos.afterMeter fs]) fs.length
  | _ => group exit [pos]

private def guardedCall? (defs : Array Helper) (path : Path) (pos : SpanIndex)
    (st : State) (first last : EvmLang.High.Expr) :
    Option (SpanIndex × SpanIndex × SpanIndex × State) := do
  let .call site::pending := st.pending | none
  let .guarded err := site.form | none
  guard (st.active.isNone && site.first == st.pos)
  let (pre,.branch _ _ fail) := Outline.Occurrences.unmeter first | none
  let (post,.branch _ _ other) := Outline.Occurrences.unmeter last | none
  let gate ← defs[site.function]?
  let errors ← defs[err]?
  let call := pos.child 0
  let abort := pos.down [1,0,1]
  let bytes := abort.child 0
  let loc ← firstSpan call
  let payload ← firstSpan bytes
  let checked := gate.atCall call
  let test := checked.child 0
  let decision := checked.down [1,0]
  let out := checked.down [1,1]
  let result := pos.down [1,0,0]
  let onFirst := if pre.isEmpty then 2::0::path else 2::0::0::path
  let later := 0::1::1::path
  let onLast := if post.isEmpty then 2::later else 2::0::later
  let one := group checked [test,.missing,guardedFailure onFirst abort (errors.root.child 2) fail]
  let two := group result [result,.missing,guardedFailure onLast abort (errors.root.child 1) other]
  let next := {st with
    pending,pos := site.first + site.count,
    links := (st.links.push ⟨site.function,loc,site.count⟩).push ⟨err,payload,site.count⟩}
  return (attach (0::path) (call.child 0) one pre.length,decision,attach later out two post.length,next)

mutual
private def expand (defs : Array Helper) (path : Path) (pos : SpanIndex) (st : State) :
    EvmLang.High.Expr → SpanIndex × State
  | .literal _ | .var _ | .buffer | .nextIter => (pos,st)
  | statement@(.bind _ _ a b) | statement@(.seq a b) =>
    let ordinary := fun _ : Unit =>
      let state := {st with pos := st.pos+1}
      let writes := match (Outline.Occurrences.unmeter a).2 with | .setBuffer _ => true | _ => false
      let parts := match relocated defs path pos state statement a writes with
        | some entry => entry
        | none =>
          let (first,state) := expand defs (0::path) (pos.child 0) state a
          ⟨first,pos.child 1,state⟩
      let (tail,after) := expand defs (1::path) parts.tail parts.state b
      (group pos [parts.value,tail],after)
    match replyCall? defs path pos st with
    | none =>
      match b with
      | .bind false _ _ (.seq last more) =>
        match guardedCall? defs path pos st a last with
        | none => ordinary ()
        | some (first,middle,after,next) =>
          let (tail,state) := expand defs (1::1::1::path) (pos.down [1,1]) next more
          (group pos [first,group pos [middle,group (pos.child 1) [after,tail]]],state)
      | _ => ordinary ()
    | some (first,choice,afterCall) =>
      match b with
      | .bind _ _ _ rest =>
        let (tail,after) := expand defs (1::1::path) (pos.down [1,1]) afterCall rest
        (group pos [first,group pos [choice,tail]],after)
      | _ => ordinary ()
  | .meter fs e =>
    let (body,st) := expand defs (0::path) (pos.afterMeter fs) st e
    (attach path pos body fs.length,st)
  | .assign _ e | .setBuffer e | .exitLoop e | .loop _ e =>
    let (child,st) := expand defs (0::path) (pos.child 0) st e
    (group pos [child],st)
  | .andThen a b | .orElse a b | .forIn _ a b | .whileDo a b | .builder _ a b =>
    let (first,st) := expand defs (0::path) (pos.child 0) st a
    let (rest,st) := expand defs (1::path) (pos.child 1) st b
    (group pos [first,rest],st)
  | .branch c a b =>
    let (onTrue,onFalse) := branchArms pos a b
    let (test,st) := expand defs (0::path) (pos.child 0) st c
    let (yes,st) := expand defs (1::path) onTrue st a
    let (no,st) := expand defs (2::path) onFalse st b
    (group pos [test,yes,no],st)
  | .apply name fs xs =>
    if (Outline.Packing.parse? (.apply name fs xs)).isSome then (pos,packed pos st)
    else
      let (args,st) := expandList defs path pos 0 st xs
      (group pos args,st)
  | .tuple xs | .invoke _ xs =>
    let (args,st) := expandList defs path pos 0 st xs
    (group pos args,st)
termination_by structural e => e

private def expandList (defs : Array Helper) (path : Path) (pos : SpanIndex) (i : Nat) (st : State) :
    List EvmLang.High.Expr → List SpanIndex × State
  | [] => ([],st)
  | e::es =>
    let (first,st) := expand defs (i::path) (pos.child i) st e
    let (rest,st) := expandList defs path pos (i+1) st es
    (first::rest,st)
termination_by structural es => es
end

/-- A nested call occurs once in the text, before every message
    caller. Its operand spans are instantiated afresh per occurrence
    by relocated, so the first caller cannot capture later inputs. -/
private def innerCalls (defs : Array Helper) : Array Call := Id.run do
  let mut calls := #[]
  for defn in defs do
    let .bind false [_,_] (.invoke id _) _ := defn.fn.body | continue
    let some inner := defs[id]? | continue
    let some loc := firstSpan (defn.root.child 0) | continue
    calls := calls.push ⟨id,loc,count inner.fn.body⟩
  return calls
where
  count : EvmLang.High.Expr → Nat
    | .bind false [_] _ body => count body + 1
    | _ => 0

private def throughPrices (pos : SpanIndex) : Nat → SpanIndex
  | 0 => pos
  | n+1 => throughPrices (pos.child 0) n

private def wrapPrices (pos target : SpanIndex) : Nat → SpanIndex
  | 0 => target
  | n+1 => match pos with
    | .price f r first past next => .price f r first past (wrapPrices next target n)
    | .node f r _ => .node f r [target]
    | _ => .missing

/-- Restore the input tree expected by the original outlining trace.
    The deleted installation has no price. The actual image argument
    supplies its value span. Each price stays on its own physical token. -/
private def beforeImages (pos : SpanIndex) : Images.Trace → SpanIndex
  | .same => pos
  | .series a b => beforeImages (beforeImages pos b) a
  | .pair a b => group pos [beforeImages (pos.child 0) a,beforeImages (pos.child 1) b]
  | .branch c a b => group pos [beforeImages (pos.child 0) c,beforeImages (pos.child 1) a,
      beforeImages (pos.child 2) b]
  | .unary e => group pos [beforeImages (pos.child 0) e]
  | .meter n e =>
    let count := max 1 n
    wrapPrices pos (beforeImages (throughPrices pos count) e) count
  | .overlay n more =>
    let head := pos.child 0
    let image := (throughPrices head (max 1 n)).down [0,0]
    group pos [group image [image],group pos [head,beforeImages (pos.child 1) more]]
  | .handoff tuple n more =>
    let call := if tuple then pos.child 0 else pos.down [0,0]
    let image := throughPrices (call.child 0) (max 1 n)
    let tail := pos.child 1
    let rest := if tuple then
        group tail [tail.child 0,beforeImages (tail.child 1) more]
      else beforeImages tail more
    group pos [group image [image],group pos [pos.child 0,rest]]

def expandCalls (tree : Forest) (functions : List Func) : Option (EvmLang.High.Expr × List Outline.Replacement) → Index
  | none => ⟨tree.main,#[]⟩
  | some (body,sites) =>
    let defs := tree.functions.zipWith Helper.mk functions.toArray
    let (main,sites) := match sites with
      | .images trace::tail => (beforeImages tree.main trace,tail)
      | _ => (tree.main,sites)
    let (root,st) := expand defs [0] main {pending := sites,links := innerCalls defs} body
    ⟨root,st.links⟩

private def consumer : SpanIndex → SpanIndex
  | .moved use => consumer use
  | other => other

/-- Tracking keeps the statement layout but can replace a value with
    a literal or a live local. That local is a valid value origin. It
    cannot witness the arithmetic operation it replaced. Inspect only
    paths requested by the layout analysis, before scalar movement. -/
private def operationAt : EvmLang.High.Expr → List Nat → Option String
  | .apply op ..,[] => some op
  | .meter _ a,0::p | .setBuffer a,0::p | .assign _ a,0::p | .loop _ a,0::p
  | .exitLoop a,0::p | .branch a _ _,0::p => operationAt a p
  | .bind _ _ a b,i::p | .seq a b,i::p | .andThen a b,i::p | .orElse a b,i::p
  | .whileDo a b,i::p | .forIn _ a b,i::p | .builder _ a b,i::p =>
    if i == 0 then operationAt a p else if i == 1 then operationAt b p else none
  | .branch _ a _,1::p | .branch _ _ a,2::p => operationAt a p
  | .tuple xs,i::p | .apply _ _ xs,i::p | .invoke _ xs,i::p =>
    xs[i]?.bind (fun child => operationAt child p)
  | _,_ => none
termination_by structural _ p => p

/-- The codec roots the main body at zero and numbers declarations
    from one. A moved use retains the final operator's syntax span. -/
def finalOperation (doc : Document) (span : Span) : Option String := do
  let i::children := span.reversePath.reverse | none
  if i == 0 then return ← operationAt doc.body children
  let f ← doc.functions[i-1]?
  operationAt f.body children

/-- The use analysis stores reverse paths, with one node per attribute
    rather than one per individual price in an attribute. -/
def findSyntax (index : SpanIndex) (tracked : Option (EvmLang.High.Expr × EvmLang.High.Expr))
    (path : Path) : Option Pair := do
  let 0::children := path.reverse | none
  if let some (old,current) := tracked then
    if let some op := operationAt old children then guard (operationAt current children == some op)
  let result := children.foldl (fun here i => match consumer here with
    | .price f r a b next => afterGroup f.first (.price f r a b next)
    | atUse => atUse.child i) index
  firstSpan (consumer result)

end Decompiler.High.Positions
