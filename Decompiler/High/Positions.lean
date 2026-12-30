import Decompiler.High

namespace Decompiler.High.Positions

/-- Both projections enumerate spans in postorder. Keep one subtree for
    each completed child, so a move to the next expression visits just its
    immediate children, without hashing or copying every ancestor. -/
inductive SpanIndex where
  | missing
  /-- A checked earlier exit prevents entry into this continuation. -/
  | retired
  | moved (use : SpanIndex)
  /-- A window coordinate that is no longer an operand. Its last
      consumer is the packed payload, never a hidden gas digit. -/
  | window (formal reading : EvmLang.High.Span)
  /-- Preserve each packed field in the declaration. A removed binding
      that supplies the field still owns its actual caller argument. -/
  | field (formal reading : EvmLang.High.Span) (argument : SpanIndex)
  | wordStore (formal reading : EvmLang.High.Span) (image field : SpanIndex)
  | selected (taken : Bool) (arm : SpanIndex)
  | replayed (formal reading : EvmLang.High.Span) (children : List SpanIndex)
  | node (formal reading : EvmLang.High.Span) (children : List SpanIndex)
  | price (formal reading : EvmLang.High.Span) (first past : Nat) (next : SpanIndex)

private inductive Shape where
  | node (arity : Nat)
  | group (fees : List EvmLang.High.Fee)
  | swapped
  | negation

/-- Enumerate node arities in postorder as in the two projections.
    Keep the prices of grouped meters so each source step can select
    its own integer even if the neighboring prices are equal. -/
private def shapes (oriented : Bool) (tail : List Shape) : EvmLang.High.Expr → List Shape
  | .literal _ | .var _ | .buffer | .nextIter => .node 0::tail
  | .meter fs v =>
      let kind := match fs with
        | _::_ => Shape.group fs
        | _ => Shape.node 1
      shapes oriented (kind::tail) v
  | .assign _ v | .setBuffer v | .loop _ v | .exitLoop v => shapes oriented (.node 1::tail) v
  | .bind _ _ a b | .seq a b | .andThen a b | .orElse a b | .whileDo a b
  | .forIn _ a b | .builder _ a b => shapes oriented (shapes oriented (.node 2::tail) b) a
  | .branch c a b =>
    if oriented && FlipGuard.shouldFlip a b then
      -- Read the printed order. Recreate the original child order
      -- when the branch is complete. A complemented test keeps its
      -- two operands, whereas a logical negation adds a unary node.
      let arms := shapes oriented (shapes oriented (.swapped::tail) a) b
      shapes oriented (if (FlipGuard.inverseTest? c).isSome then arms else .negation::arms) c
    else shapes oriented (shapes oriented (shapes oriented (.node 3::tail) b) a) c
  | .tuple xs | .apply _ _ xs | .invoke _ xs => arguments (.node xs.length::tail) xs
where
  arguments (acc : List Shape) : List EvmLang.High.Expr → List Shape
    | [] => acc
    | e::es => shapes oriented (arguments acc es) e

/-- The VM consumes one fee per step. Split the single syntax span into
    matching locations without changing either public projection. -/
def dynamicEnd (text : ByteArray) (start stop : Nat) : Nat := Id.run do
  -- The canonical codec prints a dynamic fee as one application with
  -- flat operands. Its internal commas do not delimit checkpoints.
  for i in [start:min text.size stop] do
    if text[i]? == some 0x29 then return i+1
  return start

private def priceEnd (text : ByteArray) (start stop : Nat) : EvmLang.High.Fee → Nat
  | .fixed n => start+n.repr.utf8ByteSize
  | _ => dynamicEnd text start stop

private def priceIndex (text : ByteArray) (formal reading : EvmLang.High.Span) (fees : List EvmLang.High.Fee)
    (child : SpanIndex) : SpanIndex := Id.run do
  let mut start := formal.first+5
  let mut parts := []
  for fee in fees do
    let past := priceEnd text start formal.past fee
    if past ≤ start || past > formal.past then return .missing
    parts := (start,past)::parts
    start := past+2
  return parts.foldl (fun next (first,past) => .price formal reading first past next) child

private def collectChildren (acc : List SpanIndex) :
    Nat → List SpanIndex → List SpanIndex × List SpanIndex
  | n+1, tree::rest => collectChildren (tree::acc) n rest
  | _, rest => (acc,rest)

structure Forest where
  main : SpanIndex
  functions : Array SpanIndex

/-- All offsets and physical paths come from the published text.
    Earlier source passes still ask for operands in the original order. -/
def spanIndex (doc : EvmLang.High.Document) (out : DecompilerBase.Structured.Output)
    (oriented : Bool := false) : Forest := Id.run do
  let mut stack := []
  let text := out.text.toUTF8
  let kinds := doc.functions.foldr (fun f acc => shapes oriented acc f.body) (shapes oriented [] doc.body)
  for a in out.formalSpans, b in out.readingSpans, kind in kinds do
    match kind with
    | .negation => continue
    | .swapped =>
      let yes::no::test::rest := stack | return ⟨.missing,#[]⟩
      stack := SpanIndex.node a b [test,yes,no]::rest
    | .node n =>
      let (children,rest) := collectChildren [] n stack
      stack := SpanIndex.node a b children::rest
    | .group prices =>
      let child::rest := stack | return ⟨.missing,#[]⟩
      stack := priceIndex text a b prices child::rest
  return ⟨stack.headD .missing,stack.tail.reverse.toArray⟩

def SpanIndex.child : SpanIndex → Nat → SpanIndex
  | .replayed _ _ children, i | .node _ _ children, i => children[i]?.getD .missing
  | .price _ _ _ _ next,0 | .wordStore _ _ next _,0 => next
  | _, _ => .missing

def SpanIndex.down (index : SpanIndex) (steps : List Nat) : SpanIndex :=
  steps.foldl SpanIndex.child index

def SpanIndex.afterMeter (index : SpanIndex) (fees : List EvmLang.High.Fee) : SpanIndex :=
  match index with
  | .price .. => fees.foldl (fun pos _ => pos.child 0) index
  | _ => index.child 0

private structure Changes where
  cursor : Nat := 0
  todo : List Nat
  uses : Std.HashMap Nat (SpanIndex × Bool) := {}
  reductions : Simplify.Reduction.Sites := {}

private abbrev Aliases := Std.HashMap Nat Nat

/-- A second pass can move the entire right side of a binding. Look
    inside its new use when tracing an earlier operand, but keep the
    move at the root so the operation still owns its gas checkpoint. -/
private def usePosition : SpanIndex → SpanIndex
  | .moved use | .field _ _ use => use
  | pos => pos

/-- An eliminated copy has a use of its own. Keep a producer's
    direct consumer ahead of the consumer of a later copy, even
    when that copy is the first argument in the printed operation. -/
private def keepPrior (oldCopy newCopy : Bool) (prior current : Nat) : Bool :=
  if oldCopy == newCopy then prior ≤ current else newCopy

private theorem keepPrior_iff (oldCopy newCopy : Bool) (prior current : Nat) :
    keepPrior oldCopy newCopy prior current = true ↔
      (oldCopy = false ∧ newCopy = true) ∨ (oldCopy = newCopy ∧ prior ≤ current) := by
  cases oldCopy <;> cases newCopy <;> simp [keepPrior]

private def useSite (names : Aliases) (n : Nat) (pos : SpanIndex) (st : Changes)
    (throughCopy := false) : Changes :=
  match names[n]? with
  | some id =>
    -- A short constant may have several consumers. Prefer its first
    -- visible occurrence and never overwrite it with a deleted operand.
    let pos := usePosition pos
    match pos with
    | .window f r =>
      -- Any surviving direct reference has priority over this link.
      if f.first ≥ f.past || r.first ≥ r.past || st.uses.contains id then st
      else {st with uses := st.uses.insert id (pos,throughCopy)}
    | .node f r _ | .price f r .. =>
      if f.first ≥ f.past || r.first ≥ r.past then st
      else
        -- Inlined operands are visited on the way back through a
        -- binding. The first one seen can occur later in both texts.
        match st.uses[id]? with
        | some (.node prior ..,copy) | some (.price prior ..,copy) =>
          if keepPrior copy throughCopy prior.first f.first then st
          else {st with uses := st.uses.insert id (pos,throughCopy)}
        | none | some _ => {st with uses := st.uses.insert id (pos,throughCopy)}
    | _ => st
  | none => st

/-- All of the prices precede the first evaluated operand of the next
    statement. Separate the prefix again using its checked length. -/
private def splitPrices (pos : SpanIndex) (fees : List EvmLang.High.Fee) : SpanIndex × SpanIndex :=
  match pos with
  | .node f r [value,tail] => (value,.node f r [value.afterMeter fees,tail])
  | _ => (pos,pos.afterMeter fees)

/-- In the old occurrence tree a scalar has a meter and a value.
    Use the original price position and the *new* consuming position.
    With no consumer only the checkpoint remains. -/
private def atUse (path : EvmLang.High.Path) (pos : SpanIndex) (use : SpanIndex) : Nat → SpanIndex
  | 0 => .moved use
  | n+1 => match pos with
    | .price f r first past next => .price {f with reversePath := path} r first past (atUse path next use n)
    | .node f r [next] =>
      match next with
      | .node inner .. | .price inner .. =>
        .price {f with reversePath := path} r (f.first+5) (inner.first-2) (atUse path next use n)
      | _ => .missing
    | _ => .missing

def firstSpan (index : SpanIndex) : Option (EvmLang.High.Span × EvmLang.High.Span) :=
  match index with
  | .node f r _ | .price f r .. | .field f r _ | .wordStore f r .. | .window f r | .replayed f r _ => some (f,r)
  | _ => none

def group (pos : SpanIndex) (children : List SpanIndex) : SpanIndex :=
  match pos, children with
  -- Rebuilding a dead statement must not turn its proof of
  -- unreachability into an ordinary location lookup failure.
  | .retired,_ => .retired
  | .window ..,_ => pos
  | .replayed f r _,[c,a,b] => .replayed f r [c,a,b]
  | .wordStore f r _ field, [rhs] => .wordStore f r rhs field
  | _, _ =>
    match firstSpan pos with
    | some (f,r) => .node f r children
    | none => .missing

/-- Reconstruct the original shape of a moved operand at its actual
    use. An alignment owns the sum and mask. The sole surviving input
    is the argument of the ABI primitive. All fees stay at their
    original positions. -/
private def beforeReduction (st : Changes) (cursor : Nat) (pos : SpanIndex)
    (name : String) (args : List EvmLang.High.Expr) : SpanIndex := Id.run do
  if st.reductions.isEmpty then return pos
  if name == "cast" then
    -- Both old masks own the surviving cast. The numeric input
    -- still belongs to its original child, including after a move.
    let [.var i] := args | return pos
    let some .narrow := st.reductions[(cursor,i)]? | return pos
    return group pos [pos]
  let [a,b] := args | return pos
  if name == "+" || name == "-" then
    -- A folded offset is shared by both former literals. The inner
    -- arithmetic owns the result, and its input keeps its old path.
    let some (i,left) := (match a,b with
      | .literal _, .var i => some (i,true)
      | .var i, .literal _ => some (i,false)
      | _,_ => none) | return pos
    let some (.offset outer inner result) := st.reductions[(cursor,i)]? | return pos
    if outer != left then return pos
    let k := pos.child (if result then 0 else 1)
    let x := pos.child (if result then 1 else 0)
    let sub := group pos (if inner then [k,x] else [x,k])
    return group pos (if outer then [k,sub] else [sub,k])
  if name == "&" then
    for (operand,left) in [(a,true),(b,false)] do
      let .var i := operand | continue
      let some (.aligned sumFirst inputFirst) := st.reductions[(cursor,i)]? | continue
      if sumFirst != left then continue
      let sum := group pos (if inputFirst then [pos.child 0,.missing] else [.missing,pos.child 0])
      let mask := group pos [.missing]
      return group pos (if sumFirst then [sum,mask] else [mask,sum])
    return pos
  let some (i,first) := (match a,b with
    | .var i,.literal _ => some (i,true)
    | .literal _,.var i => some (i,false)
    | _,_ => none) | return pos
  let some edit := st.reductions[(cursor,i)]? | return pos
  let flag := fun t => group pos (if first then [group pos [t],.missing] else [.missing,group pos [t]])
  match edit with
  | .predicate => return flag pos
  | .negation => return flag (pos.child 0)
  | .narrow | .aligned .. | .offset .. => return pos

/-- Pure right sides have no bindings. Once the user's span is known,
    propagate its children backwards through earlier substitutions. -/
private def observeTerm (names : Aliases) (cursor : Nat) (pos : SpanIndex) (st : Changes) :
    EvmLang.High.Expr → Changes
  | .var n => useSite names n pos st
  | .apply name _ args => walk (beforeReduction st cursor pos name args) 0 st args
  | _ => st
where
  walk (node : SpanIndex) : Nat → Changes → List EvmLang.High.Expr → Changes
    | _, st, [] => st
    | i, st, x::xs => walk node (i+1) (observeTerm names cursor (node.child i) st x) xs

private def replaceAfter (path : EvmLang.High.Path) (index next : SpanIndex) : Nat → SpanIndex
  | 0 => next
  | n+1 => match index with
    | .retired => .retired
    | .price f r first past rest => .price {f with reversePath := path} r first past (replaceAfter path rest next n)
    | .node f r _ => .node f r [next]
    | _ => .missing

/-- Recover the operand of the old temporary and the exact assignment
    that consumed it. Prices on the spine are still at their own tokens. -/
private def resultSpans (path : EvmLang.High.Path) (pos : SpanIndex) :
    Track.TailAssign.Spine → SpanIndex × SpanIndex
  | .here => (pos.child 0,pos)
  | .choice yes fees =>
    -- The original pair was the result of this arm. Its two operands
    -- are now the right sides of the two consecutive assignments.
    let i := if yes then 1 else 2
    let priced := pos.child i
    let arm := if fees.isEmpty then priced else priced.afterMeter fees
    let args := group arm [(arm.child 0).child 0,((arm.child 1).child 0).child 0]
    let values := replaceAfter (i::path) priced args fees.length
    (group pos [pos.child 0,if yes then values else pos.child 1,
      if yes then pos.child 2 else values],arm)
  | .right rest =>
    let (old,write) := resultSpans (1::path) (pos.child 1) rest
    (group pos [pos.child 0,old],write)
  | .price fees rest =>
    let (old,write) := resultSpans (0::path) (pos.afterMeter fees) rest
    (replaceAfter path pos old fees.length,write)

def beforeUpdates (path : EvmLang.High.Path) (pos : SpanIndex) :
    Track.TailAssign.Trace → SpanIndex
  | .same => pos
  | .assignment spine =>
    let (old,write) := resultSpans (0::path) pos spine
    group pos [old,group write [write]]
  | .parallel header spine =>
    let (tail,writes) := resultSpans (1::0::0::path) (pos.child 1) spine
    let paid := pos.child 0
    let body := group pos [paid.afterMeter header,tail]
    group pos [replaceAfter (0::path) paid body header.length,writes]
  | .one t => group pos [beforeUpdates (0::path) (pos.child 0) t]
  | .price fees t =>
    replaceAfter path pos (beforeUpdates (0::path) (pos.afterMeter fees) t) fees.length
  | .pair l r =>
    group pos [beforeUpdates (0::path) (pos.child 0) l,beforeUpdates (1::path) (pos.child 1) r]
  | .branch c a b =>
    group pos [beforeUpdates (0::path) (pos.child 0) c,beforeUpdates (1::path) (pos.child 1) a,
      beforeUpdates (2::path) (pos.child 2) b]

/-- The second predicate was computed at the first site, while its
    jump and the charge for each arm remain on the second site. -/
private def repeated (p : SpanIndex) (yes no : SpanIndex) : SpanIndex :=
  match firstSpan p with
  | some (f,r) => .replayed f r [p.child 0,yes,no]
  | none => .missing

/-- A short-circuit test still has two physical comparisons. Put the
    bypassed zero on the deciding condition, the materialized bit on its
    comparison and the final zero test on the one remaining flag read. -/
private def beforeCondition (path : EvmLang.High.Path) (pos : SpanIndex)
    (site : Track.Condition.Site) : SpanIndex :=
  let value := pos.child 0
  let choice := value.afterMeter site.first
  let right := choice.child 1
  let rhs := if site.nested then right.child 1 else right
  let payload := rhs.afterMeter site.right
  let oldArm := 2::0::0::path
  let atWord := if site.nested then 1::oldArm else oldArm
  let packed := replaceAfter atWord rhs (group payload [payload]) site.right.length
  let restored := if site.nested then group right [right.child 0,packed] else packed
  let first := choice.child 0
  let select := group choice [first,first,restored]
  let next := pos.child 1
  let use := next.child 0
  let cond := use.afterMeter site.use
  let bit := cond.child 0
  let test := group cond [group bit [bit,bit],cond.child 1,cond.child 2]
  group pos [replaceAfter (0::path) value select site.first.length,
    group next [replaceAfter (0::1::path) use test site.use.length,next.child 1]]

/-- The original read and second jump still have separate payments.
    Both physical reads share the predicate's retained operand. The
    discarded failure arm has no reachable instruction in this loop. -/
private def repeatedHeader (path : EvmLang.High.Path) (step test : SpanIndex)
    (load : Track.WhileTest.Inlined) (r : Track.WhileTest.Rechecked) : SpanIndex :=
  let paid := if r.inOperand then step.child 0 else step
  let read := atUse (0::path) paid (test.down load.path) r.read.length
  let gate := paid.afterMeter r.read
  let cond := match firstSpan test with
    | some (f,v) => SpanIndex.replayed f v [test,.missing,.retired]
    | none => .missing
  let check := replaceAfter (0::1::path) gate cond r.test.length
  let first := gate.afterMeter r.test
  let tail := if r.inOperand then group step [first,step.child 1] else first
  group step [read,group step [check,tail]]

/-- Restore the lexical shape of both result pairs after expanding the
    actual helper calls. Only the price prefix is split off the next
    operand. Each inactive alternative has a separate conditional price. -/
def beforeChoices (path : EvmLang.High.Path) (pos : SpanIndex) : Track.Choice.Trace → SpanIndex
  | .same => pos
  | .withoutResults => .missing
  | .component first => group pos (if first then [pos,.missing] else [.missing,pos])
  | .series first last => beforeChoices path (beforeChoices path pos last) first
  | .condition site => beforeCondition path pos site
  | .field prices reverse =>
    -- Recover the removed binding. The field remains the first
    -- operand, while its old guard prefix now precedes the literal.
    let arm := pos.child 0
    let test := arm.child 0
    let cmp := test.child 0
    let field := cmp.child 0
    let fee := cmp.child 1
    let value := fee.afterMeter prices
    let left := group cmp (if reverse then [value,field] else [field,value])
    let cond := group test [left,test.child 1]
    let back := group arm [cond,arm.child 1,arm.child 2]
    let old := replaceAfter (0::1::path) fee back prices.length
    group pos [field,group pos [old,pos.child 1]]
  | .counter prices site =>
    -- A loop test still owns the original branch. Only the order of
    -- the exit and body has changed. Restore the separate prices of
    -- the entry, optional load and comparison at their original paths.
    let init := pos.child 0
    let block := init.afterMeter prices
    let loop := block.child 1
    let cond := loop.child 0
    let step := loop.child 1
    let inner := cond.afterMeter site.first
    let head := 0::0::1::0::0::path
    let branch := fun test => group test [test,group test [test.child 0],step.child 0]
    let old := match site.inlined with
      | some load =>
        let paid := inner.afterMeter load.fees
        let test := paid.afterMeter site.gate
        -- Keep both physical read prices when the predicate is shared.
        let value := if site.rechecked.isSome then
            atUse (0::0::head) inner (test.down load.path) load.fees.length
          else replaceAfter (0::0::head) inner (test.down load.path) load.fees.length
        let body := match site.rechecked with
          | some r => repeatedHeader (2::0::1::0::head) (step.child 0) test load r
          | none => step.child 0
        let children := [test,group test [test.child 0],body]
        let entered := match site.rechecked, firstSpan test with
          | some _, some (f,r) => SpanIndex.replayed f r children
          | _, _ => group test children
        let check := replaceAfter (1::0::head) paid entered site.gate.length
        group inner [value,check]
      | none =>
        if !site.nested then branch inner else
        let paid := inner.child 1
        let check := replaceAfter (1::0::head) paid (branch (paid.afterMeter site.gate)) site.gate.length
        group inner [inner.child 0,check]
    let write := step.child 1
    let body := group step [replaceAfter head cond old site.first.length,group write [write,write]]
    let before := group block [block.child 0,group loop [body]]
    group pos [replaceAfter (0::path) init before prices.length,pos.child 1]
  | .compare prices reverse sequenced =>
    -- The environment access still precedes all comparison charges.
    -- Recreate the original operand order and the scope of the test.
    let arm := if sequenced then pos.child 0 else pos
    let cmp := arm.child 0
    let field := cmp.child 0
    let fee := cmp.child 1
    let value := fee.afterMeter prices
    let old := group cmp (if reverse then [value,field] else [field,value])
    let test := group arm [old,arm.child 1,arm.child 2]
    let wherePaid := if sequenced then 0::1::path else 1::path
    let before := replaceAfter wherePaid fee test prices.length
    group pos [field,if sequenced then group pos [before,pos.child 1] else before]
  | .guards first second inside more =>
    -- One arm closes both failed tests. Keep each JUMPI on its own
    -- comparison, with the second price list on the right operand.
    -- Under a field binding the first prices precede the combined test.
    let root := pos.child 0
    let paid := if inside then root.child 0 else root
    let arm := if inside then root else paid.afterMeter first
    let test := if inside then paid.afterMeter first else arm.child 0
    let later := test.child 1
    let branch := fun c => group arm [c,arm.child 1,arm.child 2]
    let one := replaceAfter (0::path) paid (branch (test.child 0)) first.length
    let two := replaceAfter (0::1::path) later (branch (later.afterMeter second)) second.length
    group pos [one,group pos [two,beforeChoices (1::1::path) (pos.child 1) more]]
  | .inside t => group pos [beforeChoices (0::path) (pos.child 0) t]
  | .price fs t => replaceAfter path pos (beforeChoices (0::path) (pos.afterMeter fs) t) fs.length
  | .pair a b | .nestedPair a b =>
    group pos [beforeChoices (0::path) (pos.child 0) a,beforeChoices (1::path) (pos.child 1) b]
  | .arms a b =>
    group pos [pos.child 0,beforeChoices (1::path) (pos.child 1) a,beforeChoices (2::path) (pos.child 2) b]
  | .reused _ first left right guarded second yes no =>
    let value := (pos.child 0).afterMeter first
    let middle := pos.child 1
    let later := if guarded then middle.child 1 else middle
    let src := if guarded then 0::1::1::path else 0::1::path
    let (prices,tail) := splitPrices later (second ++ yes ++ no)
    let firstArm := prices.afterMeter second
    let otherArm := firstArm.afterMeter yes
    let onTrue := replaceAfter (1::0::src) firstArm ((value.child 1).afterMeter left) yes.length
    let onFalse := replaceAfter (2::0::src) otherArm ((value.child 2).afterMeter right) no.length
    let rhs := replaceAfter src prices (repeated value onTrue onFalse) second.length
    let near := group later [rhs,tail]
    group pos [pos.child 0,if guarded then group middle [middle.child 0,near] else near]

/-- If both the repeated load and its conversion were substituted, the
    raw word can have no remaining use. Its value is still computed by
    the first load. Only the value link is shared, never its price. -/
private def capturedValue (value : SpanIndex) : SpanIndex → SpanIndex
  | .price f r a b next => .price f r a b (capturedValue value next)
  | .moved .missing => .moved value
  | other => other

private def capturedAt (value : SpanIndex) (pos : SpanIndex) : Nat → SpanIndex
  | 0 => group pos [capturedValue value (pos.child 0),pos.child 1]
  | n+1 => group pos [pos.child 0,capturedAt value (pos.child 1) n]

/-- Only the physical site walker needs the pre-decision shape. The
    layout pass follows the actual arm and keeps its projected paths. -/
def beforeDecisions (path : EvmLang.High.Path) (pos : SpanIndex) : Track.Decisions.History → SpanIndex
  | .same | .alias => pos
  | .captured first distance h =>
    let original := beforeDecisions path pos h
    capturedAt ((original.child 0).afterMeter first) original distance
  | .closed first => group pos [beforeDecisions (0::path) pos first,.retired]
  | .inside child => group pos [beforeDecisions (0::path) (pos.child 0) child]
  | .reused =>
    -- The native getter became an explicit charge plus a pure value.
    -- A later substitution may already have moved or dropped that value.
    match pos with
    | .price f r first past next => .price f r first past (.moved (usePosition next))
    | _ => pos
  | .meter fees edit =>
    replaceAfter path pos (beforeDecisions (0::path) (pos.afterMeter fees) edit) fees.length
  | .pair first tail =>
    group pos [beforeDecisions (0::path) (pos.child 0) first,beforeDecisions (1::path) (pos.child 1) tail]
  | .branch yes no =>
    group pos [pos.child 0,beforeDecisions (1::path) (pos.child 1) yes,beforeDecisions (2::path) (pos.child 2) no]
  | .prepay fs flag next =>
    let operand := pos.child 0
    let check := replaceAfter (0::path) operand (.selected flag .missing) fs.length
    let rest := group pos [operand.afterMeter fs,pos.child 1]
    group pos [check,beforeDecisions (1::path) rest next]
  | .selected flag arm => .selected flag (beforeDecisions path pos arm)

/-- A closed byte literal (or zero prefix followed by a literal) takes
    the place of an entire initial overlay. The old offset and data
    operands have no individual spans inside that new expression. -/
private def initialStore : SpanIndex → SpanIndex
  | .price f r a b rest => .price f r a b (initialStore rest)
  | .node f r [image] => .node f r [group image []]
  | other => other

/-- Each old pack node owns one field of the grouped write. The
    enclosing statement is shared, but the data and offset spans are
    distinct even when the expressions have the same spelling. -/
private def formerStore (setter : SpanIndex) (i : Nat) : SpanIndex :=
  let image := setter.child 0
  let value := image.child (i+1)
  let rhs := group image [image.child 0,image.child i,group value [value]]
  match firstSpan setter with
  | some (f,r) => .wordStore f r rhs value
  | none => .missing

/-- Unwind memory rewrites before restoring lexical substitutions. A
    deleted store can retain its individual prices without claiming a
    surviving assignment. A forwarded value belongs to the payload of
    the old image, now the direct argument of the exit primitive. -/
def beforeMemory (path : EvmLang.High.Path) (pos : SpanIndex) : Track.Erase.History → SpanIndex
  | .same => pos
  | .initial prior =>
    let original := group pos [initialStore (pos.child 0),pos.child 1]
    beforeMemory path original prior
  | .meter fees edit =>
    replaceAfter path pos (beforeMemory (0::path) (pos.afterMeter fees) edit) fees.length
  | .pair a b =>
    group pos [beforeMemory (0::path) (pos.child 0) a,beforeMemory (1::path) (pos.child 1) b]
  | .branch test yes no =>
    group pos [beforeMemory (0::path) (pos.child 0) test,
      beforeMemory (1::path) (pos.child 1) yes,beforeMemory (2::path) (pos.child 2) no]
  | .drop [] body => group pos [.missing,beforeMemory (1::path) pos body]
  | .drop fees body =>
    let (prices,next) := splitPrices pos fees
    group pos [atUse (0::path) prices .missing fees.length,beforeMemory (1::path) next body]
  | .combined first second body =>
    let head := pos.child 0
    let mid := head.afterMeter first
    let setter := mid.afterMeter second
    let lhs := replaceAfter (0::path) head (formerStore setter 1) first.length
    let rhs := replaceAfter (0::1::path) mid (formerStore setter 3) second.length
    group pos [lhs,group pos [rhs,beforeMemory (1::1::path) (pos.child 1) body]]
  | .logged first second body =>
    -- The store still owns its expansion checkpoint and its packed
    -- field. The second price list precedes the actual LOG and topics.
    let head := pos.child 0
    let mid := head.afterMeter first
    let event := mid.afterMeter second
    let value := event.child 0
    let (setter,view) := match firstSpan value with
      | some (f,r) =>
        let used := SpanIndex.window f r
        let overlay := group value [.missing,used,value]
        (SpanIndex.wordStore f r overlay value,group value [used,used])
      | none => (.missing,.missing)
    let original := match event with
      | .node f r (_::topics) => SpanIndex.node f r (view::topics)
      | _ => .missing
    let lhs := replaceAfter (0::path) head setter first.length
    let rhs := replaceAfter (0::1::path) mid original second.length
    group pos [lhs,group pos [rhs,beforeMemory (1::1::path) (pos.child 1) body]]
  | .forward before after =>
    let (prices,tail) := splitPrices pos before
    let payload := (tail.afterMeter after).child 0
    let image := group payload [.missing,.missing,payload]
    group pos [replaceAfter (0::path) prices image before.length,tail]

mutual
/-- Paths used to index eliminated source masks belong to the input tree.
    Keep the physical offsets of each price, while restoring its lexical
    path before substitution. An unused value may have no new use site. -/
private def restore (names : Aliases) (path : EvmLang.High.Path) (pos : SpanIndex) (st : Changes) :
    EvmLang.High.Expr → SpanIndex × Changes
  | .literal _ | .buffer | .nextIter => (pos,st)
  | .var n => (pos,useSite names n pos st)
  | .bind _ ns rhs body =>
    let id := st.cursor
    let st := {st with cursor := id+1}
    if st.todo.head? == some id then
      match ns, rhs with
      | [some n], .meter fees e =>
        let (prices,next) := splitPrices pos fees
        let (tail,after) := restore (names.insert n id) (1::path) next {st with todo := st.todo.tail} body
        let use := (after.uses.getD id (.missing,false)).1
        let pending := {after with uses := after.uses.erase id}
        let next := match e with
          | .var source => useSite names source use pending true
          | _ => observeTerm names (id+1) use pending e
        (group pos [atUse (0::path) prices use fees.length,tail],next)
      | [some n], e@(.apply "bool.word" [] [.var _]) =>
        -- The call still owns its original statement. Restore the
        -- numeric binding for its two-level continuation without
        -- splitting any charges from the following statement.
        let (tail,after) := restore (names.insert n id) (1::path) pos {st with todo := st.todo.tail} body
        let use := (after.uses.getD id (.missing,false)).1
        let pending := {after with uses := after.uses.erase id}
        (group pos [.moved use,tail],observeTerm names (id+1) use pending e)
      | _, _ => (.missing,st)
    else
      let (first,st) := restore names (0::path) (pos.child 0) st rhs
      let (rest,st) := restore names (1::path) (pos.child 1) st body
      (group pos [first,rest],st)
  | .meter fees e =>
    let (child,st) := restore names (0::path) (pos.afterMeter fees) st e
    (replaceAfter path pos child fees.length,st)
  | .assign _ e | .setBuffer e | .exitLoop e | .loop _ e =>
    let (child,st) := restore names (0::path) (pos.child 0) st e
    (group pos [child],st)
  | .seq a b | .andThen a b | .orElse a b | .forIn _ a b | .whileDo a b | .builder _ a b =>
    let (first,st) := restore names (0::path) (pos.child 0) st a
    let (rest,st) := restore names (1::path) (pos.child 1) st b
    (group pos [first,rest],st)
  | .branch c a b =>
    let (test,st) := restore names (0::path) (pos.child 0) st c
    let (yes,st) := restore names (1::path) (pos.child 1) st a
    let (no,st) := restore names (2::path) (pos.child 2) st b
    (group pos [test,yes,no],st)
  -- A forwarded nullary sample owns a separate price and a moved
  -- value. With no arguments to restore, keep both locations.
  | .apply _ _ [] => (pos,st)
  | .apply name _ xs =>
    let actual := usePosition pos
    let node := beforeReduction st st.cursor actual name xs
    let (args,st) := restoreList names path node 0 st xs
    let group := group actual args
    match pos with
    | .moved _ => (.moved group,st)
    | _ => (group,st)
  | .tuple xs | .invoke _ xs =>
    let (args,st) := restoreList names path pos 0 st xs
    (group pos args,st)
termination_by structural e => e

private def restoreList (names : Aliases) (path : EvmLang.High.Path) (pos : SpanIndex) (i : Nat) (st : Changes) :
    List EvmLang.High.Expr → List SpanIndex × Changes
  | [] => ([],st)
  | e::es =>
    let (first,st) := restore names (i::path) (pos.child i) st e
    let (rest,st) := restoreList names path pos (i+1) st es
    (first::rest,st)
termination_by structural es => es
end

def sourceSites (index : SpanIndex) (edits : Option (EvmLang.High.Expr × Simplify.Edits)) : SpanIndex :=
  match edits with
  | none => index
  | some (source,edits) =>
    (restore {} [0] index {todo := edits.removed.reverse,reductions := edits.reductions} source).1

end Decompiler.High.Positions
