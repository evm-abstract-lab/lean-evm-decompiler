import Decompiler.High

namespace Decompiler.High.Positions

/-- Both projections enumerate spans in postorder. Keep one subtree for
    each completed child, so a move to the next expression visits just its
    immediate children, without hashing or copying every ancestor. -/
inductive SpanIndex where
  | missing
  | moved (use : SpanIndex)
  | node (formal reading : EvmLang.High.Span) (children : List SpanIndex)
  | price (formal reading : EvmLang.High.Span) (first past : Nat) (next : SpanIndex)

private inductive Shape where
  | node (arity : Nat)
  | group (fees : List EvmLang.High.Fee)

/-- Enumerate node arities in postorder as in the two projections.
    Keep the prices of grouped meters so each source step can select
    its own integer even if the neighboring prices are equal. -/
private def shapes (tail : List Shape) : EvmLang.High.Expr → List Shape
  | .literal _ | .var _ | .buffer | .nextIter => .node 0::tail
  | .meter fs v =>
      let kind := match fs with
        | _::_ => Shape.group fs
        | _ => Shape.node 1
      shapes (kind::tail) v
  | .assign _ v | .setBuffer v | .loop _ v | .exitLoop v => shapes (.node 1::tail) v
  | .bind _ _ a b | .seq a b | .andThen a b | .orElse a b | .whileDo a b
  | .forIn _ a b | .builder _ a b => shapes (shapes (.node 2::tail) b) a
  | .branch c a b => shapes (shapes (shapes (.node 3::tail) b) a) c
  | .tuple xs | .apply _ _ xs | .invoke _ xs => arguments (.node xs.length::tail) xs
where
  arguments (acc : List Shape) : List EvmLang.High.Expr → List Shape
    | [] => acc
    | e::es => shapes (arguments acc es) e

/-- The VM consumes one fee per step. Split the single syntax span into
    matching locations without changing either public projection. -/
private def priceEnd (text : ByteArray) (start stop : Nat) (fee : EvmLang.High.Fee) : Nat := Id.run do
  if let .fixed n := fee then return start+n.repr.utf8ByteSize
  -- The canonical codec prints a dynamic fee as one application with
  -- flat operands. Its internal commas do not delimit checkpoints.
  for i in [start:min text.size stop] do
    if text[i]? == some 0x29 then return i+1
  return start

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

def spanIndex (doc : EvmLang.High.Document) (out : DecompilerBase.Structured.Output) : Forest := Id.run do
  let mut stack := []
  let text := out.text.toUTF8
  let kinds := doc.functions.foldr (fun f acc => shapes acc f.body) (shapes [] doc.body)
  for a in out.formalSpans, b in out.readingSpans, kind in kinds do
    match kind with
    | .node n =>
      let (children,rest) := collectChildren [] n stack
      stack := SpanIndex.node a b children::rest
    | .group prices =>
      let child::rest := stack | return ⟨.missing,#[]⟩
      stack := priceIndex text a b prices child::rest
  return ⟨stack.headD .missing,stack.tail.reverse.toArray⟩

def SpanIndex.child : SpanIndex → Nat → SpanIndex
  | .node _ _ children, i => children[i]?.getD .missing
  | .price _ _ _ _ next,0 => next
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
  uses : Std.HashMap Nat SpanIndex := {}
  reductions : Simplify.Reduction.Sites := {}

private abbrev Aliases := Std.HashMap Nat Nat

private def useSite (names : Aliases) (n : Nat) (pos : SpanIndex) (st : Changes) : Changes :=
  match names[n]? with
  | some id => {st with uses := st.uses.insert id pos}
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
  | .node f r _ | .price f r .. => some (f,r)
  | _ => none

def group (pos : SpanIndex) (children : List SpanIndex) : SpanIndex :=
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
  let (.var i,.literal _) := (a,b) | return pos
  let some edit := st.reductions[(cursor,i)]? | return pos
  match edit with
  | .predicate => return group pos [group pos [pos],.missing]
  | .negation => return group pos [group pos [pos.child 0],.missing]
  | .aligned .. | .offset .. => return pos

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
        let use := after.uses.getD id .missing
        let next := observeTerm names (id+1) use {after with uses := after.uses.erase id} e
        (group pos [atUse (0::path) prices use fees.length,tail],next)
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
  | .apply name _ xs =>
    let node := beforeReduction st st.cursor pos name xs
    let (args,st) := restoreList names path node 0 st xs
    (group pos args,st)
  | .tuple xs | .invoke _ xs =>
    let (args,st) := restoreList names path pos 0 st xs
    (group pos args,st)
termination_by structural e => e
where
  replaceAfter (path : EvmLang.High.Path) (index next : SpanIndex) : Nat → SpanIndex
    | 0 => next
    | n+1 => match index with
      | .price f r first past rest => .price {f with reversePath := path} r first past (replaceAfter path rest next n)
      | .node f r _ => .node f r [next]
      | _ => .missing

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
