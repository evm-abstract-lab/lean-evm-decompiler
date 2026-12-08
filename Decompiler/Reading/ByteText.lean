import Decompiler.Memory.ByteQuery
import Decompiler.Memory.ByteNormalize
import Decompiler.Opcode
import Decompiler.Reading.ByteLift
import Decompiler.Reading.ByteLiftGuards
import Decompiler.Reading.ScalarViews

namespace Decompiler.Reading.ByteText

open EvmSemantics SSA MemoryBytes

/-- Formatting callbacks retain the projection's actual scalar bindings and
    source checkpoints. Sharing uses Expr/Value identity, never text matching. -/
structure Context where
  /-- Recover an already known defining expression for layout reasoning.
      The displayed scalar still uses `prepare` and its actual sampled name. -/
  analyze : Value → Value := id
  prepare : Expr → Expr
  scalarText : Expr → String
  sourceText : Source → Nat → String → String → String
  legacyText : Value → String
  /-- Recognize an already captured offset word without re-evaluating it. -/
  abiOffset : Value → Bool := fun _ => false

structure Code where
  lines : Array String := #[]
  value : String := ""
  deriving Inhabited

def Code.finish (code : Code) (statement : String) : String :=
  String.intercalate "\n" (code.lines.toList ++ [statement])

def Code.assign (code : Code) (name : String) : String :=
  code.finish (name ++ " = " ++ code.value)

private structure BuildState where
  site : Nat
  next : Nat := 0
  depth : Nat := 0
  lines : Array String := #[]
  scalars : List (Expr × String) := []
  uses : List (Expr × Nat) := []
  values : List (Value × String) := []
  deriving Inhabited

private abbrev Build := StateM BuildState

/-- Count incoming edges of the scalar DAG before emitting any statements. A short
    formula repeated in many address tests deserves a name too; line length
    alone misses this case. Source sites remain part of the Expr key. Counts
    do not authorize hoisting: actual bindings still live in their first
    branch/lambda, and inScope discards them on leaving that scope. Children
    of a repeated parent are counted only once: after naming that parent we
    will not emit its children again, so naming every descendant would add
    unnecessary locals without removing any more repeated computation. -/
private def countScalar (counts : List (Expr × Nat)) (e : Expr) : List (Expr × Nat) :=
  if counts.any (·.1 == e) then
    counts.map fun (key,n) => (key,if key == e then min 2 (n+1) else n)
  else
    let counts := (e,1) :: counts
    match e with
    | .unary _ a | .sampledUnary _ _ a => countScalar counts a
    | .binary _ a b => countScalar (countScalar counts a) b
    | .ternary _ a b c => countScalar (countScalar (countScalar counts a) b) c
    | _ => counts

private def scalarUses (ctx : Context) (input : Value) : List (Expr × Nat) :=
  input.exprs.foldl (fun counts e => countScalar counts (ctx.prepare e)) []

private def fresh (role : String) : Build String := do
  let s ← get
  set {s with next := s.next+1}
  return role ++ toString s.site ++ "_" ++ toString s.next

private def emit (line : String) : Build Unit := do
  let s ← get
  let indent := String.ofList (List.replicate (4*s.depth) ' ')
  set {s with lines := s.lines.push (indent ++ line)}

/-- Branch/lambda bindings never escape their scope. Only the fresh-name
    counter and emitted statements survive; callers explicitly assign a
    common result in every arm before using it after the join. -/
private def inScope (body : Build Unit) : Build Unit := do
  let outer ← get
  set {outer with depth := outer.depth+1}
  body
  let inner ← get
  set {outer with next := inner.next, lines := inner.lines}

private def unaryText (op : UInt8) (a : String) (sampled : Bool := false) : String :=
  if sampled then "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++ a ++ ")"
  else if op == 0x15 then "iszero(" ++ a ++ ")"
  else (instrName ⟨op,[]⟩).toLower ++ "(" ++ a ++ ")"

private def binaryText (op : UInt8) (a b : String) : String :=
  let symbol := match op with
    | 0x01 => some "+" | 0x02 => some "*" | 0x03 => some "-"
    | 0x10 => some "<" | 0x11 => some ">" | 0x14 => some "=="
    | 0x16 => some "&" | 0x17 => some "|" | 0x18 => some "^"
    | _ => none
  match symbol with
  | some symbol => "(" ++ a ++ " " ++ symbol ++ " " ++ b ++ ")"
  | none => "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++ a ++ ", " ++ b ++ ")"

/-- Scalar locals are made only at their original evaluation site, or in a
    selected branch/lambda. A sampled operation's site remains part of the
    key, so two reads separated by an effect cannot be merged by their text. -/
private def scalar (ctx : Context) (e : Expr) : Build String := do
  if let some (_,name) := (← get).scalars.find? (·.1 == e) then return name
  let text ← if (ScalarViews.packedLength? e).isSome then pure (ctx.scalarText e) else match e with
    | .ref _ | .lit _ | .sampledHash _ => pure (ctx.scalarText e)
    | .unary op a =>
      let a ← scalar ctx a
      pure (unaryText op a)
    | .sampledUnary _ op a =>
      let a ← scalar ctx a
      pure (unaryText op a true)
    | .binary op a b =>
      let a ← scalar ctx a
      let b ← scalar ctx b
      pure (binaryText op a b)
    | .ternary op a b c =>
      let a ← scalar ctx a
      let b ← scalar ctx b
      let c ← scalar ctx c
      pure ("evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++
        String.intercalate ", " [a,b,c] ++ ")")
  let atom := match e with | .ref _ | .lit _ => true | _ => false
  let repeated := (← get).uses.any fun (key,n) => key == e && n > 1
  if atom || (text.length ≤ 88 && !repeated && ByteQuery.scalarTotal e) then return text
  let name ← fresh "byteScalar"
  emit (name ++ " = " ++ text)
  modify fun s => {s with scalars := (e,name) :: s.scalars}
  return name

private def word (ctx : Context) (e : Expr) : Build String := scalar ctx (ctx.prepare e)

private def bindValue (v : Value) (text : String) : Build String := do
  -- Partial leaves must be evaluated at their recursive position. A later
  -- sibling can emit a selection before the enclosing concat is printed;
  -- retaining a short failing source as text would reverse that order.
  if text.length ≤ 88 && ByteQuery.total v then return text
  let name ← fresh "bytePart"
  emit (name ++ " = " ++ text)
  modify fun s => {s with values := (v,name) :: s.values}
  return name

/-- The reading primitive denotes exact concatenation of the three
    operands, not canonical padding, UTF-8, or inferred Solidity types. -/
private def dynamicFrame (ctx : Context) : Value → Option (Value × Value × Value)
  | .concat offset (.concat length payload)
  | .concat (.concat offset length) payload => do
    guard (ctx.abiOffset offset && ByteQuery.width length == some (numeral 32))
    return (offset,length,payload)
  | _ => none

mutual
/-- Large selections become branch-local assignments. Whole images become
    pure byte generators with explicit decision blocks; they never query a
    hidden mutable heap. Small expressions retain the established notation. -/
private partial def value (ctx : Context) (v : Value) : Build String := do
  if let some (_,name) := (← get).values.find? (·.1 == v) then return name
  match v with
  | .empty => pure "empty"
  | .saved pc _ => pure ("bytes" ++ toString pc)
  | .word e => return "be32(" ++ (← word ctx e) ++ ")"
  | .byte e => return "byte(" ++ (← word ctx e) ++ ")"
  | .zero n => return "zero_bytes(" ++ (← word ctx n) ++ ")"
  | .source kind site offset size =>
    let offset ← word ctx offset
    let size ← word ctx size
    bindValue v (ctx.sourceText kind site offset size)
  | .storageWords site first count =>
    let first ← word ctx first
    let count ← word ctx count
    bindValue v (s!"storage_words_at({site}, first_key=" ++ first ++ ", count=" ++ count ++ ")")
  | .concat a b =>
    if let some (offset,length,payload) := dynamicFrame ctx v then
      bindValue v (← frameText ctx offset length payload)
    else
      let a ← value ctx a
      let b ← value ctx b
      bindValue v ("(" ++ a ++ " ++ " ++ b ++ ")")
  | .slice source offset size =>
    let source ← value ctx source
    let offset ← word ctx offset
    let size ← word ctx size
    bindValue v ("pad_slice(" ++ source ++ ", " ++ offset ++ ", " ++ size ++ ")")
  | .select condition yes no =>
    -- Keeping a genuinely small conditional inline also keeps both arms
    -- lazy. Never emit either arm's prerequisites before the condition.
    if v.nodes ≤ 6 then
      let inline_ := ctx.legacyText v
      if inline_.length ≤ 88 then return inline_
    let result ← fresh "bytePart"
    assignValue ctx result (.select condition yes no)
    modify fun s => {s with values := (v,result) :: s.values}
    pure result
  | .imageSlice previous start size =>
    let result ← fresh "bytePart"
    generate ctx result previous start size
    modify fun s => {s with values := (v,result) :: s.values}
    pure result
  | .imageWrite .. =>
    -- This form denotes a whole image, not the usual bounded window. Keep
    -- its original extent/evaluation convention; production queries use
    -- imageSlice above, so no new allocation assumption is introduced.
    bindValue v (ctx.legacyText v)

private partial def frameText (ctx : Context) (offset length payload : Value) : Build String := do
  let offset ← value ctx offset
  let length ← value ctx length
  let payload ← value ctx payload
  return "abi_dynamic_frame(offset_word=" ++ offset ++ ", length_word=" ++ length ++
    ", payload=" ++ payload ++ ")"

/-- The same destination is assigned in every nested arm. This avoids
    introducing a chain of aliases merely to bring a value out of branches. -/
private partial def assignValue (ctx : Context) (target : String) (v : Value) : Build Unit := do
  if let some (_,name) := (← get).values.find? (·.1 == v) then
    emit (target ++ " = " ++ name)
    return
  match v with
  | .select condition yes no =>
    if v.nodes ≤ 6 then
      let inline_ := ctx.legacyText v
      if inline_.length ≤ 88 then
        emit (target ++ " = " ++ inline_)
        return
    let condition ← word ctx condition
    emit ("if " ++ condition ++ " != 0 {")
    inScope (assignValue ctx target yes)
    emit "} else {"
    inScope (assignValue ctx target no)
    emit "}"
  | .imageSlice previous start size => generate ctx target previous start size
  | .concat left right =>
    if let some (offset,length,payload) := dynamicFrame ctx v then
      emit (target ++ " = " ++ (← frameText ctx offset length payload))
    else
      let left ← value ctx left
      let right ← value ctx right
      emit (target ++ " = (" ++ left ++ " ++ " ++ right ++ ")")
  | .slice source offset size =>
    let source ← value ctx source
    let offset ← word ctx offset
    let size ← word ctx size
    emit (target ++ " = pad_slice(" ++ source ++ ", " ++ offset ++ ", " ++ size ++ ")")
  | _ => emit (target ++ " = " ++ (← value ctx v))

private partial def generate (ctx : Context) (target : String) (previous : Value)
    (start size : Expr) : Build Unit := do
  let input := Value.imageSlice previous start size
  let some window := ByteLift.lower? input | return
  -- Share the real scalar/value operands before printing a guard. Every
  -- candidate is admitted only for total input, so these immutable operands
  -- cannot add an exceptional evaluation or execute a source read again.
  let candidates := window.candidates
  if let some candidate := candidates.head? then
    let checked := ByteLiftGuards.simplify (candidate.tests window)
    if checked.isEmpty then
      assignValue ctx target (ByteNormalize.normalize (candidate.fast window))
      return
    let mut words := []
    -- These coordinates are strict operands of the outer query/write
    -- chain. `input.exprs` also descends into both arms of a byte selection;
    -- visiting it here would hoist branch-private scalar names. Data values
    -- are rendered through `value` below, which preserves their lazy arms.
    for e in window.start :: window.size :: (window.blocks.map (·.start)) do
      if !words.any (fun (old,_) => old == e) then
        words := words ++ [(e,← word ctx e)]
    let mut values := []
    for block in window.blocks do
      if !values.any (fun (old,_) => old == block.data) then
        values := values ++ [(block.data,← value ctx block.data)]
    let cached := (← get).scalars
    -- `simplify` used normalized facts only to drop proved tests. Every
    -- retained word/length still has its original coordinate/data boundary,
    -- so these caches resolve the exact values prepared above. A normalized
    -- subterm could instead re-expand an old sampled read at this consumer.
    let showWord := fun e => ((words.find? (·.1 == e)).map (·.2)).getD
      (((cached.find? (·.1 == ctx.prepare e)).map (·.2)).getD (ctx.scalarText (ctx.prepare e)))
    let showValue := fun v => ((values.find? (·.1 == v)).map (·.2)).getD (ctx.legacyText v)
    let tests := checked.map (ByteLift.Test.text showWord showValue)
    match tests with
    | [] => emit "if true {"
    | [test] => emit ("if " ++ test ++ " {")
    | _ =>
      -- Give the browser a detail block without folding either branch.
      let layout ← fresh "byteLayout"
      emit (layout ++ " = layout_checks(")
      inScope do
        for (test,k) in tests.zipIdx do
          emit (test ++ (if k+1 == tests.length then "" else ","))
      emit ")"
      emit ("if " ++ layout ++ " {")
    inScope (assignValue ctx target (ByteNormalize.normalize (candidate.fast window)))
    emit "} else {"
    inScope (finiteWindow ctx target window)
    emit "}"
  else finiteWindow ctx target window

/-- The exceptional representation is a finite, oldest-to-newest list of
    immutable placements. It exposes overlapping writes and word-start wrap
    explicitly without expanding their selection into a per-byte program. -/
private partial def finiteWindow (ctx : Context) (target : String)
    (window : ByteLift.Window) : Build Unit := do
  let strictWord := fun expression => do
    let text ← word ctx expression
    if ByteQuery.scalarTotal expression then return text
    let name ← fresh "byteScalar"
    emit (name ++ " = " ++ text)
    return name
  let strictValue := fun input => do
    let text ← value ctx input
    if ByteQuery.total input then return text
    -- A possibly failing short source must be evaluated here. Delaying its
    -- inline spelling until the final call would move a later selection in
    -- front of the original returndata bounds check.
    if (← get).values.any (fun (old,_) => old == input) then return text
    let name ← fresh "bytePart"
    emit (name ++ " = " ++ text)
    modify fun s => {s with values := (input,name) :: s.values}
    return name
  let start ← strictWord window.start
  let size ← strictWord window.size
  -- Evaluate compound operands in source order in this selected scope,
  -- before opening the call syntax. A background/data selection may emit
  -- statements; those statements are not function-argument expressions.
  let background ← strictValue window.background
  let mut blocks := []
  for block in window.blocks do
    let start ← strictWord block.start
    let data ← strictValue block.data
    blocks := blocks ++ [(block.words,start,data)]
  emit (target ++ " = overlay_slice(")
  inScope do
    emit ("start=" ++ start ++ ", length=" ++ size ++ ",")
    emit ("background=" ++ background ++ ", writes=[")
    inScope do
      for (words,start,data) in blocks do
        let mode := if words then "word_starts_wrap" else "linear"
        emit (mode ++ "(at=" ++ start ++ ", data=" ++ data ++ "),")
    emit "]"
  emit ")"


end

/-- Pure rendering entry, also exposed to scope/capture regressions. Names
    are local to this source checkpoint and do not replace producer IDs. -/
def render (ctx : Context) (site : Nat) (input : Value) : Code :=
  let input := ByteNormalize.normalize (ctx.analyze input)
  let (result,s) := (value ctx input).run {site, uses := scalarUses ctx input}
  ⟨s.lines,result⟩

/-- An existing capture name can itself be the result of every branch; no
    extra bytePart/copy is required before binding bytesN or sourceBytesN. -/
def renderAssignment (ctx : Context) (site : Nat) (input : Value) (target : String) : String :=
  let input := ByteNormalize.normalize (ctx.analyze input)
  let (_,s) := (assignValue ctx target input).run {site, uses := scalarUses ctx input}
  String.intercalate "\n" s.lines.toList

end Decompiler.Reading.ByteText
