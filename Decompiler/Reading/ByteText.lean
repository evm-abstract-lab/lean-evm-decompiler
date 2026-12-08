import Decompiler.Memory.ByteQuery
import Decompiler.Opcode

namespace Decompiler.Reading.ByteText

open EvmSemantics SSA MemoryBytes

/-- Formatting callbacks retain the projection's actual scalar bindings and
    source checkpoints. Sharing uses Expr/Value identity, never text matching. -/
structure Context where
  prepare : Expr → Expr
  scalarText : Expr → String
  sourceText : Source → Nat → String → String → String
  legacyText : Value → String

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
  let text ← match e with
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
  if atom || (text.length ≤ 48 && !repeated) then return text
  let name ← fresh "byteScalar"
  emit (name ++ " = " ++ text)
  modify fun s => {s with scalars := (e,name) :: s.scalars}
  return name

private def word (ctx : Context) (e : Expr) : Build String := scalar ctx (ctx.prepare e)

private def bindValue (v : Value) (text : String) : Build String := do
  if text.length ≤ 88 then return text
  let name ← fresh "bytePart"
  emit (name ++ " = " ++ text)
  modify fun s => {s with values := (v,name) :: s.values}
  return name

private structure Window where
  start : Expr
  size : Expr
  index : String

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
  | _ => emit (target ++ " = " ++ (← value ctx v))

private partial def generate (ctx : Context) (target : String) (previous : Value)
    (start size : Expr) : Build Unit := do
  let count ← word ctx size
  let index ← fresh "byteIndex"
  emit (target ++ " = bytes_generate(" ++ count ++ ", " ++ index ++ " => {")
  inScope do
    let position ← word ctx start
    let address ← fresh "byteAddress"
    emit (address ++ " = nat(" ++ position ++ ") + " ++ index)
    let byte ← fresh "byteChoice"
    query ctx previous address byte ⟨start,size,index⟩
    emit ("yield " ++ byte)
  emit "})"

private partial def query (ctx : Context) (image : Value) (address result : String)
    (window : Window) : Build Unit := do
  match image with
  | .empty | .zero _ => emit (result ++ " = 0")
  | .select condition yes no =>
    let condition ← word ctx condition
    emit ("if " ++ condition ++ " != 0 {")
    inScope (query ctx yes address result window)
    emit "} else {"
    inScope (query ctx no address result window)
    emit "}"
  | .imageWrite previous start words data =>
    -- Inside this bounded generator, a proved covering linear write wins at
    -- every index. Use natural-number offset+index (never UInt256 addition).
    -- Totality guards prevent this shortcut from hiding a failed discarded
    -- history or a raw source check, including zero-length generators.
    if let some size := ByteQuery.width data then
      if ByteQuery.total previous && ByteQuery.total data &&
          ByteQuery.scalarTotal start && ByteQuery.scalarTotal size &&
          ByteQuery.linear start size words data then
        if let some offset := distance start window.start then
          if within offset window.size size then
            let data ← value ctx data
            let index := if offset == 0 then window.index else
              toString offset ++ " + " ++ window.index
            emit (result ++ " = byte_at(" ++ data ++ ", " ++ index ++ ")")
            return
    let start ← word ctx start
    if words then
      let data ← value ctx data
      let index ← fresh "byteSource"
      emit (index ++ " = word_scatter_index(" ++ start ++ ", length(" ++ data ++ "), " ++ address ++ ")")
      emit ("if " ++ index ++ " != none {")
      inScope (emit (result ++ " = byte_at(" ++ data ++ ", " ++ index ++ ")"))
    else
      -- Keep a possibly partial data expression inside the original lazy
      -- lower-bound/length test. Production histories normally refer to an
      -- already sampled bytesN here; this fallback also preserves raw
      -- returndata checks in externally constructed values.
      let data := ctx.legacyText data
      let offset ← fresh "byteOffset"
      emit (offset ++ " = " ++ address ++ " - nat(" ++ start ++ ")")
      emit ("if nat(" ++ start ++ ") <= " ++ address ++ " && " ++ offset ++ " < length(" ++ data ++ ") {")
      inScope (emit (result ++ " = byte_at(" ++ data ++ ", " ++ offset ++ ")"))
    emit "} else {"
    inScope (query ctx previous address result window)
    emit "}"
  | other =>
    let data ← value ctx other
    emit (result ++ " = byte_at(" ++ data ++ ", " ++ address ++ ")")
end

/-- Pure rendering entry, also exposed to scope/capture regressions. Names
    are local to this source checkpoint and do not replace producer IDs. -/
def render (ctx : Context) (site : Nat) (input : Value) : Code :=
  let (result,s) := (value ctx input).run {site, uses := scalarUses ctx input}
  ⟨s.lines,result⟩

/-- An existing capture name can itself be the result of every branch; no
    extra bytePart/copy is required before binding bytesN or sourceBytesN. -/
def renderAssignment (ctx : Context) (site : Nat) (input : Value) (target : String) : String :=
  let (_,s) := (assignValue ctx target input).run {site, uses := scalarUses ctx input}
  String.intercalate "\n" s.lines.toList

end Decompiler.Reading.ByteText
