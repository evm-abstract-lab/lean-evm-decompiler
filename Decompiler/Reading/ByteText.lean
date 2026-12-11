import Decompiler.Memory.ByteQuery
import Decompiler.Memory.ByteNormalize
import Decompiler.Opcode
import Decompiler.Reading.ByteLift
import Decompiler.Reading.ByteLiftGuards
import Decompiler.Reading.LayoutFacts
import Decompiler.Reading.SharedWindow
import Decompiler.Reading.ScalarViews
import Decompiler.Reading.ByteCanonicalPadding
import Decompiler.Reading.BytePresentation
import Decompiler.Reading.ByteImageView
import Decompiler.Reading.MemoryOperands

namespace Decompiler.Reading.ByteText

open EvmSemantics SSA MemoryBytes

/-- Formatting callbacks retain the projection's actual scalar bindings and
    source checkpoints. Sharing uses Expr/Value identity, never text matching. -/
structure Context where
  /-- Recover an already known defining expression for layout reasoning.
      The displayed scalar still uses `prepare` and its actual sampled name. -/
  analyze : Value → Value := id
  /-- The cooperative analysis owns this already recovered expression.
      A stand-alone renderer may compute it from `facts` as a fallback. -/
  layout : Value → Option LayoutFacts.Plan := fun _ => none
  facts : LayoutFacts.Context := {}
  prepare : Expr → Expr
  scalarText : Expr → String
  /-- Typed annotations have no displayed width. The projection supplies its
      transport-aware measurement; stand-alone printers use ordinary text. -/
  textWidth : String → Nat := String.length
  /-- A reference may print an inline source sample rather than a bound name.
      Callers that know their printer supply this exact policy; absent that
      information, treating a reference as movable would be unjustified. -/
  sampledRef : SSA.Ref → Bool := fun _ => true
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

private def expressionUses (ctx : Context) (expressions : List Expr) : List (Expr × Nat) :=
  expressions.foldl (fun counts e => countScalar counts (ctx.prepare e)) []

private def scalarUses (ctx : Context) (input : Value) : List (Expr × Nat) :=
  expressionUses ctx (BytePresentation.valueInputs ctx.facts.ranges input).exprs

private def planUses (ctx : Context) (plan : LayoutFacts.Plan) : List (Expr × Nat) :=
  expressionUses ctx (BytePresentation.planInputs ctx.facts plan).exprs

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
    common result in every arm before using it after the join. A semantic
    branch supplies its own occurrence counts: expressions in its sibling
    cannot justify a local binding here. Existing ancestor bindings remain
    available. Syntax-only indentation retains the current counts. -/
private def inScope (body : Build Unit)
    (uses : Option (List (Expr × Nat)) := none) : Build Unit := do
  let outer ← get
  set {outer with depth := outer.depth+1, uses := uses.getD outer.uses}
  body
  let inner ← get
  set {outer with next := inner.next, lines := inner.lines}

/-- The actual scope operation changes only indentation and use counts on
    entry. Every ancestor scalar/value binding is inherited; every binding
    made by the body is discarded on exit. Counting cannot move a sampled
    computation into the parent or make a sibling's name available. -/
private theorem inScope_run (body : Build Unit) (outer : BuildState)
    (uses : Option (List (Expr × Nat))) :
    (inScope body uses).run outer =
      let inner := (body.run {outer with depth := outer.depth+1, uses := uses.getD outer.uses}).2
      ((), {outer with next := inner.next, lines := inner.lines}) := rfl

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
  if atom || (ctx.textWidth text ≤ 88 && !repeated && ByteQuery.scalarTotal e) then return text
  let name ← fresh "byteScalar"
  emit (name ++ " = " ++ text)
  modify fun s => {s with scalars := (e,name) :: s.scalars}
  return name

private def word (ctx : Context) (e : Expr) : Build String := scalar ctx (ctx.prepare e)

/-- Total evaluation in the checkpoint environment does not make a printed
    sampled operation movable across a failing byte producer. This predicate
    only recognizes the existing expression syntax; it defines no new scalar
    semantics or source identity. -/
private def containsSample (sampledRef : SSA.Ref → Bool) : Expr → Bool
  | .sampledHash _ | .sampledUnary _ _ _ => true
  | .unary _ argument => containsSample sampledRef argument
  | .binary _ left right => containsSample sampledRef left || containsSample sampledRef right
  | .ternary _ a b c => containsSample sampledRef a || containsSample sampledRef b || containsSample sampledRef c
  | .ref ref => sampledRef ref
  | .lit _ => false

/-- Preserve the original select's predicate before preparing shared bytes.
    An unbound sampled predicate needs this binding even for one lazy choice:
    a later partial common producer may fail before an inline predicate runs.
    A pure short single-use predicate still needs no additional local. -/
private def bindSharedCondition (ctx : Context) (prepared : Expr) (uses : Nat)
    (condition : String) : Build String := do
  let atom := match prepared with | .ref _ | .lit _ => true | _ => false
  let cached := (← get).scalars.any (fun (_,name) => name == condition)
  if cached || (!containsSample ctx.sampledRef prepared && (uses ≤ 1 || atom)) then return condition
  let name ← fresh "byteScalar"
  emit (name ++ " = " ++ condition)
  modify fun s => {s with scalars := (prepared,name) :: s.scalars}
  return name

/-- This is the actual formatter state operation. For every sampled predicate
    not already named, it appends exactly one binding before subsequent byte
    preparation and publishes that name, independently of its use count. The
    public formatter's callback and final text ordering remain integration
    boundaries checked separately. -/
private theorem bindSharedCondition_sample (ctx : Context) (state : BuildState) (prepared : Expr)
    (uses : Nat) (condition : String) (sample : containsSample ctx.sampledRef prepared = true)
    (uncached : state.scalars.any (fun (_,name) => name == condition) = false) :
    (bindSharedCondition ctx prepared uses condition).run state =
      let name := "byteScalar" ++ toString state.site ++ "_" ++ toString state.next
      (name,{state with
        next := state.next+1
        lines := state.lines.push
          (String.ofList (List.replicate (4*state.depth) ' ') ++ name ++ " = " ++ condition)
        scalars := (prepared,name) :: state.scalars}) := by
  simp [bindSharedCondition,sample,uncached,fresh,emit,String.append_assoc]
  rfl

/-- An operand inside a lazy list/word choice must remain an expression.
    Existing scalar bindings can be reused, but this printer cannot emit a
    new prerequisite outside the selected arm. -/
private def inlineScalar (ctx : Context) (cached : List (Expr × String)) (e : Expr) : String :=
  if let some (_,name) := cached.find? (·.1 == e) then name
  else if (ScalarViews.packedLength? e).isSome then ctx.scalarText e
  else match e with
    | .ref _ | .lit _ | .sampledHash _ => ctx.scalarText e
    | .unary op a => unaryText op (inlineScalar ctx cached a)
    | .sampledUnary _ op a => unaryText op (inlineScalar ctx cached a) true
    | .binary op a b => binaryText op (inlineScalar ctx cached a) (inlineScalar ctx cached b)
    | .ternary op a b c => "evm." ++ (instrName ⟨op,[]⟩).toLower ++ "(" ++
        String.intercalate ", " [inlineScalar ctx cached a,inlineScalar ctx cached b,
          inlineScalar ctx cached c] ++ ")"

private def bindValue (ctx : Context) (v : Value) (text : String) : Build String := do
  -- Partial leaves must be evaluated at their recursive position. A later
  -- sibling can emit a selection before the enclosing concat is printed;
  -- retaining a short failing source as text would reverse that order.
  if ctx.textWidth text ≤ 88 && ByteQuery.total v then return text
  let name ← fresh "bytePart"
  emit (name ++ " = " ++ text)
  modify fun s => {s with values := (v,name) :: s.values}
  return name

/-- This reading primitive is exact concatenation of its operands. It makes
    no claim about canonical padding, text encoding, or a Solidity source type. -/
private def dynamicFrame (ctx : Context) : Value → Option (Value × Value × Value)
  | .concat offset (.concat length payload)
  | .concat (.concat offset length) payload => do
    guard (ctx.abiOffset offset && ByteQuery.width length == some (numeral 32))
    return (offset,length,payload)
  | _ => none

private def dynamicPlan (ctx : Context) : LayoutFacts.Plan → Option (Value × Value × LayoutFacts.Plan)
  | .concat (.value offset) (.concat (.value length) payload)
  | .concat (.concat (.value offset) (.value length)) payload => do
    guard (ctx.abiOffset offset && ByteQuery.width length == some (numeral 32))
    return (offset,length,payload)
  | _ => none

/-- A plan containing only the original byte constructors can use the same
    small lazy expression notation as those constructors. Layout guards and
    exceptional overlays deliberately have no expression conversion. -/
private def plainValue : LayoutFacts.Plan → Option Value
  | .value bytes => some bytes
  | .concat left right => return .concat (← plainValue left) (← plainValue right)
  | .slice bytes offset size => return .slice (← plainValue bytes) offset size
  | .select condition yes no => return .select condition (← plainValue yes) (← plainValue no)
  | .guarded .. | .fallback .. => none

/-- A recovered constructor tree and its original immutable byte value have
    exactly the same evaluation. This lets a plan reuse a value prepared by
    an ancestor guard without replaying its choice or sampled operands. -/
private theorem plainValue_eval (plan : LayoutFacts.Plan) (bytes : Value)
    (found : plainValue plan = some bytes) (env : Environment) :
    bytes.eval env = plan.eval env := by
  induction plan generalizing bytes with
  | value input =>
    simp only [plainValue,Option.some.injEq] at found
    subst bytes
    rfl
  | concat left right ihLeft ihRight =>
    cases leftFound : plainValue left with
    | none => simp [plainValue,leftFound] at found
    | some leftValue =>
      cases rightFound : plainValue right with
      | none => simp [plainValue,leftFound,rightFound] at found
      | some rightValue =>
        simp [plainValue,leftFound,rightFound] at found
        subst bytes
        simp only [Value.eval,LayoutFacts.Plan.eval,ihLeft _ leftFound,ihRight _ rightFound]
  | slice source offset size ih =>
    cases sourceFound : plainValue source with
    | none => simp [plainValue,sourceFound] at found
    | some sourceValue =>
      simp [plainValue,sourceFound] at found
      subst bytes
      simp only [Value.eval,LayoutFacts.Plan.eval,ih _ sourceFound]
  | select condition yes no ihYes ihNo =>
    cases yesFound : plainValue yes with
    | none => simp [plainValue,yesFound] at found
    | some yesValue =>
      cases noFound : plainValue no with
      | none => simp [plainValue,yesFound,noFound] at found
      | some noValue =>
        simp [plainValue,yesFound,noFound] at found
        subst bytes
        simp only [Value.eval,LayoutFacts.Plan.eval,ihYes _ yesFound,ihNo _ noFound]
  | guarded | fallback => simp [plainValue] at found

private def cachedPlan (values : List (Value × String)) (plan : LayoutFacts.Plan) : Option String := do
  -- Most plans begin without a prepared byte value. Avoid rebuilding their
  -- constructor tree merely to search an empty lexical cache.
  if values.isEmpty then none else
    let bytes ← plainValue plan
    (values.find? (·.1 == bytes)).map (·.2)

private def smallPlanText (ctx : Context) (plan : LayoutFacts.Plan) : Option String := do
  let bytes ← plainValue plan
  guard (bytes.nodes ≤ 6)
  guard (BytePresentation.legacyCompatible ctx.facts.ranges bytes)
  let text := ctx.legacyText bytes
  guard (ctx.textWidth text ≤ 88)
  return text

mutual
/-- Large selections become branch-local assignments. Whole images become
    explicit finite overlays; they never query a hidden mutable heap.
    Small expressions retain the established lazy notation. -/
private partial def value (ctx : Context) (v : Value) : Build String := do
  if let some (_,name) := (← get).values.find? (·.1 == v) then return name
  if let some padded := BytePresentation.padding? ctx.facts.ranges v then
    return ← bindValue ctx v ("pad_right_32(" ++ (← value ctx padded.body) ++ ")")
  if let some projected := BytePresentation.prefix? ctx.facts.ranges v then
    return ← bindValue ctx v (s!"pad_slice(bytes{projected.site}, 0, " ++
      (← word ctx projected.size) ++ ")")
  match v with
  | .empty => pure "empty"
  | .saved pc _ => pure ("bytes" ++ toString pc)
  | .region reference _ => pure reference.text
  | .returnedPrefix pc capacity =>
    return "prefix(returndata" ++ toString pc ++ ", " ++ (← word ctx capacity) ++ ")"
  | .word e => return "be32(" ++ (← word ctx e) ++ ")"
  | .byte e => return "byte(" ++ (← word ctx e) ++ ")"
  | .zero n => return "zero_bytes(" ++ (← word ctx n) ++ ")"
  | .source kind site offset size =>
    let offset ← word ctx offset
    let size ← word ctx size
    bindValue ctx v (ctx.sourceText kind site offset size)
  | .storageWords site first count =>
    let first ← word ctx first
    let count ← word ctx count
    bindValue ctx v (s!"storage_words_at({site}, first_key=" ++ first ++ ", count=" ++ count ++ ")")
  | .concat a b =>
    if let some (offset,length,payload) := dynamicFrame ctx v then
      bindValue ctx v (← frameText ctx offset length payload)
    else
      let a ← value ctx a
      let b ← value ctx b
      bindValue ctx v ("(" ++ a ++ " ++ " ++ b ++ ")")
  | .slice source offset size =>
    let source ← value ctx source
    let offset ← word ctx offset
    let size ← word ctx size
    bindValue ctx v ("pad_slice(" ++ source ++ ", " ++ offset ++ ", " ++ size ++ ")")
  | .select condition yes no =>
    -- Keeping a genuinely small conditional inline also keeps both arms
    -- lazy. Never emit either arm's prerequisites before the condition.
    if v.nodes ≤ 6 && BytePresentation.legacyCompatible ctx.facts.ranges v then
      let inline_ := ctx.legacyText v
      if ctx.textWidth inline_ ≤ 88 then return inline_
    let result ← fresh "bytePart"
    assignValue ctx result (.select condition yes no)
    modify fun s => {s with values := (v,result) :: s.values}
    pure result
  | .imageSlice previous start size =>
    if let some view := ByteImageView.patch? v then
      return ← patchWindow ctx view.patch
    let result ← fresh "bytePart"
    generate ctx result previous start size
    modify fun s => {s with values := (v,result) :: s.values}
    pure result
  | .imageWrite previous start words data =>
    imageWrite ctx ⟨previous,start,words,data⟩

/-- Keep partial, source-backed, or visibly sampled operands at their recursive evaluation
    position. A later child can emit a lazy decision before the final compact
    call is printed; leaving an earlier failing/source operand inline there
    would reverse the original order. Bindings stay in the selected scope. -/
private partial def imageWord (ctx : Context) (expression : Expr) : Build String := do
  let text ← word ctx expression
  if ByteQuery.scalarTotal expression &&
      !containsSample ctx.sampledRef (ctx.prepare expression) then return text
  if (← get).scalars.any (fun (_,name) => name == text) then return text
  let name ← fresh "byteScalar"
  emit (name ++ " = " ++ text)
  modify fun state => {state with scalars := (ctx.prepare expression,name) :: state.scalars}
  return name

private partial def imageValue (ctx : Context) (input : Value) : Build String := do
  let text ← value ctx input
  if ByteQuery.total input && input.sourceSites.isEmpty &&
      !input.exprs.any (fun expression => containsSample ctx.sampledRef (ctx.prepare expression)) then return text
  if (← get).values.any (fun (old,_) => old == input) then return text
  let name ← fresh "bytePart"
  emit (name ++ " = " ++ text)
  modify fun state => {state with values := (input,name) :: state.values}
  return name

/-- Whole images used inside local updates are ordinary immutable values.
    Traverse each child through the lexical cache instead of recursively
    duplicating its full per-byte formula in both length and selection tests.
    The pure primitive retains exact extent and the word-width check. -/
private partial def imageWrite (ctx : Context) (write : ByteImageView.Write) : Build String := do
  let previous ← imageValue ctx write.previous
  let start ← imageWord ctx write.start
  let data ← imageValue ctx write.data
  let mode := if write.words then "word_starts_wrap" else "linear"
  bindValue ctx write.value ("overlay_image(background=" ++ previous ++
    ", writes=[" ++ mode ++ "(at=" ++ start ++ ", data=" ++ data ++ ")])")

/-- This exact finite-window view is used only when the existing plan emits
    a nested raw Value. Its conservative image dependencies remain intact;
    no top-level layout plan or its chosen dependency spelling is bypassed. -/
private partial def patchWindow (ctx : Context) (patch : ByteImageView.Patch) : Build String := do
  let base ← imageWord ctx patch.base
  let size ← imageWord ctx patch.size
  let previous ← imageValue ctx patch.previous
  let point ← imageWord ctx patch.point
  let data ← imageValue ctx patch.data
  bindValue ctx patch.value ("patch_window(base=" ++ base ++ ", length=" ++ size ++
    ", before=" ++ previous ++ ", at=" ++ point ++ ", data=" ++ data ++ ")")

private partial def frameText (ctx : Context) (offset length payload : Value) : Build String := do
  let offset ← value ctx offset
  let length ← value ctx length
  let payload ← value ctx payload
  return "abi_dynamic_frame(offset_word=" ++ offset ++ ", length_word=" ++ length ++
    ", payload=" ++ payload ++ ")"

private partial def framePlanText (ctx : Context) (offset length : Value)
    (payload : LayoutFacts.Plan) : Build String := do
  let offset ← value ctx offset
  let length ← value ctx length
  let payload ← planValue ctx payload
  return "abi_dynamic_frame(offset_word=" ++ offset ++ ", length_word=" ++ length ++
    ", payload=" ++ payload ++ ")"

/-- The same destination is assigned in every nested arm. This avoids
    introducing a chain of aliases merely to bring a value out of branches. -/
private partial def assignValue (ctx : Context) (target : String) (v : Value) : Build Unit := do
  if let some (_,name) := (← get).values.find? (·.1 == v) then
    emit (target ++ " = " ++ name)
    return
  if let some padded := BytePresentation.padding? ctx.facts.ranges v then
    emit (target ++ " = pad_right_32(" ++ (← value ctx padded.body) ++ ")")
    return
  if let some projected := BytePresentation.prefix? ctx.facts.ranges v then
    emit (target ++ s!" = pad_slice(bytes{projected.site}, 0, " ++
      (← word ctx projected.size) ++ ")")
    return
  match v with
  | .select condition yes no =>
    if v.nodes ≤ 6 && BytePresentation.legacyCompatible ctx.facts.ranges v then
      let inline_ := ctx.legacyText v
      if ctx.textWidth inline_ ≤ 88 then
        emit (target ++ " = " ++ inline_)
        return
    let conditionText ← word ctx condition
    emit ("if " ++ conditionText ++ " != 0 {")
    let yesContext := {ctx with facts := ctx.facts.branch condition true}
    let noContext := {ctx with facts := ctx.facts.branch condition false}
    inScope (assignValue yesContext target yes) (some (scalarUses yesContext yes))
    emit "} else {"
    inScope (assignValue noContext target no) (some (scalarUses noContext no))
    emit "}"
  | .imageSlice previous start size =>
    if let some view := ByteImageView.patch? v then
      emit (target ++ " = " ++ (← patchWindow ctx view.patch))
    else generate ctx target previous start size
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
  let plan := (ctx.layout input).getD (LayoutFacts.recover ctx.facts input)
  assignPlan ctx target plan

/-- The same structured tree supplies rendering and final dependency closure.
    A layout condition is displayed as a pure choice with its exact fallback;
    it never becomes a require on the source program. -/
private partial def assignPlan (ctx : Context) (target : String) (plan : LayoutFacts.Plan) : Build Unit := do
  if let some name := cachedPlan (← get).values plan then
    emit (target ++ " = " ++ name)
    return
  if let some bytes := plainValue plan then
    if let some padded := BytePresentation.padding? ctx.facts.ranges bytes then
      emit (target ++ " = pad_right_32(" ++ (← value ctx padded.body) ++ ")")
      return
    if let some projected := BytePresentation.prefix? ctx.facts.ranges bytes then
      emit (target ++ s!" = pad_slice(bytes{projected.site}, 0, " ++
        (← word ctx projected.size) ++ ")")
      return
  match plan with
  | .value bytes => assignValue ctx target bytes
  | .fallback window => finiteWindow ctx target window
  | plan@(.concat left right) => do
      if let some (offset,length,payload) := dynamicPlan ctx plan then
        emit (target ++ " = " ++ (← framePlanText ctx offset length payload))
      else
        let left ← planValue ctx left
        let right ← planValue ctx right
        emit (target ++ " = (" ++ left ++ " ++ " ++ right ++ ")")
  | .slice bytes offset size => do
      let bytes ← planValue ctx bytes
      let offset ← word ctx offset
      let size ← word ctx size
      emit (target ++ " = pad_slice(" ++ bytes ++ ", " ++ offset ++ ", " ++ size ++ ")")
  | plan@(.select condition yes no) => do
      if let some shared := SharedWindow.extract? plan then
        finiteSharedWindow ctx target shared
        return
      if let some text := smallPlanText ctx plan then
        emit (target ++ " = " ++ text)
        return
      let text ← word ctx condition
      emit ("if " ++ text ++ " != 0 {")
      let yesContext := {ctx with facts := ctx.facts.branch condition true}
      let noContext := {ctx with facts := ctx.facts.branch condition false}
      inScope (assignPlan yesContext target yes) (some (planUses yesContext yes))
      emit "} else {"
      inScope (assignPlan noContext target no) (some (planUses noContext no))
      emit "}"
  | .guarded checked yes no => do
      let mut words := []
      for e in checked.flatMap ByteLift.Test.words do
        if !words.any (fun (old,_) => old == e) then words := words ++ [(e,← word ctx e)]
      let mut values := []
      for bytes in checked.flatMap ByteLift.Test.values do
        if !values.any (fun (old,_) => old == bytes) then values := values ++ [(bytes,← value ctx bytes)]
      let cached := (← get).scalars
      let showWord := fun e => ((words.find? (·.1 == e)).map (·.2)).getD
        (((cached.find? (·.1 == ctx.prepare e)).map (·.2)).getD (ctx.scalarText (ctx.prepare e)))
      let showValue := fun bytes => ((values.find? (·.1 == bytes)).map (·.2)).getD (ctx.legacyText bytes)
      let tests := checked.map (ByteLift.Test.text showWord showValue)
      match tests with
      | [] => assignPlan ctx target yes
      | _ =>
        match tests with
        | [] => pure ()
        | [test] => emit ("if " ++ test ++ " {")
        | _ =>
          let layout ← fresh "byteLayout"
          emit (layout ++ " = layout_checks(")
          inScope do
            for (test,k) in tests.zipIdx do
              emit (test ++ (if k+1 == tests.length then "" else ","))
          emit ")"
          emit ("if " ++ layout ++ " {")
        let yesContext := {ctx with facts := {ctx.facts with
          assumptions := checked ++ ctx.facts.assumptions}}
        inScope (assignPlan yesContext target yes) (some (planUses yesContext yes))
        emit "} else {"
        inScope (assignPlan ctx target no) (some (planUses ctx no))
        emit "}"

private partial def planValue (ctx : Context) (plan : LayoutFacts.Plan) : Build String := do
  if let some name := cachedPlan (← get).values plan then return name
  if let some bytes := plainValue plan then
    if let some padded := BytePresentation.padding? ctx.facts.ranges bytes then
      return ← bindValue ctx bytes ("pad_right_32(" ++ (← value ctx padded.body) ++ ")")
    if let some projected := BytePresentation.prefix? ctx.facts.ranges bytes then
      return ← bindValue ctx bytes (s!"pad_slice(bytes{projected.site}, 0, " ++
        (← word ctx projected.size) ++ ")")
  match plan with
  | .value bytes => value ctx bytes
  | plan@(.concat left right) => do
      if let some (offset,length,payload) := dynamicPlan ctx plan then
        return ← framePlanText ctx offset length payload
      let left ← planValue ctx left
      let right ← planValue ctx right
      let text := "(" ++ left ++ " ++ " ++ right ++ ")"
      if ctx.textWidth text ≤ 88 then return text
      let name ← fresh "bytePart"
      emit (name ++ " = " ++ text)
      return name
  | .slice bytes offset size => do
      let bytes ← planValue ctx bytes
      let offset ← word ctx offset
      let size ← word ctx size
      return "pad_slice(" ++ bytes ++ ", " ++ offset ++ ", " ++ size ++ ")"
  | plan@(.select ..) => do
      if let some text := smallPlanText ctx plan then return text
      let name ← fresh "bytePart"
      assignPlan ctx name plan
      return name
  | other => do
      let name ← fresh "bytePart"
      assignPlan ctx name other
      return name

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


/-- Share an exact finite placement prefix between two windows. Query words
    and the suffix list use the same lazy choice. Only the common producers
    are prepared outside it; branch-private data such as a captured tail word
    stays inside the selected list expression. SharedWindow.extract_eval
    proves this view equals the original structured choice. -/
private partial def finiteSharedWindow (ctx : Context) (target : String)
    (view : SharedWindow.View) : Build Unit := do
  let condition ← word ctx view.condition
  let prepared := ctx.prepare view.condition
  -- Query start, query size and the write suffix may each select an arm.
  -- Sampled predicates retain their original position even when only the
  -- suffix varies; repeated pure predicates still share one existing value.
  let condition ← bindSharedCondition ctx prepared view.choiceUses condition
  let strictWord := fun expression => do
    let text ← word ctx expression
    if ByteQuery.scalarTotal expression then return text
    let name ← fresh "byteScalar"
    emit (name ++ " = " ++ text)
    return name
  let strictValue := fun input => do
    let text ← value ctx input
    if ByteQuery.total input then return text
    if (← get).values.any (fun (old,_) => old == input) then return text
    let name ← fresh "bytePart"
    emit (name ++ " = " ++ text)
    modify fun s => {s with values := (input,name) :: s.values}
    return name
  let background ← strictValue view.background
  let mut common := []
  for block in view.common do
    let start ← strictWord block.start
    let data ← strictValue block.data
    common := common ++ [(block.words,start,data)]
  let cached := (← get).scalars
  let showWord := fun expression => inlineScalar ctx cached (ctx.prepare expression)
  let queryWord := fun yes no =>
    if yes == no then showWord yes else
      "(" ++ condition ++ " != 0 ? " ++ showWord yes ++ " : " ++ showWord no ++ ")"
  let placement := fun words start data =>
    (if words then "word_starts_wrap" else "linear") ++ "(at=" ++ start ++ ", data=" ++ data ++ ")"
  let suffix := fun (blocks : List ByteLift.Block) =>
    blocks.map fun block => placement block.words (showWord block.start) (ctx.legacyText block.data)
  let yes := suffix view.yesWrites
  let no := suffix view.noWrites
  emit (target ++ " = overlay_slice(")
  inScope do
    emit ("start=" ++ queryWord view.yesStart view.noStart ++ ", length=" ++
      queryWord view.yesSize view.noSize ++ ",")
    emit ("background=" ++ background ++ ", writes=[")
    inScope do
      for (words,start,data) in common do emit (placement words start data ++ ",")
    if yes.isEmpty && no.isEmpty then emit "]"
    else if no.isEmpty then
      emit ("] ++ (" ++ condition ++ " != 0 ? [")
      inScope do
        for item in yes do emit (item ++ ",")
      emit "] : [])"
    else if yes.isEmpty then
      emit ("] ++ (" ++ condition ++ " != 0 ? [] : [")
      inScope do
        for item in no do emit (item ++ ",")
      emit "])"
    else
      emit ("] ++ (" ++ condition ++ " != 0 ? [")
      inScope do
        for item in yes do emit (item ++ ",")
      emit "] : ["
      inScope do
        for item in no do emit (item ++ ",")
      emit "])"
  emit ")"


end

/-- Pure rendering entry, also exposed to scope/capture regressions. Names
    are local to this source checkpoint and do not replace producer IDs. -/
def renderPlan (ctx : Context) (site : Nat) (plan : LayoutFacts.Plan) : Code :=
  let uses := planUses ctx plan
  let (result,s) := (planValue ctx plan).run {site, uses}
  ⟨s.lines,result⟩

/-- Emission and dependency closure use the same analysis of this operand.
    A cached plan belongs only to the input accepted by the layout callback. -/
def Context.planFor (ctx : Context) (input : Value) : LayoutFacts.Plan :=
  match ctx.layout input with
  | some plan => plan
  | none => LayoutFacts.recover ctx.facts (ctx.analyze input)

def render (ctx : Context) (site : Nat) (input : Value) : Code :=
  renderPlan ctx site (ctx.planFor input)

private def fieldText (ctx : Context) (acc : Array String) : MemoryOperands.Fields → Build (Array String)
  | .scalar e => do return acc.push (← word ctx e)
  | .capture site => pure (acc.push s!"decode32(bytes{site})")
  | .append l r => do fieldText ctx (← fieldText ctx acc l) r

private def frameFields (ctx : Context) : MemoryOperands.CallFrame → Build (Array String)
  | .selector _ => pure #[]
  | .append frame fields => do fieldText ctx (← frameFields ctx frame) fields

/-- The selector is obtained from the high four bytes of the actual EVM
    word. Field order follows the original immutable concatenation tree. -/
def renderCallData (ctx : Context) (site : Nat) (input : Value) : Code := Id.run do
  let plan := ctx.planFor input
  if let some bytes := plainValue plan then
    if let some ⟨frame,_⟩ := MemoryOperands.callFrame? bytes then
      let bytes := frame.selectorBytes
      if bytes.data.any (· != 0) then
        let (fields,s) := (frameFields ctx frame).run {site,uses := planUses ctx plan}
        let selector := "0x" ++ Hex.bytesToHex bytes
        return ⟨s.lines,"abi.encodeWithSelector(" ++ String.intercalate ", " (selector :: fields.toList) ++ ")"⟩
  return renderPlan ctx site plan

/-- Read a whole word directly from a versioned region when the final byte
    layout selects a single indexed element. Keep both the byte extent and
    the index in the output, using the same scoped scalar printer. -/
def renderWord (ctx : Context) (site : Nat) (input : Value) : Code :=
  let plan := ctx.planFor input
  match MemoryOperands.regionWord? plan with
  | some ⟨field,_⟩ =>
    let (result,s) := (do
      let index ← word ctx field.index
      let length ← word ctx field.length
      return "words32(" ++ field.region.text ++ ", byte_length=" ++ length ++ ")[" ++ index ++ "]"
      : Build String).run {site,uses := planUses ctx plan}
    ⟨s.lines,result⟩
  | none =>
    let result := renderPlan ctx site plan
    {result with value := "decode32(" ++ result.value ++ ")"}

/-- An existing capture name can itself be the result of every branch; no
    extra bytePart/copy is required before binding bytesN or sourceBytesN. -/
def renderAssignment (ctx : Context) (site : Nat) (input : Value) (target : String) : String :=
  let plan := ctx.planFor input
  let uses := planUses ctx plan
  let (_,s) := (assignPlan ctx target plan).run {site, uses}
  String.intercalate "\n" s.lines.toList

end Decompiler.Reading.ByteText
