import Decompiler.High.KernelReplay
import Lean

/-!
Kernel-only replay of a supplied file. The Python driver includes this
source in the saved proof. No part of it is imported by the CLI.

The kernel must compare the exact literal and parse even a compact binder
such as (x2..x4). The fixed parser calls String.splitOn, whose termination
argument uses a well-founded fixpoint. Unfold a bounded number of steps
and prove equality to the pinned functions for all remaining inputs.
-/
namespace Decompiler.FileReplay
open Lean
universe u v
open private EvmLang.High.decode from EvmLang.Codec

/-- The range reader accepts at most 164 bytes. Allow two comparisons per
    byte for `..` and a final end check. Lean's `WellFounded.fix` uses
    classical choice, so expose these steps by structural recursion.
    At zero the original fixpoint handles the rest of the input. -/
private noncomputable def shallowFix {α : Sort u} {C : α → Sort v} {r : α → α → Prop}
    (w : WellFounded r)
    (step : (x : α) → ((y : α) → r y x → C y) → C x) : (x : α) → C x :=
  Nat.rec (motive := fun _ => (x : α) → C x) (w.fix step)
    (fun _ recur x => step x (fun y _ => recur y)) (2 * 164 + 1)

private theorem shallowFix_eq {α : Sort u} {C : α → Sort v} {r : α → α → Prop}
    (w : WellFounded r)
    (step : (x : α) → ((y : α) → r y x → C y) → C x) :
    shallowFix w step = w.fix step := by
  unfold shallowFix
  generalize 2 * 164 + 1 = fuel
  induction fuel with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [ih]
    exact (WellFounded.fix_eq w step x).symm

private def replaceFix (e : Lean.Expr) : Lean.Expr :=
  e.replace fun
    | .const ``WellFounded.fix us => some (.const ``shallowFix us)
    | _ => none

elab "rangeSplit%" : term => do
  let .defnInfo d ← getConstInfo ``String.splitOnAux._unary | throwError "Expected the Lean string splitter"
  return replaceFix d.value

private noncomputable def splitAux : String → String →
    ((_ : String.Pos.Raw) ×' (_ : String.Pos.Raw) ×' (_ : String.Pos.Raw) ×' List String) → List String := rangeSplit%

private noncomputable def splitTokens (s t : String) : List String := if t == "" then [s] else splitAux s t ⟨0,0,0,[]⟩

private theorem split_eq : splitTokens = @String.splitOn := by
  funext s t
  unfold splitTokens splitAux
  rw [shallowFix_eq]
  rfl'

open Lean.Meta

/-- Rebuild just the paths from the expression and declaration readers
    to the splitter. Each substitution uses congrArg with its own checked
    equality. Separate auxiliary definitions keep large recursion bounds
    out of conversion at the callers. -/
private def liftPath (env : Environment) (mod : ModuleIdx) : Nat → Name → MetaM (Option (Lean.Expr × Lean.Expr))
  | 0,_ => return none
  | n+1,c => do
    if c == ``String.splitOn then return some (mkConst ``splitTokens,mkConst ``split_eq)
    unless env.getModuleIdxFor? c == some mod do return none
    let some (.defnInfo info) := env.find? c | return none
    if !info.levelParams.isEmpty then return none
    let mut term := info.value
    let mut proof ← mkEqRefl (mkConst c)
    let mut changed := false
    for name in info.value.getUsedConstants do
      let some (alt,h) ← liftPath env mod n name | continue
      changed := true
      let swapped := fun x => term.replace (fun e => if e.isConstOf name then some x else none)
      let f ← withLocalDeclD `operand (← inferType (mkConst name)) fun x => mkLambdaFVars #[x] (swapped x)
      let step ← mkCongrArg f h
      -- The affected parsing functions all live in Type.
      proof := mkApp6 (mkConst ``Eq.trans [1]) info.type (swapped alt) term (mkConst c) step proof
      term := swapped alt
    if !changed then return none
    let name ← mkAuxDeclName `specialized
    let specialization ← mkAuxDefinition name info.type term (compile := false)
    let target ← mkEq specialization (mkConst c)
    let related := mkConst (← mkAuxLemma (cache := false) [] target proof)
    return some (specialization,related)

elab "rangeParser% " target:ident : term => do
  let n := mkPrivateNameCore `EvmLang.Codec target.getId
  let env ← getEnv
  let some m := env.getModuleIdxFor? n | throwError "Missing parser module"
  let some (decoder,h) ← liftPath env m 24 n | throwError "No range parser found"
  let t ← inferType decoder
  let eq ← withLocalDeclD `decode t fun x => do
    mkLambdaFVars #[x] (← mkEq x (mkConst n))
  return mkApp4 (mkConst ``Subtype.mk [1]) t eq decoder h

open Decompiler DecompilerBase.Structured EvmLang.High
open private EvmLang.High.expression EvmLang.High.readHex
  EvmLang.High.maxTokens EvmLang.High.maxDocumentBytes EvmLang.High.maxNesting
  EvmLang.High.tokenize EvmLang.High.Plan.pieces EvmLang.High.Document.rawPieces
  from EvmLang.Codec
open private Decompiler.High.Scanned.finish Decompiler.High.Scanned.step from Decompiler.High.Scanned
open private Decompiler.High.Emission.plan Decompiler.High.Emission.plan_eq from Decompiler.High.Emission
open private Decompiler.High.KernelReplay.producer from Decompiler.High.KernelReplay

private noncomputable def expr : { f // f = EvmLang.High.expression } := rangeParser% EvmLang.High.expression

-- Check.lean also exports a different declarations function.
elab "rangeDecls%" : term => return mkConst (mkPrivateNameCore `EvmLang.Codec `EvmLang.High.declarations)
private noncomputable def decls : { f : Nat → List String → Option (List Func × List String) // f = rangeDecls% } :=
  rangeParser% EvmLang.High.declarations

/-- Consume the quoted characters directly, without decoding the whole
    supplied literal once per use. The final theorem requires exact equality
    with that literal. -/
private def size : List Char → Nat
  | [] => 0
  | c::cs => c.utf8Size + size cs

theorem size_eq (cs : List Char) : size cs = (String.ofList cs).utf8ByteSize := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [size,ih,String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_singleton]

def tokens (cs : List Char) :=
  Decompiler.High.Scanned.finish (cs.foldl Decompiler.High.Scanned.step ([],"",false))

theorem tokens_eq (cs : List Char) :
    tokens cs = EvmLang.High.tokenize (String.ofList cs) := by
  rw [← Decompiler.High.Scanned.tokenize_eq,Decompiler.High.Scanned.tokenize,String.toList_ofList]
  rfl

noncomputable def decode (cs : List Char) : Option Document := do
  guard (size cs ≤ EvmLang.High.maxDocumentBytes)
  let "evm-lang"::"osaka"::"message"::policy::rest := tokens cs | none
  let entryGas ← EntryGas.parse policy
  guard (rest.length ≤ EvmLang.High.maxTokens)
  let (code, start) ← match rest with
    | "@code"::"("::s::")"::tail => some (← EvmLang.High.readHex s, tail)
    | _ => some ([], rest)
  let (fs, tail) ← decls.val 1025 start
  let main := match tail with
    | "mut"::"buffer"::"="::"hex\"\""::";"::rest => rest
    | _ => tail
  let (body, []) ← expr.val EvmLang.High.maxNesting true main | none
  return ⟨fs, body, code, entryGas⟩

theorem decode_eq (cs : List Char) : decode cs = EvmLang.High.decode (String.ofList cs) := by
  rw [decode,size_eq,tokens_eq,decls.property,expr.property]
  rfl

/-- Compare the canonical pieces in order. This avoids repeatedly
    normalizing one large concatenation in the kernel. -/
private def bytes (s : String) := s.toByteArray.data.toList

def encode (cs : List Char) : List UInt8 :=
  cs.flatMap fun c => bytes (String.singleton c)

theorem encode_eq (cs : List Char) : encode cs = bytes (String.ofList cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change bytes (String.singleton c) ++ encode cs = _
    rw [ih,String.ofList_cons]
    simp only [bytes,String.toByteArray_append,ByteArray.data_append,Array.toList_append]

theorem join_bytes (parts : List String) :
    parts.flatMap bytes = bytes (String.join parts) := by
  induction parts with
  | nil => rfl
  | cons s more ih =>
    rw [List.flatMap_cons,ih,String.join_cons]
    simp only [bytes,String.toByteArray_append,ByteArray.data_append,Array.toList_append]

def printedBytes (d : Document) : List UInt8 :=
  ((EvmLang.High.Plan.pieces (Decompiler.High.Emission.plan d)).map (Piece.text true)).flatMap bytes

theorem printed_eq (d : Document) : printedBytes d = bytes d.pretty := by
  rw [printedBytes,Decompiler.High.Emission.plan_eq,Document.pretty,Document.render,join_bytes]
  rfl

theorem canonical {d : Document} {cs : List Char} (h : printedBytes d = encode cs) :
    d.pretty = String.ofList cs := by
  rw [printed_eq,encode_eq] at h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))

def branches := Decompiler.High.KernelReplay.producer

private noncomputable def checkText (make : Producer) (src : ByteArray) (cs : List Char) : Bool :=
  match make src with
  | .ok e => decide (e.source = src) && decide (printedBytes e.document = encode cs) &&
      decide (decode cs = some e.document) && e.document.valid
  | .error _ => false

open private Decompiler.High.Publication.bound from Decompiler.High.Publication

/-- The supplied literal has exactly the same acceptance condition as
    requesting the full publication from this producer. -/
theorem checkText_iff (make : Producer) (src : ByteArray) (cs : List Char) :
    checkText make src cs = true ↔
      Decompiler.High.Publication.text true make src = .ok (String.ofList cs) := by
  unfold checkText Decompiler.High.Publication.text Decompiler.High.Publication.request
  cases h : make src with
  | error err => simp [bind,Except.bind]
  | ok e =>
    simp only [bind,Except.bind,Decompiler.High.Emission.texts_spec,Document.texts_eq,
      Decompiler.High.Publication.bound,Document.roundtrips]
    by_cases sameText : e.document.pretty = String.ofList cs
    · have spell : printedBytes e.document = encode cs := by rw [printed_eq,encode_eq,sameText]
      simp [spell,decode_eq,sameText]
      split <;> simp_all [pure,Except.pure,throw,throwThe]
    · have wrong : printedBytes e.document ≠ encode cs := fun hit => sameText (canonical hit)
      simp [wrong]
      split <;> simp [pure,Except.pure,throw,throwThe,sameText]

/-- Neither the choice of producer nor the quoted character list is a
    premise about the program. Both witnesses are checked against the
    supplied bytecode and complete file, including all charges. -/
theorem sound {make src text} (cs : List Char) (input : String.ofList cs = text)
    (hit : checkText make src cs = true) : FinalTextCorrect src text := by
  have accepted := (checkText_iff _ _ _).mp hit
  rw [input, Decompiler.High.Publication.text_eq] at accepted
  cases h : Decompiler.High.Publication.output make src with
  | error err => simp [h,Except.map] at accepted
  | ok out =>
    have eq : out.text = text := by simpa [h,Except.map] using accepted
    rw [← eq]
    exact (actual_output_sound make (Decompiler.High.Publication.output make)
      (Decompiler.High.Publication.output_eq make) h).1

elab "fileChars% " s:str : term => return toExpr s.getString.toList

end Decompiler.FileReplay
