import Decompiler.High.ObservationLimits.Prefixes
import DecompilerBase.Formal.Structured

/-!
A source-level obstruction to every structured producer. Only the first
byte is fixed. Any suffix and every ordinary invocation are admitted,
including insufficient gas and static contexts.
-/
namespace Decompiler.High.ObservationLimits
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Decompiler (Invocation)

/-- These Osaka operations observe at least the first stack operand
    even when it is absent and the operation faults. -/
inductive RecordsOperand : UInt8 → Operation → Prop
  | destroy : RecordsOperand 0xff .SELFDESTRUCT
  | call : RecordsOperand 0xf1 .CALL
  | callcode : RecordsOperand 0xf2 .CALLCODE
  | delegate : RecordsOperand 0xf4 .DELEGATECALL
  | static : RecordsOperand 0xfa .STATICCALL
  | create : RecordsOperand 0xf0 .CREATE
  | create2 : RecordsOperand 0xf5 .CREATE2
  | sload : RecordsOperand 0x54 .SLOAD
  | sstore : RecordsOperand 0x55 .SSTORE
  | tload : RecordsOperand 0x5c .TLOAD
  | tstore : RecordsOperand 0x5d .TSTORE

/-- A sufficient condition for non-representability. Other sources
    may also lack a structured rendering. -/
def Obstruction (src : ByteArray) : Prop :=
  ∃ b op, src[0]? = some b ∧ RecordsOperand b op

theorem decoded_first {src : ByteArray} {b : UInt8} {op : Operation}
    (inv : Invocation) (head : src[0]? = some b) (effect : RecordsOperand b op) :
    (inv.start src).decodedOp = some op := by
  have size : 0 < src.size := by
    by_contra absent
    rw [getElem?_neg src 0 absent] at head
    contradiction
  have first : src[0] = b := by
    rw [getElem?_pos src 0 size] at head
    exact Option.some.inj head
  unfold State.decodedOp State.decoded
  change (do
    let (op,arg) ← Decode.decodeAt src 0
    if op.availableInFork .Osaka then some (op,arg) else none).map Prod.fst = some op
  rw [Decode.decodeAt,dite_eq_left size,first]
  cases effect <;> rfl

private theorem missing {s : State} {b : UInt8} {op : Operation}
    (effect : RecordsOperand b op) (empty : s.stack = []) (t : State) :
    ∃ e es, operationEvents op s t = e::es ∧ ¬ Explicit e := by
  have absent : ¬ s.stack.head?.isSome := by rw [empty]; decide
  cases effect
  case destroy => exact ⟨_,_,rfl,absent⟩
  all_goals exact ⟨_,_,rfl,fun h => absent h.1⟩

/-- The actual reference transition has an event before any possible
    exit. No premise about final gas or exception priority is needed. -/
theorem reference_record {src : ByteArray} (blocked : Obstruction src) (inv : Invocation)
    (ordinary : precompileActive (inv.start src) = false) :
    ∃ e es, reference.step (inv.start src) = some (Decompiler.Osaka.next (inv.start src),e::es) ∧
      ¬ Explicit e := by
  obtain ⟨b,op,head,effect⟩ := blocked
  have decoded := decoded_first inv head effect
  let s := inv.start src
  let t := Decompiler.Osaka.next s
  obtain ⟨e,rest,events,bad⟩ := missing (s := s) effect rfl t
  refine ⟨e,rest ++ observeExit t,?_,bad⟩
  change some (t,observe s t) = _
  change s.decodedOp = some op at decoded
  change precompileActive s = false at ordinary
  simp only [observe,show s.isRunning = true from rfl,ite_true,ordinary,Bool.false_eq_true,
    ite_false,decoded,events,List.cons_append]
  rfl

theorem reference_prefix {src : ByteArray} (blocked : Obstruction src) (inv : Invocation)
    (ordinary : precompileActive (inv.start src) = false) :
    ∃ e, DecompilerBase.Structured.Prefix reference (inv.start src) [e] ∧ ¬ Explicit e := by
  obtain ⟨e,rest,step,bad⟩ := reference_record blocked inv ordinary
  exact ⟨e,⟨1,rest,_,Steps.one step⟩,bad⟩

/-- Any source prefix can be used, even with earlier visible events,
    provided no child-capable operation has been attempted yet. -/
theorem inequivalent_of_prefix {src : ByteArray} {inv : Invocation} {xs ys : List Event} {e : Event}
    (pre : DecompilerBase.Structured.Prefix reference (inv.start src) (xs ++ e::ys)) (prior : NoAttempt xs)
    (missingInput : ¬ Explicit e) (d : Document) (i : Input) :
    ¬ Equivalent reference (inv.start src) (language d) (d.start i) := by
  intro same
  exact missingInput (before_attempt prior ((same.prefixes _).mp pre))

theorem inequivalent {src : ByteArray} (blocked : Obstruction src) (inv : Invocation)
    (ordinary : precompileActive (inv.start src) = false) (d : Document) (i : Input) :
    ¬ Equivalent reference (inv.start src) (language d) (d.start i) := by
  intro same
  obtain ⟨e,pre,absent⟩ := reference_prefix blocked inv ordinary
  exact absent (first_explicit ((same.prefixes [e]).mp pre))

/-- This ordinary invocation witnesses the failure of a universal
    equivalence. Entry precompiles can ignore the supplied bytecode. -/
private def witness : Invocation :=
  ⟨{(default : ExecutionEnv) with codeAddr := .ofNat 0},default,default,0⟩

private theorem regular (src : ByteArray) : precompileActive (witness.start src) = false := by
  change Precompile.isPrecompileWithConfig _ .Osaka (.ofNat 0) = false
  unfold Precompile.isPrecompileWithConfig
  rw [show Precompile.isPrecompile .Osaka (.ofNat 0) = false from rfl, Bool.and_false]

theorem no_certificate {src : ByteArray} (blocked : Obstruction src) (d : Document) :
    ¬ Nonempty (Certificate src d) :=
  fun ⟨c⟩ => inequivalent blocked witness (regular src) d (input witness) (c.correct witness)

theorem no_text {src : ByteArray} (blocked : Obstruction src) (text : String) :
    ¬ FinalTextCorrect src text := by
  rintro ⟨d,_,_,_,eq⟩
  exact inequivalent blocked witness (regular src) d (input witness) (eq witness)

theorem no_output {src : ByteArray} (blocked : Obstruction src) (out : Output) :
    ¬ Correct src out :=
  fun correct => no_text blocked out.text correct.1

theorem producer_refuses {src : ByteArray} (blocked : Obstruction src) (generate : Producer) :
    ∃ reason, decompile generate src = .error reason := by
  cases result : decompile generate src with
  | error e => exact ⟨e,rfl⟩
  | ok out => exact (no_text blocked out.text (decompile_sound generate result).1).elim

theorem destroy_no_text {src : ByteArray} (head : src[0]? = some 0xff) (text : String) :
    ¬ FinalTextCorrect src text :=
  no_text ⟨_,_,head,.destroy⟩ text

theorem call_no_text {src : ByteArray} (head : src[0]? = some 0xf1) (text : String) :
    ¬ FinalTextCorrect src text :=
  no_text ⟨_,_,head,.call⟩ text

end Decompiler.High.ObservationLimits
