import Decompiler.Bytecode
import Decompiler.Word

namespace Decompiler.Target

open EvmSemantics

/-- Independent stack quotation for a closed pure producer of a jump word.
    It retains original instructions for gas, stack overflow and source PC. -/
private def arity (opc : UInt8) : Option Nat :=
  if (Word.unary opc).isSome then some 1 else if (Word.binary opc).isSome then some 2
  else if opc == 8 || opc == 9 then some 3 else none

private def step (i : Instr) (s : List UInt256) : Option (List UInt256) :=
  if i == op 0x5f || i.pushSize?.isSome then some (UInt256.ofNat i.pushedValue :: s)
  else (arity i.opcode).bind fun k =>
    if k ≤ s.length then (Word.eval i.opcode (s.take k)).map (· :: s.drop k) else none

def run : List Instr → List UInt256 → Option (List UInt256)
  | [],s => some s
  | i::is,s => (step i s).bind (run is)

private theorem step_append {i : Instr} {s out : List UInt256} (tail : List UInt256)
    (ok : step i s = some out) : step i (s++tail) = some (out++tail) := by
  by_cases push : (i == op 0x5f || i.pushSize?.isSome) = true
  · simp only [step, push, if_true, Option.some.injEq] at ok ⊢
    subst out
    rfl
  · cases ha : arity i.opcode with
    | none => simp [step,push,ha] at ok
    | some k =>
      by_cases enough : k ≤ s.length
      · have ext : k ≤ (s++tail).length := by simp; omega
        cases h : Word.eval i.opcode (s.take k) with
        | none => simp [step,push,ha,enough,h] at ok
        | some v =>
          simp [step,push,ha,enough,h] at ok
          subst out
          simp only [step,if_neg push,ha,Option.bind_some,if_pos ext,
            List.take_append_of_le_length enough,List.drop_append_of_le_length enough,h]
          rfl
      · simp [step,push,ha,enough] at ok

theorem run_append {code : List Instr} {s out : List UInt256} (tail : List UInt256)
    (ok : run code s = some out) : run code (s++tail) = some (out++tail) := by
  induction code generalizing s with
  | nil => simp [run] at ok; simp [run,ok]
  | cons i is ih =>
    cases h : step i s with
    | none => simp [run,h] at ok
    | some t =>
      simp [run,h] at ok
      simpa [run,step_append tail h] using ih ok

def result (code : Array Instr) : Option UInt256 := do
  let [v] ← run code.toList [] | none
  return v

/-- On normal stack completion, this producer leaves precisely its certified
    operand above *any* incoming stack. Slot assumptions and graph hints are
    absent from the statement. Faults still execute in the source machine. -/
theorem result_sound {code : Array Instr} {v : UInt256} (cert : result code = some v)
    (stack : List UInt256) : run code.toList stack = some (v::stack) := by
  cases h : run code.toList [] with
  | none => simp [result,h] at cert
  | some xs =>
    cases xs with
    | nil => simp [result,h] at cert
    | cons a rest =>
      cases rest with
      | cons => simp [result,h] at cert
      | nil =>
        simp [result,h] at cert
        subst a
        simpa using run_append stack h

end Decompiler.Target
