import Decompiler.Reading.Resources
import DecompilerBase.Formal.Structured

namespace Decompiler.High.Entry

open DecompilerBase.Structured EvmLang.High EvmSemantics EVM

def policy : Reading.Profile → EntryGas
  | .evm64 => .evm64
  | .unrestricted => .unrestricted

theorem name (p : Reading.Profile) : (policy p).name = p.name := by
  cases p <;> rfl

theorem admits (p : Reading.Profile) (gas : Nat) :
    (policy p).admits gas = true ↔ p.Holds gas := by
  cases p <;> simp [policy, Reading.Profile.Holds]

/-- Admission is checked before starting the message. Changing it preserves
    the execution certificate for *every* invocation, including excluded ones. -/
def attach (p : Reading.Profile) (e : Evidence) : Evidence :=
  ⟨e.source,{e.document with entryGas := policy p},
    ⟨e.proof.rel,e.proof.starts,e.proof.aligned⟩⟩

theorem admitted {src text} (ok : FinalTextCorrect src text) (p : Reading.Profile) :
    Specialized src text (fun i => (policy p).admits i.gas = true) := by
  apply ok.specialize
  refine ⟨⟨default,.empty,.empty,0⟩,?_⟩
  cases p <;> decide

/-- A bound on the natural end of an affordable nonempty access. An empty
    range may start anywhere and has no such bound. -/
def memoryEndLimit : Reading.Profile → Option Nat
  | .evm64 => some Reading.Resources.memoryLimit
  | .unrestricted => none

def excluded (p : Reading.Profile) (off len : Nat) : Bool :=
  len != 0 && (memoryEndLimit p).any (fun limit => off + len ≥ limit)

theorem excluded_unaffordable (p : Reading.Profile) (i : Invocation) (src : ByteArray)
    (s : State) (off len : Nat) (reach : Steps (i.start src) s)
    (entry : (policy p).admits i.gas = true) (tooFar : excluded p off len = true) :
    ¬s.canExpandMemory off len := by
  cases p with
  | unrestricted => simp [excluded,memoryEndLimit] at tooFar
  | evm64 =>
    simp [excluded,memoryEndLimit] at tooFar
    intro paid
    exact (Nat.not_lt_of_ge tooFar.2)
      (Reading.Resources.affordableAccess_extent i src s off len reach
        ((admits .evm64 _).mp entry) (Nat.pos_of_ne_zero tooFar.1) paid)

end Decompiler.High.Entry
