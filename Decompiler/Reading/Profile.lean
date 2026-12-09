import EvmIR.Invocation

namespace Decompiler.Reading

/-- The assumptions under which a reading projection is interpreted.

    This is deliberately independent of `Invocation`: the fixed executable
    semantics still accepts every natural-number gas budget. A reading
    producer must supply a proof connecting a profile to each derived fact;
    selecting `evm64` alone is never evidence that an address does not wrap. -/
inductive Profile where
  | unrestricted
  | evm64
  deriving DecidableEq, BEq, Repr, Inhabited

/-- An exclusive bound on the gas supplied to a fresh invocation. -/
def Profile.gasLimit : Profile → Option Nat
  | .unrestricted => none
  | .evm64 => some (2^64)

/-- This predicate restricts the initial budget, not an arbitrary intermediate
    state's remaining gas. Reachability and paid-memory invariants are separate
    obligations of the resource producer. -/
def Profile.Holds : Profile → Nat → Prop
  | .unrestricted, _ => True
  | .evm64, gas => gas < 2^64

/-- Stable external spelling, also suitable for caches and exported metadata. -/
def Profile.name : Profile → String
  | .unrestricted => "unrestricted"
  | .evm64 => "evm64"

def Profile.parse : String → Option Profile
  | "unrestricted" => some .unrestricted
  | "evm64" => some .evm64
  | _ => none

/-- Display the context once around the reading view, never as an inserted EVM
    `require`. Low-level IR/SSA renderings do not acquire this assumption. -/
def Profile.assumptionsText : Profile → Option String
  | .unrestricted => none
  | .evm64 => some "Reading assumptions: Osaka; fresh invocation; entry.gas < 2^64."

@[simp] theorem Profile.parse_name (profile : Profile) :
    Profile.parse profile.name = some profile := by
  cases profile <;> rfl

@[simp] theorem Profile.unrestricted_holds (gas : Nat) :
    Profile.unrestricted.Holds gas := trivial

theorem Profile.holds_mono (profile : Profile) {smaller larger : Nat}
    (within : smaller ≤ larger) (valid : profile.Holds larger) :
    profile.Holds smaller := by
  cases profile with
  | unrestricted => trivial
  | evm64 => exact Nat.lt_of_le_of_lt within valid

/-- Ordinary Osaka transaction budgets fit the broad reading profile. This
    arithmetic fact is not a substitute for validating an actual transaction. -/
theorem Profile.evm64_of_transaction_bound {gas : Nat}
    (within : gas ≤ 16777216) : Profile.evm64.Holds gas :=
  Nat.lt_of_le_of_lt within (by decide)

end Decompiler.Reading
