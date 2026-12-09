import Decompiler.Reading.Resources
import Decompiler.Memory.ByteContext

namespace Decompiler.Reading.Resources

open EvmSemantics EVM MemoryBytes MemoryRange

/-- This range bounds an already evaluated memory address. It never changes
    the word arithmetic that produced the address. -/
def boundedAddressFact (expression : Expr) : Fact :=
  (expression, ⟨0, memoryLimit - 1⟩)

theorem boundedAddressFact_sound (env : SSA.Ref → UInt256) (expression : Expr)
    {offset : UInt256} (actual : expression.eval env = some offset)
    (bounded : offset.toNat < memoryLimit) :
    FactsHold env [boundedAddressFact expression] := by
  intro e range member value evaluated
  simp only [boundedAddressFact, List.mem_singleton, Prod.mk.injEq] at member
  rcases member with ⟨rfl,rfl⟩
  have same : value = offset := Option.some.inj (evaluated.symm.trans actual)
  subst value
  change 0 ≤ offset.toNat ∧ offset.toNat ≤ memoryLimit - 1
  exact ⟨Nat.zero_le _,by omega⟩

/-- Recover bounds for the addends of an address only when the existing
    interval analysis proves that their ADD did not wrap. A cheap low-address
    access after modular wrap therefore does not bound its large input.

    The recursion follows expression syntax, not a fuel allowance. Every
    returned child fact has its own no-wrap evidence from the incoming facts;
    no output is used circularly to justify its own extraction. -/
def boundedAddressFacts (facts : List Fact) : Expr → List Fact
  | expression@(.binary 1 left right) =>
      boundedAddressFact expression ::
        if (boundsWith facts left).hi + (boundsWith facts right).hi < UInt256.size then
          boundedAddressFacts facts left ++ boundedAddressFacts facts right
        else []
  | expression => [boundedAddressFact expression]

private theorem factsHold_append {env : SSA.Ref → UInt256} {left right : List Fact}
    (a : FactsHold env left) (b : FactsHold env right) :
    FactsHold env (left ++ right) := by
  intro e range member value actual
  rcases List.mem_append.mp member with l | r
  · exact a e range l value actual
  · exact b e range r value actual

private theorem factsHold_cons {env : SSA.Ref → UInt256} {fact : Fact} {rest : List Fact}
    (head : FactsHold env [fact]) (tail : FactsHold env rest) :
    FactsHold env (fact :: rest) := by
  intro e range member value actual
  rcases List.mem_cons.mp member with same | other
  · exact head e range (List.mem_singleton.mpr same) value actual
  · exact tail e range other value actual

/-- Soundness of the exact extraction used by the reading pipeline. Its
    address premise must come from a successful-access certificate, and its
    expression premise must identify that same captured dynamic address. -/
theorem boundedAddressFacts_sound (env : SSA.Ref → UInt256) (facts : List Fact)
    (expression : Expr) (valid : FactsHold env facts) {offset : UInt256}
    (actual : expression.eval env = some offset) (bounded : offset.toNat < memoryLimit) :
    FactsHold env (boundedAddressFacts facts expression) := by
  induction expression generalizing offset with
  | binary op left right ih jh =>
    by_cases add : op = 1
    · subst op
      simp only [boundedAddressFacts]
      split
      · rename_i fits
        apply factsHold_cons (boundedAddressFact_sound env _ actual bounded)
        obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.add) rfl actual
        have leftRange := boundsWith_sound env facts left valid hx
        have rightRange := boundsWith_sound env facts right valid hy
        simp only [Range.holds,Range.contains] at leftRange rightRange
        have noWrap : x.toNat + y.toNat < UInt256.size := by omega
        change (x.toNat + y.toNat) % UInt256.size < memoryLimit at bounded
        rw [Nat.mod_eq_of_lt noWrap] at bounded
        exact factsHold_append (ih hx (by omega)) (jh hy (by omega))
      · exact boundedAddressFact_sound env _ actual bounded
    · simpa [boundedAddressFacts,add] using boundedAddressFact_sound env _ actual bounded
  | _ => simpa only [boundedAddressFacts] using boundedAddressFact_sound env _ actual bounded

/-- End-to-end bridge from a reached MSTORE in the actual reference machine
    to the analysis facts. The equality is explicitly in the consumer's
    frozen SSA environment, so a producer PC alone cannot justify reuse. -/
theorem successfulMstore_facts (entry : Invocation) (source : ByteArray)
    (env : SSA.Ref → UInt256) (facts : List Fact) (expression : Expr)
    (valid : FactsHold env facts)
    {before after : State} {offset value : UInt256} {rest : List UInt256}
    (reachable : Steps (entry.start source) before)
    (bounded : Profile.evm64.Holds entry.gas)
    (running : before.halt = .Running)
    (operation : before.decodedOp = some .MSTORE)
    (stack : before.stack = offset :: value :: rest)
    (step : Step before after) (success : after.halt = .Running)
    (actual : expression.eval env = some offset) :
    FactsHold env (boundedAddressFacts facts expression) := by
  have extent := successfulMstore entry source reachable bounded running operation stack step success
  exact boundedAddressFacts_sound env facts expression valid actual (by omega)

end Decompiler.Reading.Resources
