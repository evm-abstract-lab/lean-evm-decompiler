import Decompiler.Memory.ByteCoordinates
import Decompiler.Memory.ByteNormalizeFacts
import Decompiler.Memory.ByteQueryFacts
import Decompiler.Memory.ByteFrameFacts

namespace Decompiler.MemoryBytes.ByteCoordinates

open EvmSemantics

theorem Holds.agrees {env : SSA.Ref → UInt256} {names : Names} (known : Holds env names) :
    ScalarNames.Agrees env names := by
  intro expression site found
  induction names with
  | nil => simp [ScalarNames.lookup] at found
  | cons item rest ih =>
      simp only [ScalarNames.lookup] at found
      split at found
      · rename_i same
        have same : item.1 = expression := by simpa using same
        have named : item.2 = site := Option.some.inj found
        exact known expression site (by simp [← same,← named])
      · exact ih (fun e pc member => known e pc (List.mem_cons_of_mem _ member)) found

theorem remember_sound {env : SSA.Ref → UInt256} {names : Names}
    (known : Holds env names) {site : Nat} {expression : Expr}
    (sampled : expression.eval env = some (env (.word site))) :
    Holds env (remember names site expression) := by
  intro e pc member
  have member := List.mem_of_mem_take member
  rcases List.mem_cons.mp member with same | old
  · rcases Prod.mk.inj same with ⟨rfl,rfl⟩
    exact sampled
  · exact known _ _ (List.mem_filter.mp old).1

/-- A recovered complete word and the real MLOAD output establish an actual
    source equation. This uses the reference memory decoder, including its
    zero padding, rather than equating two scalar intervals or source PCs. -/
theorem remember_mload_sound {env : Environment} {machine : MachineState}
    {names : Names} (known : Holds env.words names) {site : Nat} {expression : Expr}
    {address : UInt256}
    (resolved : (Value.word expression).Resolves env machine.memory address.toNat 32)
    (sampled : env.words (.word site) = (machine.mload address).1) :
    Holds env.words (remember names site expression) := by
  obtain ⟨sequence,computed,_,contents⟩ := resolved
  cases evaluated : expression.eval env.words with
  | none => simp [Value.eval,evaluated] at computed
  | some word =>
      have same : sequence = Sequence.ofBytes (IR.be32 word) := by
        simpa [Value.eval,evaluated] using computed.symm
      subst sequence
      have bytes : MachineState.readPadded machine.memory address.toNat 32 = IR.be32 word := by
        simpa only [Proof.Memory.be32_size] using Sequence.consumer_exact contents
      have decoded : MachineState.readWord machine.memory address.toNat = word := by
        rw [MachineState.readWord,bytes]
        exact Proof.Memory.decode_be32 word
      apply remember_sound known
      rw [evaluated,sampled]
      exact congrArg some decoded.symm

theorem stable_sound {before after : Environment} {frame : ByteFrame.Frame} {names : Names}
    (known : Holds before.words names)
    (agreement : ByteFrame.AgreesOutsideWith frame.rebinds frame.rebindsRegion before after) :
    Holds after.words (stable frame names) := by
  intro expression site member
  have member := List.mem_filter.mp member
  have checked := Bool.and_eq_true_iff.mp member.2
  rw [← ByteFrame.stableExpr_eval agreement expression checked.2,
    known expression site member.1]
  exact congrArg some (agreement.words (.word site) checked.1)

theorem offset_sound {env : SSA.Ref → UInt256} {facts : List Fact} {names : Names}
    (valid : FactsHold env facts) (known : Holds env names) {expression result : Expr}
    {word : UInt256} (evaluated : expression.eval env = some word)
    (accepted : offset facts names expression = some result) : result.eval env = some word := by
  induction names with
  | nil => simp [offset] at accepted
  | cons item rest ih =>
      cases gap : ByteNormalize.distanceUnder facts item.1 expression with
      | none =>
          exact ih (fun e pc member => known e pc (List.mem_cons_of_mem _ member))
            (by simpa [offset,gap] using accepted)
      | some amount =>
          have resultEq : result = .binary 1 (.ref (.word item.2)) (numeral amount) := by
            simpa [offset,gap] using accepted.symm
          subst result
          have same := ByteNormalize.distanceUnder_sound valid gap
            (known item.1 item.2 (by simp)) evaluated
          have limit : word.toNat < UInt256.size := word.val.isLt
          have small : amount < UInt256.size := by omega
          have equal : UInt256.add (env (.word item.2)) (UInt256.ofNat amount) = word := by
            apply congrArg UInt256.mk
            apply Fin.ext
            change ((env (.word item.2)).toNat + amount % UInt256.size) % UInt256.size = word.toNat
            rw [Nat.mod_eq_of_lt small,← same,Nat.mod_eq_of_lt limit]
          simpa [Expr.eval,numeral,Word.binary] using congrArg some equal

theorem proposal_sound {env : SSA.Ref → UInt256} {facts : List Fact} {names : Names}
    (valid : FactsHold env facts) (known : Holds env names) {expression result : Expr}
    (accepted : proposal facts names expression = some result) :
    result.eval env = expression.eval env := by
  cases found : ScalarNames.lookup names expression with
  | some site =>
      have resultEq : result = .ref (.word site) := by
        simpa [proposal,found] using accepted.symm
      subst result
      exact (known.agrees expression site found).symm
  | none =>
      cases total : ByteQuery.scalarTotal expression with
      | false => simp [proposal,found,total] at accepted
      | true =>
          obtain ⟨word,evaluated⟩ := ByteQuery.scalarTotal_sound env expression total
          have checked : offset facts names expression = some result := by
            simpa [proposal,found,total] using accepted
          rw [evaluated]
          exact offset_sound valid known evaluated checked

theorem name_sound {env : SSA.Ref → UInt256} {facts : List Fact} {names : Names}
    (valid : FactsHold env facts) (known : Holds env names) {expression result : Expr}
    (accepted : name facts names expression = some result) :
    result.eval env = expression.eval env := by
  cases expression <;> first
    | exact proposal_sound valid known accepted
    | simp [name] at accepted

/-- Coordinate names preserve strict word evaluation, not just a displayed
    resemblance or overlapping interval bounds. The source sample agreement
    and the current path facts are independent explicit premises. -/
theorem scalar_eval {env : SSA.Ref → UInt256} {facts : List Fact} {names : Names}
    (valid : FactsHold env facts) (known : Holds env names) (expression : Expr) :
    (scalar facts names expression).eval env = expression.eval env := by
  induction expression
  all_goals
    rw [scalar]
    split
    · rename_i accepted
      exact name_sound valid known accepted
    · simp_all only [Expr.eval]

theorem value_eval {env : Environment} {facts : List Fact} {names : Names}
    (valid : FactsHold env.words facts) (known : Holds env.words names) (input : Value) :
    (value facts names input).eval env = input.eval env := by
  induction input <;> simp_all only [value,Value.eval,scalar_eval valid known]

theorem segment_sound {env : Environment} {memory : ByteArray} {facts : List Fact} {names : Names}
    (valid : FactsHold env.words facts) (named : Holds env.words names) {input : Segment}
    (known : input.Holds env memory) : (segment facts names input).Holds env memory := by
  simpa only [segment,Segment.Holds,Value.Resolves,scalar_eval valid named,value_eval valid named]
    using known

theorem heap_sound {env : Environment} {memory : ByteArray} {facts : List Fact} {names : Names}
    (valid : FactsHold env.words facts) (named : Holds env.words names) {input : Heap}
    (known : input.Holds env memory) : (heap facts names input).Holds env memory := by
  intro result member
  change result ∈ input.segments.map (segment facts names) at member
  obtain ⟨original,sourceMember,shapeEq⟩ := List.mem_map.mp member
  rw [← shapeEq]
  exact segment_sound valid named (known original sourceMember)

theorem facts_sound {env : SSA.Ref → UInt256} {input : List Fact} {names : Names}
    (valid : FactsHold env input) (named : Holds env names) : FactsHold env (facts input names) := by
  intro expression range member word evaluated
  obtain ⟨⟨original,bound⟩,sourceMember,shapeEq⟩ := List.mem_map.mp member
  rcases Prod.mk.inj shapeEq with ⟨expressionEq,boundEq⟩
  have originalEval : original.eval env = some word := by
    rw [← scalar_eval valid named original,expressionEq]
    exact evaluated
  rw [← boundEq]
  exact valid original bound sourceMember word originalEval

/-- Existing equations also retain their truth when all current coordinates
    are rewritten together. No scalar binding is executed or overwritten. -/
theorem equations_sound {env : SSA.Ref → UInt256} {input names : Names} {facts : List Fact}
    (valid : FactsHold env facts) (named : Holds env names) (known : Holds env input) :
    Holds env (input.map fun (expression,site) => (scalar facts names expression,site)) := by
  intro expression site member
  obtain ⟨⟨original,producer⟩,sourceMember,shapeEq⟩ := List.mem_map.mp member
  rcases Prod.mk.inj shapeEq with ⟨expressionEq,producerEq⟩
  rw [← expressionEq,scalar_eval valid named,← producerEq]
  exact known original producer sourceMember

end Decompiler.MemoryBytes.ByteCoordinates
