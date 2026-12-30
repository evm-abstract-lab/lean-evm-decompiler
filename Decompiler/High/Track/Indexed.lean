import Decompiler.High.Track.Independent

/-!
Indexed ABI reads keep their original native call. The reduction to
CALLDATALOAD is shared by the forward and backward memory proofs.
-/
namespace Decompiler.High.Track
open EvmLang EvmLang.High EvmSemantics EVM

def indexed (name : String) : Bool :=
  name == "abi.element" || name == "abi.field"

private theorem indexed_name {name} (ok : indexed name = true) :
    name = "abi.element" ∨ name = "abi.field" := by
  simpa [indexed] using ok

theorem indexed_enters {name} (h : indexed name = true) : Flow.EntersPrimitive name := by
  rcases indexed_name h with rfl | rfl <;> intro _ _ _ _ _ <;> rfl

/-- Both numeric views supply the same bits. A successful call determines
    a modular byte offset independently of the state or its memory. -/
private theorem indexed_load {name args s out} (ok : indexed name = true)
    (hit : native name args s = some out) :
    ∃ pos : UInt256, ∀ st, native name args st = native "evm.calldataload" [.uint pos] st := by
  rcases indexed_name ok with rfl | rfl <;>
    rcases args with _ | ⟨base,_ | ⟨index,_ | ⟨_,_⟩⟩⟩ <;> try contradiction
  all_goals
    simp only [native,bind,Option.bind_eq_some_iff] at hit
    obtain ⟨start,hs,word,hw,_⟩ := hit
    exact ⟨32 * word + start,fun st => by simp [native,hs,hw]⟩

theorem indexed_step {src s name args t vals es} (allowed : indexed name = true)
    (ready : Flow.Ready src s) (hit : native name args s = some (t,vals,es)) (m : ByteArray) :
    native name args {s with memory := m} = some ({t with memory := m},vals,es) ∧
      t.callStack = [] ∧ (t.isDone = false → Flow.Ready src t ∧ t.memory = s.memory) := by
  obtain ⟨pos,eq⟩ := indexed_load allowed hit
  rw [eq] at hit ⊢
  exact independent_step (name := "evm.calldataload") rfl ready hit m

open private Decompiler.High.Track.enter Decompiler.High.Track.calldataWord
  from Decompiler.High.Track.Native

theorem indexed_prefix {P : Pre} {limit name base offset} (ok : indexed name = true)
    (args : Simplify.admissibleList true limit [base,offset] = true) :
    Prefix P (.apply name [] [base,offset]) (.apply name [] [base,offset]) (oneWord P) := by
  apply Decompiler.High.Track.enter .word args (indexed_enters ok)
  intro src s x vs ready _ _ t vals es hit
  obtain ⟨pos,eq⟩ := indexed_load ok hit
  rw [eq] at hit
  exact Decompiler.High.Track.calldataWord pos ready hit

end Decompiler.High.Track
