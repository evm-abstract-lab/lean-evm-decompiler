import Decompiler.Reading.ByteCanonicalScalars
import Decompiler.Memory.ByteScalarNames

namespace Decompiler.Reading.ByteCanonical.Names

open EvmSemantics MemoryBytes

/-- Preserve existing name priority. Only an authoritative original lookup
    licenses a new normalized spelling: a shadowed duplicate `(expression,pc)`
    is not justified merely because it occurs somewhere in the old list. -/
def extend (names : ScalarNames.Names) : ScalarNames.Names :=
  names ++ (names.filter (fun pair => ScalarNames.lookup names pair.1 == some pair.2)).map
    (fun pair => (Scalars.normalize pair.1,pair.2))

private theorem lookup_append (left right : ScalarNames.Names) (expression : Expr) :
    ScalarNames.lookup (left ++ right) expression =
      match ScalarNames.lookup left expression with
      | some pc => some pc
      | none => ScalarNames.lookup right expression := by
  induction left with
  | nil => rfl
  | cons pair rest ih =>
      simp only [List.cons_append,ScalarNames.lookup]
      split <;> simp_all

private theorem lookup_mem (names : ScalarNames.Names) (expression : Expr) (pc : Nat)
    (found : ScalarNames.lookup names expression = some pc) : (expression,pc) ∈ names := by
  induction names with
  | nil => simp [ScalarNames.lookup] at found
  | cons pair rest ih =>
      rcases pair with ⟨key,producer⟩
      simp only [ScalarNames.lookup] at found
      split at found
      · rename_i matched
        have equal : key = expression := by simpa only [beq_iff_eq] using matched
        subst key
        cases found
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih found)

/-- A previously selected identity remains selected after extension. This
    also preserves the source checkpoint chosen for an unnormalized query. -/
theorem lookup_original (names : ScalarNames.Names) (expression : Expr) (pc : Nat)
    (found : ScalarNames.lookup names expression = some pc) :
    ScalarNames.lookup (extend names) expression = some pc := by
  rw [extend,lookup_append,found]

/-- Normalization contributes semantic equalities, not new samples. Every
    selected name in the extended table still evaluates successfully to the
    same captured source word under the original frontend agreement. -/
theorem extend_agrees (env : SSA.Ref → UInt256) (names : ScalarNames.Names)
    (agrees : ScalarNames.Agrees env names) : ScalarNames.Agrees env (extend names) := by
  intro expression pc found
  rw [extend,lookup_append] at found
  cases original : ScalarNames.lookup names expression with
  | some previous =>
      simp only [original] at found
      cases found
      exact agrees expression pc original
  | none =>
      simp only [original] at found
      have member := lookup_mem _ expression pc found
      obtain ⟨pair,present,equal⟩ := List.mem_map.mp member
      have authoritative : ScalarNames.lookup names pair.1 = some pair.2 := by
        simpa only [beq_iff_eq] using (List.mem_filter.mp present).2
      rcases pair with ⟨source,producer⟩
      simp only [Prod.mk.injEq] at equal
      rcases equal with ⟨rfl,rfl⟩
      rw [Scalars.normalize_eval]
      exact agrees source producer authoritative

end Decompiler.Reading.ByteCanonical.Names
