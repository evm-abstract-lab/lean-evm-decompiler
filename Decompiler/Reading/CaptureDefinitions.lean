import Decompiler.Memory.ByteValue
import Std.Data.HashMap.Lemmas

namespace Decompiler.Reading.CaptureDefinitions

open MemoryBytes

abbrev Table := Std.HashMap Nat Value

private def restoreOne (original : Table) (allowed : Nat → Value → Bool)
    (current : Table) (site : Nat) : Table :=
  match current[site]? with
  | some _ => current
  | none => match original[site]? with
    | none => current
    | some value => if allowed site value then current.insert site value else current

/-- Make selected original equations available at their own source sites.
    This does not forward their RHS to a consumer. Existing definitions win;
    an absent original equation or a refused definition kind stays absent. -/
def restore (original : Table) (allowed : Nat → Value → Bool) : Table → List Nat → Table
  | current,[] => current
  | current,site :: sites => restore original allowed (restoreOne original allowed current site) sites

private theorem restoreOne_existing (original : Table) (allowed : Nat → Value → Bool)
    (current : Table) (site key : Nat) (value : Value)
    (existing : current[key]? = some value) :
    (restoreOne original allowed current site)[key]? = some value := by
  by_cases same : site = key
  · subst site
    simp [restoreOne,existing]
  · cases present : current[site]? with
    | some old => simp [restoreOne,present,existing]
    | none =>
      cases archived : original[site]? with
      | none => simp [restoreOne,present,archived,existing]
      | some saved =>
        simp only [restoreOne,present,archived]
        split
        · simp [Std.HashMap.getElem?_insert,same,existing]
        · exact existing

/-- Reinstating an archived source binding never changes a definition which
    the current reading plan already publishes at that checkpoint. -/
theorem restore_existing (original : Table) (allowed : Nat → Value → Bool)
    (current : Table) (sites : List Nat) (key : Nat) (value : Value)
    (existing : current[key]? = some value) :
    (restore original allowed current sites)[key]? = some value := by
  induction sites generalizing current with
  | nil => exact existing
  | cons site sites ih =>
    exact ih _ (restoreOne_existing original allowed current site key value existing)

private theorem restoreOne_original (original : Table) (allowed : Nat → Value → Bool)
    (current : Table) (site key : Nat) (value : Value)
    (found : (restoreOne original allowed current site)[key]? = some value) :
    current[key]? = some value ∨ original[key]? = some value ∧ allowed key value = true := by
  cases present : current[site]? with
  | some old => exact Or.inl (by simpa [restoreOne,present] using found)
  | none =>
    cases archived : original[site]? with
    | none => exact Or.inl (by simpa [restoreOne,present,archived] using found)
    | some saved =>
      simp only [restoreOne,present,archived] at found
      split at found
      · rename_i accepted
        by_cases same : site = key
        · subst site
          have equal : saved = value := by simpa using found
          subst value
          exact Or.inr ⟨archived,accepted⟩
        · exact Or.inl (by simpa [Std.HashMap.getElem?_insert,same] using found)
      · exact Or.inl found

/-- Every new binding is exactly an allowed equation from the original
    registry. Missing names cannot become fabricated empty bytes, and the
    source PC is not used to substitute an unrelated layout expression. -/
theorem restore_original (original : Table) (allowed : Nat → Value → Bool)
    (current : Table) (sites : List Nat) (key : Nat) (value : Value)
    (found : (restore original allowed current sites)[key]? = some value) :
    current[key]? = some value ∨ original[key]? = some value ∧ allowed key value = true := by
  induction sites generalizing current with
  | nil => exact Or.inl found
  | cons site sites ih =>
    rcases ih _ found with first | archived
    · exact restoreOne_original original allowed current site key value first
    · exact Or.inr archived

end Decompiler.Reading.CaptureDefinitions
