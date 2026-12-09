import Std.Data.HashMap
import Std.Data.HashMap.Lemmas

namespace Decompiler.Reading.NameAliases

abbrev Entry := Nat × Nat
abbrev Table := Std.HashMap Entry Entry

/-- A displayed binding alias has an explicit identity. Its name is only
    presentation; consumers and assignment targets resolve this same table. -/
def resolve (table : Table) (key : Entry) : Entry :=
  (table[key]?).getD key

/-- Every stored target is a terminal representative. A single lookup is
    therefore sufficient, and an alias cannot become a hidden name cycle. -/
def Flat (table : Table) : Prop :=
  ∀ key target : Entry, table[key]? = some target → table[target]? = none

theorem flat_empty : Flat ({} : Table) := by
  intro key target present
  simp at present

theorem Flat.resolve_none {table : Table} (flat : Flat table) (key : Entry) :
    table[resolve table key]? = none := by
  cases found : table[key]? with
  | none => simp only [resolve,found,Option.getD_none]
  | some target =>
    simpa only [resolve,found,Option.getD_some] using flat key target found

theorem resolve_idempotent {table : Table} (flat : Flat table) (key : Entry) :
    resolve table (resolve table key) = resolve table key := by
  change (table[resolve table key]?).getD (resolve table key) = resolve table key
  rw [flat.resolve_none]
  rfl

private def redirect (table : Table) (source target : Entry) : Table :=
  (table.map fun _ value => if value = source then target else value).insert source target

/-- Merging two representatives redirects every existing member of the old
    class as well as its representative. Existing consumers never need to
    follow an unbounded chain after another alias is discovered. -/
def bind (table : Table) (source target : Entry) : Table :=
  let first := resolve table source
  let last := resolve table target
  if first = last then table else redirect table first last

private theorem redirect_get (table : Table) (source target key : Entry) :
    (redirect table source target)[key]? =
      if source = key then some target
      else (table[key]?).map (fun value => if value = source then target else value) := by
  simp only [redirect,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_map,beq_iff_eq]

private theorem redirect_none (table : Table) (source target key : Entry)
    (different : source ≠ key) (missing : table[key]? = none) :
    (redirect table source target)[key]? = none := by
  simp only [redirect_get,different,↓reduceIte,missing,Option.map_none]

private theorem redirect_flat {table : Table} (flat : Flat table) (source target : Entry)
    (targetMissing : table[target]? = none) (different : source ≠ target) :
    Flat (redirect table source target) := by
  intro key value present
  rw [redirect_get] at present
  by_cases atSource : source = key
  · simp only [atSource,↓reduceIte,Option.some.injEq] at present
    subst value
    exact redirect_none table source target target different targetMissing
  · simp only [atSource,↓reduceIte] at present
    obtain ⟨old,found,equal⟩ := Option.map_eq_some_iff.mp present
    by_cases changed : old = source
    · simp only [changed,↓reduceIte] at equal
      subst value
      exact redirect_none table source target target different targetMissing
    · simp only [changed,↓reduceIte] at equal
      subst value
      exact redirect_none table source target old (Ne.symm changed) (flat key old found)

theorem bind_flat {table : Table} (flat : Flat table) (source target : Entry) :
    Flat (bind table source target) := by
  dsimp only [bind]
  split
  · exact flat
  · rename_i different
    exact redirect_flat flat _ _ (flat.resolve_none target) different

theorem bind_resolve_idempotent {table : Table} (flat : Flat table)
    (source target key : Entry) :
    resolve (bind table source target) (resolve (bind table source target) key) =
      resolve (bind table source target) key :=
  resolve_idempotent (bind_flat flat source target) key

/-- Rebuild after another identity normalization. In particular, newly merged
    collapsed-loop exits can identify either side of an existing alias. Every
    merge uses `bind`, so the new table remains flat even after collisions. -/
def rebase (table : Table) (normalize : Entry → Entry) : Table :=
  table.toList.foldl (fun current pair => bind current (normalize pair.1) (normalize pair.2)) {}

private theorem fold_bind_flat (pairs : List (Entry × Entry)) (normalize : Entry → Entry)
    (table : Table) (flat : Flat table) :
    Flat (pairs.foldl (fun current pair => bind current (normalize pair.1) (normalize pair.2)) table) := by
  induction pairs generalizing table with
  | nil => exact flat
  | cons pair rest ih =>
    exact ih _ (bind_flat flat (normalize pair.1) (normalize pair.2))

theorem rebase_flat (table : Table) (normalize : Entry → Entry) :
    Flat (rebase table normalize) :=
  fold_bind_flat table.toList normalize {} flat_empty

theorem rebase_resolve_idempotent (table : Table) (normalize : Entry → Entry) (key : Entry) :
    resolve (rebase table normalize) (resolve (rebase table normalize) key) =
      resolve (rebase table normalize) key :=
  resolve_idempotent (rebase_flat table normalize) key

/-- Admission of an alias is a semantic premise about the current reading
    environment. Flattening a table does not establish that premise by itself. -/
def Agreement {Value : Type} (table : Table) (env : Entry → Value) : Prop :=
  ∀ source target, table[source]? = some target → env source = env target

theorem resolve_preserves {Value : Type} (table : Table) (env : Entry → Value)
    (agrees : Agreement table env) (key : Entry) : env (resolve table key) = env key := by
  cases found : table[key]? with
  | none => simp only [resolve,found,Option.getD_none]
  | some target =>
    simpa only [resolve,found,Option.getD_some] using (agrees key target found).symm

theorem agreement_empty {Value : Type} (env : Entry → Value) : Agreement {} env := by
  intro source target present
  simp at present

private theorem redirect_agreement {Value : Type} {table : Table} {env : Entry → Value}
    (agrees : Agreement table env) (source target : Entry) (equal : env source = env target) :
    Agreement (redirect table source target) env := by
  intro key value present
  rw [redirect_get] at present
  by_cases atSource : source = key
  · simp only [atSource,↓reduceIte,Option.some.injEq] at present
    simpa only [← atSource,← present] using equal
  · simp only [atSource,↓reduceIte] at present
    obtain ⟨old,found,result⟩ := Option.map_eq_some_iff.mp present
    have previous := agrees key old found
    by_cases changed : old = source
    · simp only [changed,↓reduceIte] at result
      simpa only [← result] using previous.trans (changed ▸ equal)
    · simp only [changed,↓reduceIte] at result
      simpa only [← result] using previous

theorem bind_agreement {Value : Type} {table : Table} {env : Entry → Value}
    (agrees : Agreement table env) (source target : Entry) (equal : env source = env target) :
    Agreement (bind table source target) env := by
  dsimp only [bind]
  split
  · exact agrees
  · apply redirect_agreement agrees
    rw [resolve_preserves table env agrees source,resolve_preserves table env agrees target]
    exact equal

end Decompiler.Reading.NameAliases
