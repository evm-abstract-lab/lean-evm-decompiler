import Std.Data.HashMap.Lemmas

/-!
Persistent lexical scopes. The kernel can reduce an association list on
literal local IDs without evaluating a platform-dependent hash. Compiled
scopes start with a sparse hash map. Updates preserve the representation
and all observations respect pointwise equality of lookups.
-/
namespace Decompiler.High

private inductive LocalTable.Raw (α : Type) where
  | entries (xs : List (Nat × α))
  | hashed (m : Std.HashMap Nat α)

namespace LocalTable.Raw
variable {α : Type} (s : Raw α) (n k : Nat) (v : α)

@[inline] private def get? : Option α :=
  match s with
  | .entries xs => xs.lookup n
  | .hashed m => m[n]?

@[inline] private def insert : Raw α :=
  match s with
  | .entries xs => .entries ((n,v)::xs)
  | .hashed m => .hashed (m.insert n v)

@[inline] private def erase : Raw α :=
  match s with
  -- A shadowed binding must not reappear when the newest one is erased.
  | .entries xs => .entries (xs.filter fun p => n != p.1)
  | .hashed m => .hashed (m.erase n)

@[inline] private def isEmpty : Bool :=
  match s with
  | .entries xs => xs.isEmpty
  | .hashed m => m.isEmpty

private theorem get?_insert :
    (s.insert n v).get? k = if n = k then some v else s.get? k := by
  cases s with
  | hashed => simp [insert,get?,Std.HashMap.getElem?_insert]
  | entries =>
    simp only [insert,get?,List.lookup_cons]
    split <;> simp_all [@eq_comm Nat]

private theorem get?_erase :
    (s.erase n).get? k = if n = k then none else s.get? k := by
  cases s with
  | hashed => simp [erase,get?,Std.HashMap.getElem?_erase]
  | entries xs =>
    simp only [erase,get?]
    by_cases eq : n = k
    · subst k; simp [List.lookup_eq_none_iff]
    rw [ite_eq_right eq]
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      by_cases h : n = p.1
      · simp [List.lookup,← h,beq_eq_false_iff_ne.mpr (Ne.symm eq),ih]
      · simp [List.lookup,h,ih]

private theorem isEmpty_iff : s.isEmpty = true ↔ ∀ k, s.get? k = none := by
  cases s with
  | hashed m => simp [isEmpty,get?,Std.HashMap.isEmpty_iff_forall_not_mem]
  | entries xs =>
    cases xs with
    | nil => simp [isEmpty,get?]
    | cons p xs =>
      refine ⟨by simp [isEmpty], fun absent => ?_⟩
      have := absent p.1
      simp [get?,List.lookup] at this

end LocalTable.Raw

/-- A persistent table of local bindings, identified by lookup at every ID. -/
def LocalTable (α : Type) :=
  Quot (fun a b : LocalTable.Raw α => ∀ k, a.get? k = b.get? k)

namespace LocalTable
variable {α : Type} (t : LocalTable α) (n k : Nat) (v : α)

private def empty : LocalTable α := Quot.mk _ (.entries [])
private def hashEmpty : LocalTable α := Quot.mk _ (.hashed {})

/-- Only the initial representative changes. Every update keeps its input's
    representation, including erasures of absent keys. -/
@[csimp] private theorem empty_eq : @empty = @hashEmpty := by
  funext α
  apply Quot.sound
  intro k
  simp [Raw.get?]

instance : EmptyCollection (LocalTable α) := ⟨empty⟩

@[inline] def get? : Option α :=
  Quot.lift (fun s : Raw α => s.get? n) (fun _ _ h => h n) t

@[inline] def insert : LocalTable α :=
  Quot.lift (fun s : Raw α => Quot.mk _ (s.insert n v))
    (fun _ _ h => Quot.sound fun k => by rw [Raw.get?_insert,Raw.get?_insert,h k]) t

@[inline] def erase : LocalTable α :=
  Quot.lift (fun s : Raw α => Quot.mk _ (s.erase n))
    (fun _ _ h => Quot.sound fun k => by rw [Raw.get?_erase,Raw.get?_erase,h k]) t

@[inline] def contains : Bool := (t.get? n).isSome

@[inline] def isEmpty : Bool :=
  Quot.lift Raw.isEmpty
    (fun _ _ h => Bool.eq_iff_iff.mpr (by simp only [Raw.isEmpty_iff,h])) t

/-- Kernel reduction needs these equations to hold by definition, even
    when a list contains shadowed bindings. -/
private theorem entries_reduce (xs : List (Nat × α)) :
    let table : List (Nat × α) → LocalTable α := fun ys => Quot.mk _ (.entries ys)
    ({} : LocalTable α) = table [] ∧
    (table xs).get? n = xs.lookup n ∧
    (table xs).contains n = (xs.lookup n).isSome ∧
    (table xs).insert n v = table ((n,v)::xs) ∧
    (table xs).erase n = table (xs.filter fun p => n != p.1) ∧
    (table xs).isEmpty = xs.isEmpty :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem get?_empty : ({} : LocalTable α).get? k = none := rfl

theorem get?_insert :
    (t.insert n v).get? k = if n = k then some v else t.get? k :=
  Quot.inductionOn t fun s => s.get?_insert n k v

theorem get?_erase :
    (t.erase n).get? k = if n = k then none else t.get? k :=
  Quot.inductionOn t fun s => s.get?_erase n k

theorem isEmpty_iff : t.isEmpty = true ↔ ∀ n, t.get? n = none :=
  Quot.inductionOn t fun s => s.isEmpty_iff

theorem get?_of_isEmpty (ok : t.isEmpty = true) : t.get? n = none :=
  t.isEmpty_iff.mp ok n

theorem get?_of_missing (ok : t.contains n = false) : t.get? n = none := by
  cases h : t.get? n <;> simp_all [contains]

instance : Membership Nat (LocalTable α) := ⟨fun m i => m.contains i = true⟩

theorem mem_iff_contains {t : LocalTable α} {n : Nat} : n ∈ t ↔ t.contains n = true := Iff.rfl

@[simp] theorem not_mem_empty : k ∉ ({} : LocalTable α) := by
  simp [mem_iff_contains,contains]

@[simp] theorem missing : t.contains n = false ↔ n ∉ t := by simp only [mem_iff_contains,Bool.not_eq_true]

theorem get?_eq_none {t : LocalTable α} {i : Nat} (absent : i ∉ t) : t.get? i = none :=
  t.get?_of_missing i ((missing t i).mpr absent)

@[simp] theorem get?_insert_self : (t.insert n v).get? n = some v := by simp [get?_insert]
@[simp] theorem get?_erase_self : (t.erase n).get? n = none := by simp [get?_erase]

@[simp] theorem contains_empty : ({} : LocalTable α).contains k = false := by
  simp [contains]

@[simp] theorem contains_insert :
    (t.insert n v).contains k = (n == k || t.contains k) := by
  by_cases h : n = k
  · subst k; simp [contains]
  · simp [contains,get?_insert,h,beq_eq_false_iff_ne.mpr h]

@[simp] theorem mem_insert : k ∈ t.insert n v ↔ n = k ∨ k ∈ t := by simp [mem_iff_contains]

end LocalTable
end Decompiler.High
