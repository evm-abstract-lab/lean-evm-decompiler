import Decompiler.High.Outline.Lines

/-!
Expose only the words which the continuation reads. One otherwise
unused name can receive the final byte image. That name and all
discarded words are then unavailable, also in hidden fee arguments.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

private def hide (visible : Std.HashSet Nat) : List Nat → Std.HashSet Nat
  | [] => visible
  | n::ns => hide (visible.erase n) ns

private theorem mem_hide (visible : Std.HashSet Nat) (ns : List Nat) (n : Nat) :
    n ∈ hide visible ns ↔ n ∈ visible ∧ n ∉ ns := by
  induction ns generalizing visible with
  | nil => simp [hide]
  | cons k ns ih =>
    simp [hide,ih,Std.HashSet.mem_erase,ne_comm,and_comm,and_left_comm,and_assoc]

/-- Scope changes cost one deletion per local in the extracted block.
    A long sequence of calls can have many surrounding bindings. -/
def ScopeAfter (q : Scope) (bound live : List Nat) : Scope :=
  { table := q.table
    checkNames := q.checkNames
    reserved := q.reserved.insertMany bound
    limit := max q.limit (bound.foldl max 0 + 1)
    names := (hide q.names bound).insertMany live }

private theorem covered (q : Scope) {bound live : List Nat} {n : Nat}
    (mem : n ∈ bound) : n < (ScopeAfter q bound live).limit := by
  have upper : ∀ (xs : List Nat) (seed : Nat), seed ≤ xs.foldl max seed ∧
      ∀ i ∈ xs, i ≤ xs.foldl max seed := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro seed
      obtain ⟨le,holds⟩ := ih (max seed x)
      refine ⟨Nat.le_trans (Nat.le_max_left ..) le,?_⟩
      exact List.forall_mem_cons.mpr ⟨Nat.le_trans (Nat.le_max_right ..) le,holds⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ((upper bound 0).2 n mem)) (Nat.le_max_right ..)

/-- An extra scalar returned by a helper is private to the call. The
    successor may use the original word but cannot observe the temporary. -/
theorem privateResult {q : Scope} {j tmp : Nat} (hidden : q.visible tmp = false) (clear : q.clear [some j] = true)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true) (w extra : Scalar) :
    Extension q (ScopeAfter q [j,tmp] [j]) [(j,w)] [(j,w),(tmp,extra)] := by
  refine ⟨rfl,Nat.le_max_left ..,?_,fun _ h => covered q h,by simp,?_⟩
  · intro n h
    apply covered q
    exact List.mem_append_left [tmp] (show n ∈ [j] from h)
  intro old new agree
  have missing (n : Nat) := Std.HashMap.getElem?_eq_none (Std.HashMap.not_mem_of_isEmpty (a := n) clean)
  have extended : q.agree old ((tmp,extra)::new) := by
    intro n
    by_cases eq : n = tmp
    · subst n
      simp [missing,hidden]
    · simpa [missing,List.lookup,beq_eq_false_iff_ne.mpr eq] using agree n
  have safe : ∀ n ∈ ([(j,w)] : Locals).map Prod.fst, q.limit ≤ n := by
    simpa [Scope.clear] using clear
  intro n
  have same := extended.push _ safe n
  simp only [Simplify.Scope.extend,Scope.tracks_table active,if_true,missing] at same
  simp only [ScopeAfter,Std.HashMap.getElem?_empty]
  intro ok
  apply same
  have visible : j = n ∨ (n ∈ q.names ∧ n ∉ [j,tmp]) := by
    simpa [Scope.visible,Scope.tracks,active,mem_hide] using ok
  have kept : j = n ∨ n ∈ q.names := visible.imp id And.left
  simpa [Scope.visible,Scope.tracks,active] using kept

theorem outside {n : Nat} {ls : Locals} (miss : n ∉ ls.map Prod.fst) (tail : Locals) :
    (ls ++ tail).lookup n = tail.lookup n := by
  have none : ls.lookup n = none := List.lookup_eq_none_iff.mpr
    (fun x mem => bne_iff_ne.mpr (fun eq => miss (List.mem_map.mpr ⟨x,mem,eq.symm⟩)))
  simp [List.lookup_append,none]

theorem captured {n} {q : Scope} {x y} (active : q.tracks = true) (clean : q.subst.isEmpty = true)
    (h : q.agree x y) (ok : q.visible n = true) :
    ∃ val, x.lookup n = some val ∧ y.lookup n = some val := by
  have pair := h n
  simp only [Std.HashMap.getElem?_eq_none (Std.HashMap.not_mem_of_isEmpty (a := n) clean),ok,forall_const] at pair
  have valid := pair.2 active
  cases read : x.lookup n with
  | none => contradiction
  | some v => exact ⟨v,rfl,pair.1.symm.trans read⟩

variable {q : Scope} {ls : List Line} {ρ : Names} {x y : Locals} {m : ByteArray}

theorem restored {xs ys : Locals} {bound live : List Nat} (active : q.tracks = true)
    (clean : q.subst.isEmpty = true) (left : xs.map Prod.fst = bound)
    (subset : ∀ n ∈ ys.map Prod.fst, n ∈ bound)
    (equal : ∀ n ∈ live, ∃ val, xs.lookup n = some val ∧ ys.lookup n = some val)
    (nonempty : bound ≠ []) :
    Extension q (ScopeAfter q bound live) xs ys := by
  refine ⟨rfl,Nat.le_max_left ..,fun n mem => covered q (left ▸ mem),
    fun n mem => covered q (subset n mem),fun empty => nonempty (by simp [← left,empty]),?_⟩
  intro old new h n
  simp only [ScopeAfter,Std.HashMap.getElem?_empty]
  intro ok
  have visible : (n ∈ q.names ∧ n ∉ bound) ∨ n ∈ live := by
    simp only [Scope.visible] at ok
    change (!q.tracks || _) = true at ok
    simpa [active,mem_hide] using ok
  rcases visible with ⟨here,miss⟩|used
  · have before := h n
    have free : q.visible n = true := by simp [Scope.visible,here]
    have missOld : n ∉ xs.map Prod.fst := left ▸ miss
    have missNew : n ∉ ys.map Prod.fst := fun mem => miss (subset n mem)
    rw [outside missOld,outside missNew]
    rw [Std.HashMap.getElem?_eq_none (Std.HashMap.not_mem_of_isEmpty (a := n) clean)] at before
    exact before free
  · obtain ⟨v,hx,hy⟩ := equal n used
    simp [List.lookup_append,hx,hy]

structure Results (q : Scope) (ls : List Line) (ρ : Names) where
  live : List Nat
  numbers : List Nat
  update : Option Nat
  read : live.mapM (fun n => ρ.refs.lookup n) = some numbers
  writesBuffer : update.isSome = writes ls
  published : update.isSome = true → ρ.image = true
  available : ∀ n ∈ live ++ update.toList, n ∈ boundNames ls
  unique : (live ++ update.toList).Nodup
  produced : live ++ update.toList ≠ []
  nonempty : boundNames ls ≠ []
  active : q.table ≠ []
  clean : q.subst.isEmpty = true

def Results.next (r : Results q ls ρ) := ScopeAfter q (boundNames ls) r.live

def Results.locals (r : Results q ls ρ) := r.live ++ r.update.toList

def Results.selected (r : Results q ls ρ) :=
  r.numbers ++ (r.update.toList.map fun _ => ρ.current)

def Results.finish (r : Results q ls ρ) (body : Expr) : Expr :=
  match r.update with
  | some n => .seq (.setBuffer (.var n)) body
  | none => body

def results? (q : Scope) (ls : List Line) (ρ : Names) (live : List Nat) :
    Option (Results q ls ρ) := do
  let update := if writes ls then (boundNames ls).find? (fun n => !live.contains n) else none
  let ⟨numbers,ok⟩ ← (live.mapM (fun n => ρ.refs.lookup n)).attach
  if ready : update.isSome = true → ρ.image = true then
    if valid : update.isSome = writes ls ∧ (∀ n ∈ live ++ update.toList, n ∈ boundNames ls) ∧
        (live ++ update.toList).Nodup ∧ live ++ update.toList ≠ [] ∧ boundNames ls ≠ [] ∧
        q.table ≠ [] ∧ q.subst.isEmpty = true then
      return ⟨live,numbers,update,ok,valid.1,ready,valid.2.1,valid.2.2.1,valid.2.2.2.1,
        valid.2.2.2.2.1,valid.2.2.2.2.2.1,valid.2.2.2.2.2.2⟩
    else none
  else none

end Decompiler.High.Outline
