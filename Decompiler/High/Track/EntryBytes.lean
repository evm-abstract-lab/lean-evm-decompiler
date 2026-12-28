import Decompiler.High.Track.Initial
import Decompiler.High.Track.Rewrite

/-!
Only the first write can use the concrete empty message buffer as a
precondition. A live read may overlap the write and still see only the
zero padding it would have read before the write. Compare the finite
initialized image, never enumerate the (possibly enormous) demand.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Track.Erase.beforeWrite from Decompiler.High.Track.Writes

private def clear (m : ByteArray) (reads : Nat → Bool) : Bool :=
  (List.range m.size).all fun i => !reads i || m[i]?.getD 0 == 0

private theorem zero {m : ByteArray} {reads : Nat → Bool} (ok : clear m reads = true)
    (i : Nat) (needed : reads i = true) :
    m[i]?.getD 0 = ByteArray.empty[i]?.getD 0 := by
  by_cases inside : i < m.size
  · have v := List.all_eq_true.mp ok i (List.mem_range.mpr inside)
    simp [needed] at v
    simpa using v
  · rw [getElem?_neg m i inside]; simp

private def unchanged (m : ByteArray) : Need → Bool
  | .full => false
  | .view g => clear m (fun i => g.first ≤ i && i < g.past)
  | .except g => m.size ≤ g.past && clear m (fun i => i < g.first || g.past ≤ i)

private theorem agreement {m : ByteArray} {d : Need} (ok : unchanged m d = true) :
    d.holds m .empty := by
  cases d with
  | full => contradiction
  | view g =>
    unfold unchanged at ok
    exact fun i lo hi => zero ok i (by simp [lo,hi])
  | except g =>
    simp only [unchanged,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨by simp [Nat.max_eq_right ok.1],fun i h => zero ok.2 i ?_⟩
    simpa using h

structure Start (source : EvmLang.High.Expr) extends Initial.Rewrite source where
  history : History

def start {e} (edit : Edit false .free e) : Start e :=
  {term := edit.term,history := edit.history,valid := by
    intro src doc s x a b ready _ final
    exact edit.correct ready (edit.input.refl s.memory) final (fun bad => by contradiction)}

private theorem dropZero {e u : EvmLang.High.Expr} {bs} (groups : List (List Fee)) (tail : Edit false .free u)
    (ok : admissible true 0 e = true)
    (value : fetch .empty [] e = some (.bytes bs))
    (equal : unchanged ⟨bs.toArray⟩ tail.input = true) :
    Tail false Initial.entry (.seq (groups.foldr Expr.meter (.setBuffer e)) u)
      (groups.foldr payFirst tail.term) := by
  intro src doc s x a b r pre final
  obtain ⟨empty,rfl⟩ := pre
  refine Run.left (a := machine s [] (.next u::a) (.eval (groups.foldr Expr.meter (.setBuffer e))))
    r.live (.one (liveStep r rfl)) ?_
  refine insertGroups groups r s.memory ?_
  intro t active mem
  refine Decompiler.High.Track.Erase.beforeWrite active ok (ready active s.memory).live ?_
  intro bytes hit
  rw [mem,empty,value] at hit
  cases hit
  let z := changeMemory t ⟨bs.toArray⟩
  have rz : Ready src z := ready active _
  have h : tail.input.holds z.memory s.memory := by rw [empty]; exact agreement equal
  exact Run.left (a := machine z [] a (.eval u)) (ready active s.memory).live (.one (liveStep rz rfl))
    (tail.correct rz h final (fun bad => by contradiction))

def entryDrop? {u : EvmLang.High.Expr} (tail : Edit false .free u) :
    (e : EvmLang.High.Expr) → Option (Start (.seq e u))
  | .meter (fee::fees) first => do
    let ⟨rhs,more,shape⟩ ← storeSite? first
    let groups := (fee::fees)::more
    guard (Initial.bounded rhs)
    if ok : admissible true 0 rhs then
      match h : fetch .empty [] rhs with
      | some (.bytes data) =>
        if agree : unchanged ⟨data.toArray⟩ tail.input then
          return {
            term := groups.foldr payFirst tail.term
            history := .drop (movedFees groups) tail.history
            valid := by rw [shape]; exact dropZero groups tail ok h agree }
        else none
      | _ => none
    else none
  | _ => none

private theorem entryDrop_result {u rhs : EvmLang.High.Expr} {data : Octets} (tail : Edit false .free u)
    (fee : Fee) (fees : List Fee) (groups : List (List Fee)) (nonempty : ∀ fs ∈ groups, fs ≠ [])
    (small : Initial.bounded rhs) (safe : admissible true 0 rhs)
    (value : fetch .empty [] rhs = some (.bytes data)) (agree : unchanged ⟨data.toArray⟩ tail.input) :
    ∃ edit, entryDrop? tail (.meter (fee::fees) (groups.foldr Expr.meter (.setBuffer rhs))) = some edit ∧
      edit.term = payFirst (fee::fees) (groups.foldr payFirst tail.term) ∧
      edit.history = .drop ((fee::fees) ++ groups.flatten) tail.history := by
  simp [entryDrop?,storeSite?_groups groups rhs nonempty,guard,small,safe,movedFees_eq]
  split
  · rename_i _ hit
    cases hit.symm.trans value
    simp [agree]
  · rename_i miss
    exact (miss data value).elim

end Decompiler.High.Track.Erase
