import Decompiler.High.Track.Facts
import Decompiler.High.Track.Values
import Decompiler.High.WordGuard

/-!
Narrow one unsigned local on a known edge of a direct comparison.
The guard neither rebinds the local nor invalidates its memory aliases.
-/
namespace Decompiler.High.Track.RefineLimits
open EvmLang EvmLang.High EvmSemantics Simplify Layouts
open private Context.get_push from Decompiler.High.Track.Facts
open private Fact.two from Decompiler.High.Track.Values

structure Refinement (q : Context) (c : EvmLang.High.Expr) (b : Bool) where
  next : Context
  valid : ∀ {m x}, q.holds m x → fetch m x c = some (.boolean b) → next.holds m x

private def limits? : Info → Option (Nat × Nat)
  | .unsigned => some (0,UInt256.size-1)
  | .bounded lo hi => if hi < UInt256.size then some (lo,hi) else none
  | _ => none

private theorem limits_input {i lo hi} (known : limits? i = some (lo,hi)) :
    (i = .bounded lo hi ∨ (i = .unsigned ∧ lo = 0 ∧ hi = UInt256.size-1)) ∧
    hi < UInt256.size := by
  cases i <;> simp [limits?] at known
  · obtain ⟨rfl,rfl⟩ := known
    exact ⟨.inr ⟨rfl,rfl,rfl⟩,by decide⟩
  · obtain ⟨fits,rfl,rfl⟩ := known
    exact ⟨.inl rfl,fits⟩

private theorem limits_ok {i : Info} {v : Scalar} {lo hi : Nat}
    (known : limits? i = some (lo,hi)) (h : i.matches v) :
    ∃ w, v = .uint w ∧ lo ≤ w.toNat ∧ w.toNat ≤ hi := by
  rcases (limits_input known).1 with rfl | ⟨rfl,rfl,rfl⟩
  · exact h
  · obtain ⟨w,rfl⟩ := h
    exact ⟨w,rfl,Nat.zero_le _,Nat.le_sub_one_of_lt w.val.isLt⟩

private def update (q : Context) (n lo hi : Nat) : Context :=
  {q with defs := q.defs.insert n (.bounded lo hi)}

private theorem get_update (q : Context) (n lo hi i : Nat) :
    (update q n lo hi).get i = if i = n then .bounded lo hi else q.get i :=
  Context.get_push q n i (.bounded lo hi)

private theorem refined {q : Context} {m x} {n lo hi : Nat} {w : UInt256}
    (pre : q.holds m x) (read : x.lookup n = some (.uint w))
    (bounds : lo ≤ w.toNat ∧ w.toNat ≤ hi) : (update q n lo hi).holds m x := by
  refine ⟨pre.contents,⟨?_,?_⟩,pre.shared,pre.initial⟩
  · intro i v hit
    rw [get_update]
    split
    · subst i
      exact ⟨w,Option.some.inj (hit.symm.trans read),bounds⟩
    · exact pre.definitions.1 i v hit
  · intro i word hit
    rw [get_update] at hit
    split at hit
    · contradiction
    · exact pre.definitions.2 i word hit

/-- A cut at t separates values below t from those at least t. Require
    both parts to be nonempty before converting to inclusive bounds. -/
private def cut? (lo hi t : Nat) (below : Bool) : Option (Nat × Nat) :=
  if lo < t ∧ t ≤ hi then some (if below then (lo,t-1) else (t,hi)) else none

/-- Excluding an interior point cannot improve either endpoint. -/
private def point? (lo hi k : Nat) (equal : Bool) : Option (Nat × Nat) :=
  if lo < hi ∧ lo ≤ k ∧ k ≤ hi then
    if equal then some (k,k)
    else if k = lo then some (lo+1,hi)
    else if k = hi then some (lo,hi-1)
    else none
  else none

private theorem point_ok {lo hi k w lo' hi' : Nat} {equal : Bool}
    (found : point? lo hi k equal = some (lo',hi'))
    (lower : lo ≤ w) (upper : w ≤ hi) (eq : equal = true ↔ w = k) :
    lo' ≤ w ∧ w ≤ hi' := by
  simp only [point?,eq] at found
  repeat' split at found
  all_goals cases found <;> omega

private def narrow? (lo hi : Nat) (op : String) (first b : Bool) (k : UInt256) :
    Option (Nat × Nat) :=
  match op with
  | "==" => point? lo hi k.toNat b
  | "!=" => point? lo hi k.toNat (!b)
  | _ => do
    let test ← WordGuard.normalize op first k
    cut? lo hi test.exclusive (b == test.below)

private abbrev pair {α : Type} (first : Bool) (x k : α) :=
  if first then [x,k] else [k,x]

private theorem equality (first : Bool) (w k : UInt256) :
    oneValue "==" [] (pair first (.uint w) (.uint k)) = some (.boolean (w.toNat == k.toNat)) ∧
    oneValue "!=" [] (pair first (.uint w) (.uint k)) = some (.boolean (w.toNat != k.toNat)) := by
  have same : (w.toNat == k.toNat) = (w == k) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => congrArg UInt256.mk (Fin.ext h),fun h => h ▸ rfl⟩
  rw [bne,same]
  cases first
  · have flip : (w == k) = (k == w) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact eq_comm
    rw [flip]
    exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

private theorem narrow_ok {lo hi lo' hi' : Nat} {op : String} {first b : Bool} {k w : UInt256}
    (found : narrow? lo hi op first b k = some (lo',hi'))
    (lower : lo ≤ w.toNat) (upper : w.toNat ≤ hi)
    (cmp : oneValue op [] (pair first (.uint w) (.uint k)) = some (.boolean b)) :
    lo' ≤ w.toNat ∧ w.toNat ≤ hi' := by
  unfold narrow? at found
  split at found
  · rw [(equality first w k).1] at cmp
    cases cmp
    exact point_ok found lower upper beq_iff_eq
  · rw [(equality first w k).2] at cmp
    cases cmp
    exact point_ok found lower upper (by simp)
  obtain ⟨test,norm,cut⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,pure,hit⟩ := Option.bind_eq_some_iff.mp cmp
  split at hit <;> cases hit
  have below := WordGuard.normalize_iff norm w
  unfold pair at pure
  rw [pure] at below
  simp only [Option.some.injEq,List.cons.injEq,Scalar.boolean.injEq,and_true] at below
  simp only [cut?,beq_iff_eq,below] at cut
  split at cut <;> try contradiction
  split at cut <;> cases cut <;> omega

private theorem narrow_strict {lo hi lo' hi' : Nat} {op : String} {first b : Bool} {k : UInt256}
    (found : narrow? lo hi op first b k = some (lo',hi')) :
    lo ≤ lo' ∧ lo' ≤ hi' ∧ hi' ≤ hi ∧ (lo < lo' ∨ hi' < hi) := by
  unfold narrow? at found
  split at found
  all_goals
    first
    | unfold point? at found
    | obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
      unfold cut? at found
    repeat' split at found
    all_goals cases found <;> omega

private def direct? (q : Context) (op : String) (n : Nat) (k : UInt256) (first b : Bool) :
    Option (Refinement q (.apply op [] (pair first (.var n) (.literal (.uint k)))) b) := do
  let ⟨(lo,hi),known⟩ ← (limits? (q.get n)).attach
  let ⟨(lo',hi'),found⟩ ← (narrow? lo hi op first b k).attach
  return ⟨update q n lo' hi',by
    intro m x pre hit
    have read : ∃ v, x.lookup n = some v ∧
        oneValue op [] (pair first v (.uint k)) = some (.boolean b) := by
      cases first
      · obtain ⟨_,_,lit,var,cmp⟩ := Fact.two hit
        cases lit
        exact ⟨_,var,cmp⟩
      · obtain ⟨_,_,var,lit,cmp⟩ := Fact.two hit
        cases lit
        exact ⟨_,var,cmp⟩
    obtain ⟨v,var,cmp⟩ := read
    obtain ⟨w,rfl,left,right⟩ := limits_ok known (pre.definitions.1 n v var)
    exact refined pre var (narrow_ok found left right cmp)⟩

/-- Refine only a direct unsigned local/literal comparison on the given edge. -/
def refine? (q : Context) (c : EvmLang.High.Expr) (b : Bool) : Option (Refinement q c b) :=
  match c with
  | .apply op [] [.var n,.literal (.uint k)] => direct? q op n k true b
  | .apply op [] [.literal (.uint k),.var n] => direct? q op n k false b
  | _ => none

/-- Every result updates only one definition to a nonempty proper subinterval. -/
theorem refine?_result {q c b} {r : Refinement q c b} (hit : refine? q c b = some r) :
    ∃ n lo hi lo' hi', r.next = {q with defs := q.defs.insert n (.bounded lo' hi')} ∧
      (q.get n = .bounded lo hi ∨ (q.get n = .unsigned ∧ lo = 0 ∧ hi = UInt256.size-1)) ∧
      hi < UInt256.size ∧ lo ≤ lo' ∧ lo' ≤ hi' ∧ hi' ≤ hi ∧ (lo < lo' ∨ hi' < hi) := by
  unfold refine? at hit
  split at hit <;> try contradiction
  all_goals
    unfold direct? at hit
    obtain ⟨⟨⟨lo,hi⟩,known⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨⟨lo',hi'⟩,found⟩,_,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    obtain ⟨typed,fits⟩ := limits_input known
    exact ⟨_,lo,hi,lo',hi',rfl,typed,fits,narrow_strict found⟩

/-- A successful lower-bound guard keeps the previous inclusive upper bound. -/
theorem refine?_ge {q : Context} {n lo hi : Nat} {k : UInt256}
    (known : q.get n = .bounded lo hi) (fits : hi < UInt256.size)
    (lower : lo < k.toNat) (upper : k.toNat ≤ hi) :
    ∃ r, refine? q (.apply ">=" [] [.var n,.literal (.uint k)]) true = some r ∧
      r.next.get n = .bounded k.toNat hi := by
  have old : limits? (q.get n) = some (lo,hi) := by simp [known,limits?,fits]
  have cut : narrow? lo hi ">=" true true k = some (k.toNat,hi) := by
    change cut? lo hi k.toNat false = _
    simp [cut?,lower,upper]
  change ∃ r, direct? q ">=" n k true true = some r ∧ r.next.get n = .bounded k.toNat hi
  rw [direct?,Option.attach_eq_some _ ⟨_,old⟩]
  dsimp only [bind,Option.bind_some]
  rw [Option.attach_eq_some _ ⟨_,cut⟩]
  exact ⟨_,rfl,by simp [get_update]⟩

end Decompiler.High.Track.RefineLimits
