import Decompiler.High.Track.SegmentControl
import Decompiler.High.Track.SegmentData

namespace Decompiler.High.Track
open Simplify (admissible admissibleList unaryOutput)

/-- An unchanged tail can resume with the incoming memory and locals and
    arbitrary results. Charges and native effects still run in place. -/
def Passive (e : EvmLang.High.Expr) : Prop :=
  ∀ {m x} {Q : Post} {K : OnTransfer}, (∀ vs, Q m x vs) → Segment m x e Q K

/-- The head may change memory and locals. Drop just the slots installed by
    this binding, even when names are ignored, repeated or shadowed. -/
theorem Segment.thenPassive {m x} {Q : Post} {K e u w ns}
    (head : Segment m x e (fun p y _ => ∀ vs, Q p y vs) K) (tail : Passive u) :
    Segment m x (.bind w ns e u) Q K := by
  refine Segment.bind (R := fun p y _ => ∀ vs, Q p y vs) head ?_
  intro t y vs post _
  apply tail
  simpa only [List.drop_left] using post

namespace Passive

variable {e u c : EvmLang.High.Expr}

theorem «prefix» (h : Passive e) (P : Pre) : Prefix P e e (fun m x _ => P m x) := by
  apply Segment.prefix
  intro m x pre
  apply h
  exact fun _ => ⟨rfl,pre⟩

theorem term {k} (ok : admissible true k e = true) : Passive e :=
  fun post => Segment.term ok (fun v _ => post [v])

theorem tuple {k es} (ok : admissibleList true k es = true) : Passive (.tuple es) :=
  fun post => Segment.tuple ok (fun vs _ => post vs)

theorem independent {k name es} (ok : admissibleList true k es = true)
    (safe : Track.independent name = true) : Passive (.apply name [] es) :=
  fun post => Segment.independent ok safe post

theorem meter {fs} (part : Passive e) : Passive (.meter fs e) :=
  fun post => Segment.meter fs (part post)

private theorem ignoreResult {m x} {Q : Post} {K} (h : Passive e) (post : ∀ vs, Q m x vs) :
    Segment m x e (fun p y _ => ∀ vs, Q p y vs) K :=
  @h m x (fun p y _ => ∀ vs, Q p y vs) K (fun _ => post)

theorem seq (head : Passive e) (tail : Passive u) : Passive (.seq e u) :=
  fun post => Segment.seq (head.ignoreResult post) (fun done => tail done)

theorem branch (cond : Passive c) (yes : Passive e) (no : Passive u) :
    Passive (.branch c e u) := by
  intro m x Q K post
  exact Segment.branch (R := fun p y _ => ∀ vs, Q p y vs)
    (cond.ignoreResult post) (fun done => yes done) (fun done => no done)

theorem bind {w ns} (head : Passive e) (tail : Passive u) : Passive (.bind w ns e u) :=
  fun post => Segment.thenPassive (head.ignoreResult post) tail

-- Terms are read in place. Certify admissibility for every sufficiently
-- large limit so the bound on local names is computed only in the proof.
mutual
private def scalar? : (e : EvmLang.High.Expr) →
    Option (PLift (∃ n, ∀ k ≥ n, admissible true k e = true))
  | .var n => some ⟨⟨n+1,fun _ h => decide_eq_true h⟩⟩
  | .literal _ | .buffer => some ⟨⟨0,fun _ _ => rfl⟩⟩
  | .apply name fs es =>
    if kind : unaryOutput name fs then do
      let args ← operands? es
      return ⟨by
        obtain ⟨n,ok⟩ := args.down
        exact ⟨n,fun k h => (Bool.and_eq_true ..).mpr ⟨kind,ok k h⟩⟩⟩
    else none
  | _ => none
termination_by structural e => e

private def operands? : (es : List EvmLang.High.Expr) →
    Option (PLift (∃ n, ∀ k ≥ n, admissibleList true k es = true))
  | [] => some ⟨⟨0,fun _ _ => rfl⟩⟩
  | e :: es => do
    let head ← scalar? e
    let tail ← operands? es
    return ⟨by
      obtain ⟨i,first⟩ := head.down
      obtain ⟨j,rest⟩ := tail.down
      refine ⟨max i j, fun k h => ?_⟩
      obtain ⟨hi,hj⟩ := Nat.max_le.mp h
      exact (Bool.and_eq_true ..).mpr ⟨first k hi,rest k hj⟩⟩
termination_by structural es => es
end

private def native? : (e : EvmLang.High.Expr) → Option (PLift (Passive e))
  | .apply name [] es =>
    if safe : Track.independent name then do
      let args ← operands? es
      return ⟨by
        obtain ⟨k,ok⟩ := args.down
        exact independent (ok k (Nat.le_refl _)) safe⟩
    else none
  | _ => none

end Passive

/-- Each control node and leaf costs one unit of depth. The scalar check
    covers the whole operand tree at a leaf. -/
def passive? : (fuel : Nat) → (e : EvmLang.High.Expr) → Option (PLift (Passive e))
  | 0, _ => none
  | fuel+1, .meter _ e => do
    let part ← passive? fuel e
    return ⟨Passive.meter part.down⟩
  | fuel+1, .seq e u => do
    let head ← passive? fuel e
    let tail ← passive? fuel u
    return ⟨Passive.seq head.down tail.down⟩
  | fuel+1, .branch c e u => do
    let cond ← passive? fuel c
    let yes ← passive? fuel e
    let no ← passive? fuel u
    return ⟨Passive.branch cond.down yes.down no.down⟩
  | fuel+1, .bind _ _ e u => do
    let head ← passive? fuel e
    let tail ← passive? fuel u
    return ⟨Passive.bind head.down tail.down⟩
  | _+1, .tuple es => do
    let args ← Passive.operands? es
    return ⟨by
      obtain ⟨k,ok⟩ := args.down
      exact Passive.tuple (ok k (Nat.le_refl _))⟩
  | _+1, e =>
    match Passive.scalar? e with
    | some arg => some ⟨by
        obtain ⟨k,ok⟩ := arg.down
        exact Passive.term (ok k (Nat.le_refl _))⟩
    | none => Passive.native? e
termination_by structural fuel => fuel

end Decompiler.High.Track
