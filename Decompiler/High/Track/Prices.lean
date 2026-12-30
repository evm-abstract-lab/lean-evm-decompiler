import Decompiler.High.Track.Agreement
import Decompiler.High.Simplify.Code

/-! An erased write still owns all its checks. Move the ordered list to
the next evaluated operand, without combining costs. This is also where
we relate fee checks across different private byte images. -/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

variable {P Q : Rel} {through : Bool} {u v e f : Expr} {fs : List Fee}
  {src : ByteArray} {d : Document} {s : State} {m : ByteArray} {x : Locals} {a b : List Kont}

private theorem paid {fee t} (r : Ready src s) (hit : charge x s fee = some t) :
    d.step (machine s x a (.eval (.meter (fee::fs) e))) =
      some (machine t x a (.eval (.meter fs e)),observeExit t) := by
  rw [step_live r.live]
  change (do
    let z ← charge x s fee
    some (machine z x a (.eval (.meter fs e)),observeExit z)) = _
  rw [hit]
  rfl

/-- The suffix can have an existing group of fees. Leave it intact. -/
theorem payments {more : List Fee} {y : Locals}
    (cost : ∀ f ∈ fs, ∀ z, charge x z f = charge y z f)
    (r : Ready src s) (m : ByteArray)
    (next : ∀ {t}, Ready src t → t.memory = s.memory →
      Run d (machine t x a (.eval u)) (machine (changeMemory t m) y b (.eval (.meter more v)))) :
    Run d (machine s x a (.eval (.meter fs u))) (machine (changeMemory s m) y b (.eval (.meter (fs++more) v))) := by
  induction fs generalizing s with
  | nil => exact Run.left (ready r m).live (.one (liveStep r rfl)) (next r rfl)
  | cons g gs ih =>
    cases hit : charge x s g with
    | none =>
      refine Run.stuck r.live (ready r m).live ?_
      rw [step_live r.live]
      change (do
        let z ← charge x s g
        some (machine z x a (.eval (.meter gs u)),observeExit z)) = _
      rw [hit]
      rfl
    | some t =>
      have same := (priceFrame r hit).1 m
      rw [cost g (by simp)] at same
      refine Run.step (paid r hit)
        (paid (t := changeMemory t m) (ready r m) same) ?_
      cases active : t.isDone with
      | true => exact Run.endAt active active
      | false =>
        obtain ⟨rt,mem⟩ := (priceFrame r hit).2 active
        exact ih (fun f hf => cost f (List.mem_cons_of_mem g hf)) rt
          (fun later eq => next later (eq.trans mem))

theorem Keeps.meter (part : Keeps P through u v Q) :
    Keeps P through (.meter fs u) (.meter fs v) Q := by
  intro src d s m x a b r h final resume
  have next : Run d (machine s x a (.eval (.meter fs u)))
      (machine (changeMemory s m) x b (.eval (.meter (fs++[]) v))) := by
    apply payments (x := x) (y := x) (fs := fs) (fun _ _ _ => rfl) r m
    intro t rt mem
    exact Run.right rt.live (.one (liveStep (ready rt m) rfl)) (part rt (mem.symm ▸ h) final resume)
  simpa only [List.append_nil] using next

private theorem entered {z : Machine} (r : Ready src s)
    (rest : Run d z (machine s x a (.eval e))) :
    Run d z (machine s x (feeStack e a) (.eval (feeOperand e))) := by
  cases e <;> first | exact rest | exact Run.entered rest (liveStep r rfl) r.live

/-- Attach a dropped statement's prices exactly where evaluation first
    enters the following expression. All partial failures stay observable. -/
theorem insert (r : Ready src s) (m : ByteArray)
    (endAt : ∀ {t}, Ready src t → t.memory = s.memory →
      Run d (machine t x a (.eval u)) (machine (changeMemory t m) x b (.eval v))) :
    Run d (machine s x a (.eval (.meter fs u))) (machine (changeMemory s m) x b (.eval (payFirst fs v))) := by
  have enter : Silent d (machine (changeMemory s m) x b (.eval (payFirst fs v)))
      (machine (changeMemory s m) x (feeStack v b) (.eval (appendPrices fs (feeOperand v)))) := by
    cases v <;> first | exact ⟨0,.nil _⟩ | exact Silent.one (liveStep (ready r m) rfl)
  refine Run.right r.live enter ?_
  unfold appendPrices
  cases eq : pending fs (feeOperand v) with
  | mk more inner =>
    apply payments (x := x) (y := x) (more := more) (fs := fs) (fun _ _ _ => rfl) r m
    intro t rt mem
    change Run d (machine t x a (.eval u))
      (machine (changeMemory t m) x (feeStack v b) (.eval (.meter more inner)))
    have rest := entered (ready rt m) (endAt rt mem)
    rcases afterPrices eq with ⟨rfl,same⟩ | same
    · rw [same] at rest
      exact Run.right rt.live (.one (liveStep (ready rt m) rfl)) rest
    · rw [same] at rest
      exact rest

/-- Wiring starts a fresh meter when the current group is full. Keep the
    outermost group first and stop at the assignment, never crossing a
    binder. Empty meters have a separate node in the position index. -/
structure StoreSite (e : Expr) where
  rhs : Expr
  groups : List (List Fee)
  shape : e = groups.foldr Expr.meter (.setBuffer rhs)

def storeSite? : (e : Expr) → Option (StoreSite e)
  | .setBuffer rhs => some ⟨rhs,[],rfl⟩
  | .meter fs e => do
    guard (!fs.isEmpty)
    let ⟨rhs,groups,shape⟩ ← storeSite? e
    return ⟨rhs,fs::groups,congrArg (Expr.meter fs) shape⟩
  | _ => none

/-- Every depth of nonempty groups exposes exactly the original RHS. -/
theorem storeSite?_groups (groups : List (List Fee)) (rhs : Expr)
    (nonempty : ∀ fs ∈ groups, fs ≠ []) :
    storeSite? (groups.foldr Expr.meter (.setBuffer rhs)) = some ⟨rhs,groups,rfl⟩ := by
  induction groups with
  | nil => rfl
  | cons fs groups ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp nonempty
    cases fs with
    | nil => contradiction
    | cons fee fees =>
      change storeSite? (.meter (fee::fees) (groups.foldr Expr.meter (.setBuffer rhs))) = _
      rw [storeSite?,ih rest]
      rfl

/-- Only the source index needs the complete list of moved checkpoints.
    Share the innermost group, which wiring fills first. -/
def movedFees : List (List Fee) → List Fee
  | [] => []
  | [fs] => fs
  | fs::gs::more => fs ++ movedFees (gs::more)

theorem movedFees_eq (groups : List (List Fee)) : movedFees groups = groups.flatten := by
  induction groups with
  | nil => rfl
  | cons fs groups ih =>
    cases groups with
    | nil => exact (List.append_nil fs).symm
    | cons => rw [movedFees,ih,← List.flatten_cons]

def priceGroups : Expr → List (List Fee)
  | .meter fees e => fees :: priceGroups e
  | _ => []

private theorem appendGroups (fs : List Fee) (v : Expr) :
    (priceGroups (appendPrices fs v)).flatten = fs ++ (priceGroups v).flatten ∧
    (fs.length ≤ 128 → (∀ gs ∈ priceGroups v, gs.length ≤ 128) →
      ∀ gs ∈ priceGroups (appendPrices fs v), gs.length ≤ 128) := by
  have form : appendPrices fs v = .meter fs v ∨
      ∃ gs e, v = .meter gs e ∧ appendPrices fs v = .meter (fs ++ gs) e ∧
        fs.length + gs.length ≤ 128 := by
    cases v <;> simp only [appendPrices, pending] <;> try (left; rw [List.append_nil])
    split
    · rename_i h
      exact Or.inr ⟨_,_,rfl,rfl,of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2⟩
    · exact Or.inl (by simp)
  rcases form with same | ⟨gs,e,rfl,same,size⟩
  · rw [same]
    exact ⟨rfl,fun fits budget => List.forall_mem_cons.mpr ⟨fits,budget⟩⟩
  · rw [same]
    exact ⟨List.append_assoc _ _ _,fun _ budget => List.forall_mem_cons.mpr
      ⟨by simpa using size,(List.forall_mem_cons.mp budget).2⟩⟩

/-- The checkpoints recorded by a drop are precisely the prefix of the
    new operand, even across a merge with the suffix's own first meter.
    All resulting groups respect the same codec budget as the inputs. -/
theorem payGroups_result (groups : List (List Fee)) (v : Expr) :
    let out := priceGroups (feeOperand (groups.foldr payFirst v))
    out.flatten = movedFees groups ++ (priceGroups (feeOperand v)).flatten ∧
    ((∀ fs ∈ groups ++ priceGroups (feeOperand v), fs.length ≤ 128) →
      ∀ fs ∈ out, fs.length ≤ 128) := by
  have operand (fs : List Fee) (e : Expr) :
      feeOperand (payFirst fs e) = appendPrices fs (feeOperand e) := by cases e <;> rfl
  rw [movedFees_eq]
  induction groups with
  | nil => exact ⟨rfl,id⟩
  | cons fs groups ih =>
    simp only [List.foldr_cons,operand]
    obtain ⟨head,cap⟩ := appendGroups fs (feeOperand (groups.foldr payFirst v))
    refine ⟨by rw [head,ih.1,List.flatten_cons,List.append_assoc],?_⟩
    intro budget
    obtain ⟨fits,rest⟩ := List.forall_mem_cons.mp budget
    exact cap fits (ih.2 rest)

/-- Insert the inner groups first. Each payment still sees the same
    locals, including any operands referenced by a dynamic price. -/
theorem insertGroups (groups : List (List Fee)) (r : Ready src s) (m : ByteArray)
    (endAt : ∀ {t}, Ready src t → t.memory = s.memory →
      Run d (machine t x a (.eval u)) (machine (changeMemory t m) x b (.eval v))) :
    Run d (machine s x a (.eval (groups.foldr Expr.meter u)))
      (machine (changeMemory s m) x b (.eval (groups.foldr payFirst v))) := by
  induction groups generalizing s with
  | nil => exact endAt r rfl
  | cons fs groups ih =>
    refine insert (fs := fs) (u := groups.foldr Expr.meter u)
      (v := groups.foldr payFirst v) r m ?_
    intro t rt mem
    exact ih rt (fun later eq => endAt later (eq.trans mem))

end Decompiler.High.Track.Erase
