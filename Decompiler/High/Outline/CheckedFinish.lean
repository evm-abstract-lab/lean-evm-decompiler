import Decompiler.High.Outline.Selection

namespace Decompiler.High.Outline.Checked
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

def reject : Expr := .apply "revert" [] [.literal (.bytes [])]

def resume (n : Nat) : Expr :=
  .seq (.branch (.var (n+1)) (.literal .unit) reject) (.var n)

def receive (n : Nat) (call : Expr) : Expr := .bind false [some n,some (n+1)] call (resume n)

abbrev frame (n : Nat) : Kont := .bind [some n,some (n+1)] (resume n)

variable {d d' : Document} {s : State} {x y z : Locals} {a b : List Kont}
  {R : Machine → Machine → Prop}

private theorem readLocal {i : Nat} {v : Scalar} (live : s.isDone = false)
    (hit : z.lookup i = some v) :
    Silent d (machine s z b (.eval (.var i))) (machine s z b (.values [v])) := by
  apply Silent.one
  rw [step_live live]
  change (do let w ← z.lookup i
             some (machine s z b (.values [w]),[])) = _
  rw [hit]
  rfl

private theorem choose (n : Nat) (w : Scalar) (ok : Bool) (live : s.isDone = false) :
    Silent d (machine s y (frame n :: b) (.values [w,.boolean ok]))
      (machine s ((n,w)::(n+1,.boolean ok)::y) (.next (.var n)::.pop 2::b)
        (.eval (if ok then .literal .unit else reject))) := by
  let env : Locals := (n,w)::(n+1,.boolean ok)::y
  let rest := Kont.next (.var n)::.pop 2::b
  let test := Kont.choose (.literal .unit) reject::rest
  have flag : env.lookup (n+1) = some (.boolean ok) := by
    simp [env,List.lookup,beq_eq_false_iff_ne.mpr (Nat.succ_ne_self n)]
  refine (Silent.one (b := machine s env (.pop 2::b) (.eval (resume n))) ?_).then ?_
  · rw [step_live live]; rfl
  refine (Silent.one (b := machine s env rest
    (.eval (.branch (.var (n+1)) (.literal .unit) reject))) ?_).then ?_
  · rw [step_live live]; rfl
  refine (Silent.one ?_).then ((readLocal (b := test) live flag).then (.one ?_))
    <;> rw [step_live live] <;> rfl

/-- Read the result before removing both temporary bindings, even if they
    shadow names in the caller. -/
theorem succeed (n : Nat) (w : Scalar) (live : s.isDone = false) :
    Silent d (machine s y (frame n :: b) (.values [w,.boolean true]))
      (machine s y b (.values [w])) := by
  let env : Locals := (n,w)::(n+1,.boolean true)::y
  have value : env.lookup n = some w := by simp [env,List.lookup]
  apply (choose n w true live).then
  refine (Silent.one (b := machine s env (.next (.var n)::.pop 2::b) (.values [.unit])) ?_).then ?_
  · rw [step_live live]; rfl
  refine (Silent.one ?_).then ((readLocal (b := .pop 2::b) live value).then (.one ?_))
    <;> rw [step_live live] <;> rfl

private theorem prepareReject (live : s.isDone = false) :
    Silent d (machine s x a (.eval reject))
      (machine s x a (.args (.prim "revert" []) [.bytes []] [])) := by
  have args := evaluateList (d := d) (limit := 0) false x a live
    (.prim "revert" []) [] [.literal (.bytes [])] rfl
  refine (Silent.one ?_).then args
  rw [step_live live]
  rfl

private theorem sameReject (live : s.isDone = false) :
    Pair d d' R (machine s x a (.eval reject)) (machine s y b (.eval reject)) := by
  apply Outline.before (prepareReject live) (prepareReject live)
  let t := {s with halt := HaltKind.Reverted, hReturn := ByteArray.empty}
  let c := Control.args (.prim "revert" []) [.bytes []] []
  have go (doc env ks) : Document.step doc (machine s env ks c) =
      some (machine t env ks (if t.callStack.isEmpty then .values [] else .child "revert"),
        observeExit t) := by
    rw [step_live live]
    rfl
  cases top : t.callStack.isEmpty with
  | true =>
    have done : t.isDone = true := top
    exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit (go d x a) (go d' y b) done done⟩
  | false =>
    -- A suspended caller prevents an exit. Revert cannot dispatch a nested call or creation.
    have active : t.isDone = false := top
    have quiet : observeExit t = [] := by simp [observeExit,active]
    have blocked : nested "revert" t = none := by
      unfold nested
      rw [top]
      rfl
    rw [ite_eq_right (Bool.eq_false_iff.mp top),quiet] at go
    apply Outline.before (.one (go d x a)) (.one (go d' y b))
    refine Outline.stuck active active ?_
    rw [step_live active]
    change afterNative (machine t x a (.child "revert")) "revert" (nested "revert" t) = none
    rw [blocked]
    rfl

theorem refuse (n : Nat) (live : s.isDone = false) :
    Pair d d' R (machine s x a (.eval reject))
      (machine s y (frame n :: b) (.values [.uint 0,.boolean false])) := by
  exact Outline.before ⟨0,.nil _⟩ (choose n (.uint 0) false live) (sameReject live)

end Decompiler.High.Outline.Checked
