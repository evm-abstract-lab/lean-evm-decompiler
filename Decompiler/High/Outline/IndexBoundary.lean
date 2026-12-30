import Decompiler.High.Outline.IndexLoop

namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {s : State} {d : Document}

private theorem tupleValues (live : s.isDone = false) {x : Locals} {ks : List Kont}
    {limit : Nat} {es : List Expr} {vs : List Scalar}
    (ok : simpleList limit es = true) (read : computeList x es = some vs) :
    Silent d (machine s x ks (.eval (.tuple es))) (machine s x ks (.values vs)) := by
  have args := evaluateList (d := d) false x ks live .tuple [] es ok
  change Arrives _ _ ((computeList x es).map _) at args
  rw [read] at args
  refine (Silent.one ?_).then (Silent.then args (.one ?_))
  · rw [step_live live]; rfl
  · rw [step_live live]
    simp only [transition,List.append_nil,List.reverse_reverse]
    rfl

theorem enterOld (live : s.isDone = false) (i : Nat) (seed : UInt256) (e : Expr)
    (x : Locals) (a : List Kont) :
    Silent d (machine s x a (.eval (first i seed e)))
      (machine s (localWord i (.uint seed) x) (.pop 1::a) (.runLoop (.repeatBody (old i e)))) := by
  let loop := Expr.loop [.number] (old i e)
  let ks := Kont.bind [some i] loop::a
  have bind : d.step (machine s x ks (.values [.uint seed])) =
      some (machine s (localWord i (.uint seed) x) (.pop 1::a) (.eval loop),[]) :=
    letStep live (.uint seed)
  refine (Silent.one (b := machine s x ks (.eval (.literal (.uint seed)))) ?_).then
    ((Silent.one ?_).then ((Silent.one bind).then (.one ?_)))
    <;> rw [step_live live] <;> rfl

theorem enterNew (withIndex : Bool) (live : s.isDone = false) (k : Nat) (seed : UInt256)
    (condition body : Expr) (y : Locals) (b : List Kont) (m : ByteArray) (bound : y.lookup 0 = some (contents m)) :
    Silent d (machine s y b (.eval (second k seed condition body withIndex)))
      (machine s (locals k (.uint seed) m y) (afterLoop k withIndex b)
        (.runLoop (.repeatBody (iteration condition body)))) := by
  let loop := Expr.seq (.whileDo condition body) (finish k withIndex)
  let ks := Kont.bind [some (k+1),some k] loop::b
  have read : computeList y [.var 0,.literal (.uint seed)] = some [contents m,.uint seed] := by
    simp [computeList,readTerms,readTerm,bound]
  refine (Silent.one ?_).then ((tupleValues (ks := ks) (limit := 1) live rfl read).then ?_)
  · rw [step_live live]; rfl
  let env := locals k (.uint seed) m y
  refine (Silent.one (b := machine s env (.pop 2::b) (.eval loop)) ?_).then ?_
  · rw [step_live live]; rfl
  refine (Silent.one (b := machine s env (afterLoop k withIndex b) (.eval (.whileDo condition body))) ?_).then
    (.one ?_) <;> rw [step_live live] <;> rfl

/-- Read the result while the loop locals are in scope. The transfer skips
    the pending update and the boundary delivers the values to the pop. -/
private theorem leaveFrame (live : s.isDone = false) {x : Locals} {ks : List Kont}
    {ids : List (Option Nat)} {next body result : Expr} {n : Nat} {vs : List Scalar}
    (read : ∀ a, Silent d (machine s x a (.eval result)) (machine s x a (.values vs))) :
    Silent d (machine s x (.bind ids next::.boundary (.repeatBody body)::.pop n::ks)
      (.eval (.exitLoop result))) (machine s (x.drop n) ks (.values vs)) := by
  let boundary := Kont.boundary (.repeatBody body)::.pop n::ks
  let frame := Kont.bind ids next::boundary
  refine (Silent.one ?_).then ((read (.leave::frame)).then ?_)
  · rw [step_live live]; rfl
  refine (Silent.one (b := machine s x frame (.transfer (some vs))) ?_).then
    ((Silent.one (b := machine s x boundary (.transfer (some vs))) ?_).then
      ((Silent.one (b := machine s x (.pop n::ks) (.values vs)) ?_).then (.one ?_)))
    <;> rw [step_live live] <;> rfl

theorem leaveOld (live : s.isDone = false) (i : Nat) (e : Expr) (x : Locals)
    (a : List Kont) (v : Scalar) :
    Silent d (machine s (localWord i v x) (oldFrame i e (.pop 1::a)) (.eval (stop i)))
      (machine s x a (.values [v])) := by
  apply leaveFrame live
  intro ks
  apply Silent.one
  rw [step_live live]
  change (do let w ← (localWord i v x).lookup i
             some (machine s (localWord i v x) ks (.values [w]),[])) = _
  simp [localWord]

/-- A false while test delivers unit. Read the caller-visible results
    from the two live slots before popping the mutable scope. -/
theorem leaveNew (withIndex : Bool) (live : s.isDone = false) (k : Nat) (body : Expr) (y : Locals)
    (b : List Kont) (v : Scalar) (m : ByteArray) :
    Silent d (machine s (locals k v m y) (.boundary (.repeatBody body)::afterLoop k withIndex b) (.eval quit))
      (machine s y b (.values (returned withIndex v m))) := by
  let env := locals k v m y
  let out := returned withIndex v m
  have read : Silent d (machine s env (.pop 2::b) (.eval (finish k withIndex)))
      (machine s env (.pop 2::b) (.values out)) := by
    cases withIndex
    · apply Silent.one
      rw [step_live live]
      change (do let w ← env.lookup (k+1)
                 some (machine s env (.pop 2::b) (.values [w]),[])) = _
      simp [env,locals,out,returned]
    · apply tupleValues (limit := k+2) live
      · simp [simpleList,admissibleList,admissible]
      · simp (disch := omega) [computeList,readTerms,readTerm,env,locals,out,returned,
          List.lookup,beq_eq_false_iff_ne.mpr]
  have now {a c r} (h : transition d (machine s env a c) = some (r,[])) :
      Silent d (machine s env a c) r := .one ((step_live live).trans h)
  apply Silent.then (now rfl)
  apply Silent.then (now rfl)
  apply Silent.then (now rfl)
  apply Silent.then (now rfl)
  exact (now rfl).then (read.then (now rfl))

end Decompiler.High.Outline.IndexLoop
