import Decompiler.High.Outline.WordLoop

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

private theorem readRefs (i : Nat) (x : Locals) (v : Words) :
    computeList (v.locals i x) (results i false) = some v.values := by
  simp (disch := omega) [computeList,results,refs,readTerms,readTerm,Words.locals,Words.values,
    List.lookup,beq_eq_false_iff_ne.mpr]

private theorem resultTuple {d : Document} {s : State} (live : s.isDone = false)
    (i : Nat) (captured : Bool) (x : Locals) (ks : List Kont) (vs : List Scalar)
    (read : computeList x (results i captured) = some vs) :
    Silent d (machine s x ks (.eval (.tuple (results i captured)))) (machine s x ks (.values vs)) := by
  have ok : admissibleList false (i+8) (results i captured) = true := by
    cases captured <;> simp [results,refs,admissibleList,admissible]
  have args := evaluateList (d := d) false x ks live .tuple [] _ ok
  change Arrives _ _ ((computeList x (results i captured)).map _) at args
  rw [read] at args
  have done : d.step (machine s x ks (.args .tuple (vs.reverse++[]) [])) =
      some (machine s x ks (.values vs),[]) := by
    rw [step_live live,List.append_nil]
    simp only [transition,List.reverse_reverse]
    rfl
  refine (Silent.one ?_).then (Silent.then args (.one done))
  rw [step_live live]; rfl

/-- The transfer skips the pending updates and is consumed by this loop's boundary. -/
private theorem leaveFrame {d : Document} {s : State} (live : s.isDone = false)
    (c : Template) (i : Nat) (x : Locals) (ks : List Kont) (vs : List Scalar)
    (read : computeList x (results i false) = some vs) :
    Silent d (machine s x (frame c i ks) (.eval (.exitLoop (.tuple (results i false)))))
      (machine s x ks (.values vs)) := by
  let stack := frame c i ks
  let boundary := Kont.boundary (.repeatBody (body c i))::ks
  refine (Silent.one ?_).then ((resultTuple live i false x (.leave::stack) vs read).then ?_)
  · rw [step_live live]; rfl
  refine (Silent.one (b := machine s x stack (.transfer (some vs))) ?_).then
    ((Silent.one (b := machine s x boundary (.transfer (some vs))) ?_).then (.one ?_))
    <;> rw [step_live live] <;> rfl

theorem leave {d : Document} {s : State} (live : s.isDone = false)
    (c : Template) (i : Nat) (x : Locals) (a : List Kont) (v : Words) :
    Silent d (machine s (v.locals i x) (frame c i (.pop 3::a))
      (.eval (.exitLoop (.tuple (results i false))))) (machine s x a (.values v.values)) := by
  apply (leaveFrame live c i _ (.pop 3::a) _ (readRefs i x v)).then
  apply Silent.one
  rw [step_live live]; rfl

/-- The false while condition returns unit. Enter the suffix while all
    four current values are still bound, even after zero iterations. -/
theorem leaveLocal {d : Document} {s : State} (live : s.isDone = false)
    (c : Template) (env : Locals) (tail : Expr) (b : List Kont) :
    Silent d (machine s env (.boundary (.repeatBody (localBody c))::afterLoop tail b) (.eval quit))
      (machine s env (.pop 4::b) (.eval tail)) := by
  have now {k control r} (h : transition d (machine s env k control) = some (r,[])) :
      Silent d (machine s env k control) r := .one ((step_live live).trans h)
  apply Silent.then (now rfl)
  apply Silent.then (now rfl)
  apply Silent.then (now rfl)
  exact (now rfl).then (now rfl)

theorem restoreStep {d : Document} {s : State} {x y : Locals} {b : List Kont} {vs : List Scalar}
    (live : s.isDone = false) :
    d.step (machine s x (.restore y::b) (.values vs)) = some (machine s y b (.values vs),[]) := by
  rw [step_live live]; rfl

/-- A standalone copy actually returns the tuple and drops its locals. -/
theorem leaveCaptured {d : Document} {s : State} (live : s.isDone = false)
    (m : ByteArray) (env y : Locals) (b : List Kont) (v : Words) :
    Silent d (machine s (v.captured m env) (.pop 4::.restore y::b) (.eval finalWords))
      (machine s y b (.values (v.values ++ [contents m]))) := by
  apply (resultTuple live 4 true (v.captured m env) (.pop 4::.restore y::b) _ rfl).then
  exact (Silent.one ((step_live live).trans rfl)).then (.one (restoreStep live))

theorem commitResult {d : Document} {s : State} (live : s.isDone = false)
    (i : Nat) (m : ByteArray) (y : Locals) (b : List Kont) (v : Words) :
    Silent d (machine s y (.bind (returned i) (install i)::b) (.values (v.values ++ [contents m])))
      (machine (withMemory s m) y b (.values v.values)) := by
  let tail := (i+7,contents m)::y
  let x := v.locals i tail
  let ks := Kont.pop 4::b
  let next := Kont.next (.tuple (refs i))::ks
  have get : d.step (machine s x (.setBuffer::next) (.eval (.var (i+7)))) =
      some (machine s x (.setBuffer::next) (.values [contents m]),[]) := by
    rw [step_live live]
    change (do let w ← x.lookup (i+7)
               some (machine s x (.setBuffer::next) (.values [w]),[])) = _
    simp (disch := omega) [x,tail,Words.locals,List.lookup,beq_eq_false_iff_ne.mpr]
  have put : d.step (machine s x (.setBuffer::next) (.values [contents m])) =
      some (machine (withMemory s m) x next (.values [.unit]),[]) := by
    rw [step_live live]
    change some (machine (withMemory s ⟨m.data.toList.toArray⟩) x next (.values [.unit]),[]) = _
    simp
  refine (Silent.one (b := machine s x ks (.eval (install i))) ?_).then ?_
  · rw [step_live live]; rfl
  refine (Silent.one (b := machine s x next (.eval (.setBuffer (.var (i+7))))) ?_).then ?_
  · rw [step_live live]; rfl
  refine (Silent.one ?_).then ((Silent.one get).then ((Silent.one put).then ?_))
  · rw [step_live live]; rfl
  have active : (withMemory s m).isDone = false := live
  refine (Silent.one ?_).then ((resultTuple active i false x ks _ (readRefs i tail v)).then (.one ?_))
    <;> rw [step_live active] <;> rfl

end Decompiler.High.Outline.WordLoop
