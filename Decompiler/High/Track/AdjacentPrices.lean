import Decompiler.High.Track.Adjacent

namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Track.Erase.beforeWrite from Decompiler.High.Track.Writes

/-- After the first source write, `s.memory` holds its result and `m` is
    the pending buffer on the other side. Match each remaining charge and any terminal
    event across these images before evaluating the grouped write on `m`. -/
private theorem afterFirstWrite {src : ByteArray} {d : Document} {s : State}
    {x : Locals} {a b : List Kont} {f g : Expr} {k : Nat} {gs : List Fee} {P : Rel}
    (r : Ready src s) (m : ByteArray)
    (right : admissible true k f = true) (both : admissible true k g = true)
    (agree : ∀ cs, fetch s.memory x f = some (.bytes cs) →
      ∃ ds, fetch m x g = some (.bytes ds) ∧ P ⟨cs.toArray⟩ ⟨ds.toArray⟩)
    (next : ∀ {t n}, Ready src t → P t.memory n →
      Run d (machine t x a (.values [.unit])) (machine (changeMemory t n) x b (.values [.unit]))) :
    Run d (machine s x a (.eval (.meter gs (.setBuffer f))))
      (machine (changeMemory s m) x b (.eval (.meter gs (.setBuffer g)))) := by
  suffices run : Run d (machine s x a (.eval (.meter gs (.setBuffer f))))
      (machine (changeMemory s m) x b (.eval (.meter (gs ++ []) (.setBuffer g)))) by
    simpa only [List.append_nil] using run
  refine payments (fs := gs) (fun _ _ _ => rfl) r m ?_
  intro t rt mem
  have original := ready rt m
  refine Run.right (b := machine (changeMemory t m) x b (.eval (.setBuffer g)))
    rt.live (.one (liveStep original rfl)) ?_
  refine Decompiler.High.Track.Erase.beforeWrite rt right original.live ?_
  intro cs hit
  rw [mem] at hit
  obtain ⟨ds,read,kept⟩ := agree cs hit
  have result : readTerm (image (changeMemory t m) true) x g = some (.bytes ds) := read
  have eval := evaluateWith (d := d) true x (.setBuffer::b) original.live g both
  rw [result] at eval
  have updated := ready rt ⟨cs.toArray⟩
  refine Run.right (b := machine (changeMemory t m) x (.setBuffer::b) (.eval g))
    updated.live (.one (liveStep original rfl)) ?_
  refine Run.right (b := machine (changeMemory t m) x (.setBuffer::b) (.values [.bytes ds]))
    updated.live eval ?_
  exact Run.right updated.live (.one (liveStep original rfl)) (next updated kept)

/-- Group adjacent buffer assignments while retaining both ordered fee lists. -/
theorem combineWrites {e f g u v : EvmLang.High.Expr} {k : Nat} {fs gs : List Fee}
    {through : Bool} {A B P Q : Rel}
    (left : Simplify.admissible true k e = true)
    (right : Simplify.admissible true k f = true)
    (both : Simplify.admissible true k g = true)
    (effect : Accumulates e f g) (one : Writes A B e) (two : Writes B P f)
    (tail : Keeps P through u v Q) :
    Keeps A through (.seq (.meter fs (.setBuffer e)) (.seq (.meter gs (.setBuffer f)) u))
      (.seq (.meter (fs ++ gs) (.setBuffer g)) v) Q := by
  intro src d s m x a b r pre final resume
  apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
  refine payments (fs := fs) (more := gs) (fun _ _ _ => rfl) r m ?_
  intro t rt mem
  have live := (ready rt m).live
  refine Decompiler.High.Track.Erase.beforeWrite rt left live ?_
  intro bs first
  rw [mem] at first
  obtain ⟨other,write,link⟩ := one pre first
  let z := changeMemory t ⟨bs.toArray⟩
  have rz : Ready src z := ready rt _
  let second := Expr.meter gs (.setBuffer f)
  refine Run.left (a := machine z x a (.eval (.seq second u))) live (.one (liveStep rz rfl)) ?_
  refine Run.left (a := machine z x (.next u::a) (.eval second)) live (.one (liveStep rz rfl)) ?_
  refine afterFirstWrite (P := P) rz m right both ?_ ?_
  · intro cs hit
    obtain ⟨ds,result,complete⟩ := two link hit
    exact ⟨ds,effect write result,complete⟩
  · intro w n active agrees
    exact Run.step (liveStep active rfl) (liveStep (ready active n) rfl)
      (tail active agrees final resume)

end Decompiler.High.Track.Erase
