import Decompiler.High.Outline.IndexLoop

namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {d d' : Document} {s : State} {m : ByteArray} {x y : Locals} {a b : List Kont}
    {rel : Machine → Machine → Prop}

/-- Release each private binding while keeping the result for the enclosing loop. -/
private theorem release {z : Locals} {vs : List Scalar} (live : s.isDone = false) (k : Nat) :
    Silent d (machine s z (List.replicate k (.pop 1) ++ a) (.values vs))
      (machine s (z.drop k) a (.values vs)) := by
  induction k generalizing z with
  | zero => exact ⟨0,.nil _⟩
  | succ k ih =>
    have step : d.step (machine s z (List.replicate (k+1) (.pop 1) ++ a) (.values vs)) =
        some (machine s (z.drop 1) (List.replicate k (.pop 1) ++ a) (.values vs),[]) := by
      rw [step_live live,List.replicate_succ]; rfl
    simpa only [List.drop_drop,Nat.one_add] using (Silent.one step).then (ih (z := z.drop 1))

/-- Read the current image only after the scalar computation succeeds. -/
private theorem valueWithImage {ρ : Names} {e : Expr} (v : Value ρ e) (image : ρ.image = true)
    (live : s.isDone = false) (h : Matches ρ x y m)
    (done : ∀ w : Scalar, Pair d d' rel
      (machine (withMemory s m) x a (.values [w])) (machine s y b (.values [w,contents m]))) :
    Pair d d' rel (machine (withMemory s m) x a (.eval e))
      (machine s y b (.eval (.tuple [v.term,.var ρ.current]))) := by
  let buf := Expr.var ρ.current
  let first := Kont.collect .tuple [] [buf]
  have start : d'.step (machine s y b (.eval (.tuple [v.term,buf]))) =
      some (machine s y b (.args .tuple [] [v.term,buf]),[]) := by rw [step_live live]; rfl
  have push : d'.step (machine s y b (.args .tuple [] [v.term,buf])) =
      some (machine s y (first::b) (.eval v.term),[]) := by rw [step_live live]; rfl
  apply before ⟨0,.nil _⟩ ((Silent.one start).then (.one push))
  apply Outline.value live h v
  intro w
  have save : d'.step (machine s y (first::b) (.values [w])) =
      some (machine s y b (.args .tuple [w] [buf]),[]) := by rw [step_live live]; rfl
  have read : Silent d' (machine s y b (.args .tuple [w] [buf]))
      (machine s y b (.args .tuple [contents m,w] [])) := by
    have path := evaluateList (d := d') (limit := ρ.next) false y b live .tuple [w] [.var ρ.current]
      (by simp [admissibleList,admissible,h.bound image])
    rw [readTerms,readTerm,h.buffer image] at path
    exact path
  refine before ⟨0,.nil _⟩ (((Silent.one save).then read).then (.one ?_)) (done w)
  rw [step_live live]; rfl

/-- A store adds a private slot only in the helper. Both environments must
    be restored before the loop consumes the word and the updated image. -/
theorem payload {ρ out : Names} {ls rs : List Line} {fs gs : List Fee} {e : Expr}
    (code : Lowers ρ ls out rs) (prices : Prices out fs gs) (value : Value out e)
    (image : out.image = true) (live : s.isDone = false) (h : Matches ρ x y m)
    (done : ∀ t : State, t.isDone = false → ∀ (w : Scalar) (mem : ByteArray), Pair d d' rel
      (machine (withMemory t mem) x a (.values [w])) (machine t y b (.values [w,contents mem]))) :
    Pair d d' rel (machine (withMemory s m) x a (.eval (block ls (Meters fs e))))
      (machine s y b (.eval (block rs (Meters gs (.tuple [value.term,.var out.current]))))) := by
  apply code.frames live h false (by simp)
  intro t active _ xs z mem restore _ _ matched
  apply prices.run matched.lookup active
  intro u ready _
  apply valueWithImage value image ready matched
  intro w
  apply before (release (s := withMemory u mem) ready xs.length) (release ready rs.length)
  rw [List.drop_left,restore]
  exact done u ready w mem

end Decompiler.High.Outline.IndexLoop
