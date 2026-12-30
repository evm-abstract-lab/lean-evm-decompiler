import Decompiler.High.Outline.WordAdvance

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {d d' : Document} {s : State} {m : ByteArray} {x y : Locals}
  {rel : Machine → Machine → Prop} {a b : List Kont}

private def bumped (c : Template) (i : Nat) :=
  Kont.next (.meter (c.advance.map Fee.fixed) (.tuple (advance c i)))

private theorem put (live : s.isDone = false) (c : Template) (i : Nat)
    (v : Words) (w : Scalar) (bytes : Octets) :
    Silent d (machine s ((i+6,w)::v.locals i x)
        (.setBuffer::bumped c i::.pop 1::a) (.values [.bytes bytes]))
      (machine (withMemory s ⟨bytes.toArray⟩) ((i+6,w)::v.locals i x) (.pop 1::a)
        (.eval (.meter (c.advance.map Fee.fixed) (.tuple (advance c i))))) := by
  refine (Silent.one (b := machine (withMemory s ⟨bytes.toArray⟩) ((i+6,w)::v.locals i x)
    (bumped c i::.pop 1::a) (.values [.unit])) ?_).then (.one ?_)
  · rw [step_live live]; rfl
  · rw [step_live (show (withMemory s ⟨bytes.toArray⟩).isDone = false from live)]; rfl

private theorem setLocal (live : s.isDone = false) (c : Template) (v : Words)
    (w : Scalar) (bytes : Octets) :
    Silent d' (machine s ((10,w)::v.captured m y)
        (.assign 11::.next (advanceLocal c 4)::.pop 1::b) (.values [.bytes bytes]))
      (machine s ((10,w)::v.captured ⟨bytes.toArray⟩ y) (.pop 1::b)
        (.eval (advanceLocal c 4))) := by
  have same : contents ⟨bytes.toArray⟩ = .bytes bytes := by simp [contents]
  unfold Words.captured
  rw [same]
  refine (Silent.one (b := machine s ((10,w)::v.locals 4 ((11,.bytes bytes)::y))
    (.next (advanceLocal c 4)::.pop 1::b) (.values [.unit])) ?_).then (.one ?_)
  all_goals rw [step_live live]; rfl

private theorem runWrite (live : s.isDone = false) (c : Template) (i : Nat) (v : Words) (w : Scalar)
    (test : oneValue "<" [] [v.size,.uint 32] = some (.boolean false))
    (after : ∀ (t : State), t.isDone = false → ∀ (buf : ByteArray) (u : Words),
      remaining u.size < remaining v.size →
      Pair d d' rel (machine (withMemory t buf) (v.locals i x) a (.values u.values))
        (machine t (u.captured buf y) b (.values [.unit]))) :
    Pair d d' rel
      (machine (withMemory s m) ((i+6,w)::v.locals i x) (.pop 1::a) (.eval (write c i false)))
      (machine s ((10,w)::v.captured m y) (.pop 1::b) (.eval (write c 4 true))) := by
  let xs := (i+6,w)::v.locals i x
  let ys := (10,w)::v.captured m y
  let left := bumped c i::.pop 1::a
  let right := Kont.next (advanceLocal c 4)::.pop 1::b
  have l : d.step (machine (withMemory s m) xs (.pop 1::a) (.eval (write c i false))) =
      some (machine (withMemory s m) xs left (.eval (.meter (access c.store (i+1)) (commit i false))),[]) := by
    rw [step_live (show (withMemory s m).isDone = false from live)]; rfl
  have r : d'.step (machine s ys (.pop 1::b) (.eval (write c 4 true))) =
      some (machine s ys right (.eval (.meter (access c.store 5) (commit 4 true))),[]) := by
    rw [step_live live]; rfl
  apply before (.one l) (.one r)
  have addr : xs.lookup (i+1) = some v.dst := by simp [xs,Words.locals,List.lookup,indices]
  apply payAccess live c.store addr (show ys.lookup 5 = some v.dst from rfl)
  intro t active
  have h : (withMemory t m).isDone = false := active
  have u : d.step (machine (withMemory t m) xs left (.eval (commit i false))) =
      some (machine (withMemory t m) xs (.setBuffer::left) (.eval (store i false)),[]) := by rw [step_live h]; rfl
  have z : d'.step (machine t ys right (.eval (commit 4 true))) =
      some (machine t ys (.assign 11::right) (.eval (store 4 true)),[]) := by rw [step_live active]; rfl
  apply before (.one u) (.one z)
  have ok : admissible true (i+7) (store i false) = true := by
    simp [admissible,admissibleList,store,image,show unaryOutput "overlay" [] = true from rfl,
      show unaryOutput "pack_bytes" [.uint 256] = true from rfl]
  apply runValue active ok (show simple 12 (store 4 true) = true from rfl)
  · simp [store,image,readTerm,readTerms,compute,xs,ys,Words.captured,Words.locals,List.lookup,indices]
  intro value eq
  clear eq
  cases value <;> try exact stuck h active (by rw [step_live h]; rfl)
  case bytes bs =>
    apply before (put h c i v w bs) (setLocal active c v w bs)
    exact runAdvance active c i v w test (fun t h => after t h ⟨bs.toArray⟩)

/-- Load before writing, even for two overlapping or identical windows.
    Both cursors are charged against the same active word count. -/
theorem runCopy (live : s.isDone = false) (c : Template) (i : Nat) (v : Words)
    (test : oneValue "<" [] [v.size,.uint 32] = some (.boolean false))
    (after : ∀ (t : State), t.isDone = false → ∀ (buf : ByteArray) (u : Words),
      remaining u.size < remaining v.size →
      Pair d d' rel (machine (withMemory t buf) (v.locals i x) a (.values u.values))
        (machine t (u.captured buf y) b (.values [.unit]))) :
    Pair d d' rel
      (machine (withMemory s m) (v.locals i x) a (.eval (copy c i false)))
      (machine s (v.captured m y) b (.eval (copy c 4 true))) := by
  let xs := v.locals i x
  let ys := v.captured m y
  let left := Kont.bind [some (i+6)] (write c i false)::a
  let right := Kont.bind [some 10] (write c 4 true)::b
  have l : d.step (machine (withMemory s m) xs a (.eval (copy c i false))) =
      some (machine (withMemory s m) xs left (.eval (.meter (access c.load i) (load i false))),[]) := by
    rw [step_live (show (withMemory s m).isDone = false from live)]; rfl
  have r : d'.step (machine s ys b (.eval (copy c 4 true))) =
      some (machine s ys right (.eval (.meter (access c.load 4) (load 4 true))),[]) := by
    rw [step_live live]; rfl
  apply before (.one l) (.one r)
  have addr : xs.lookup i = some v.src := by simp [xs,Words.locals]
  apply payAccess live c.load addr (show ys.lookup 4 = some v.src from rfl)
  intro t active
  have ok : admissible true (i+1) (load i false) = true := by
    simp [admissible,admissibleList,load,image,width,show unaryOutput "unpack_bytes" [.uint 256] = true from rfl,
      show unaryOutput "slice_zero_padded" [] = true from rfl]
  apply runValue active ok (show simple 12 (load 4 true) = true from rfl)
  · simp [load,width,image,readTerm,readTerms,compute,xs,ys,Words.captured,Words.locals,List.lookup]
  intro w _
  exact before (.one (letStep (show (withMemory t m).isDone = false from active) w))
    (.one (letStep active w)) (runWrite active c i v w test after)

end Decompiler.High.Outline.WordLoop
