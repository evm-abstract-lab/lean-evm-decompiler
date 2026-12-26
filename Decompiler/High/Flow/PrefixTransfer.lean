import Decompiler.High.Flow.Routes

/-!
A dispatching body writes just the registers required by its successor
set. All right-hand sides are bound before the parallel copy. The rest
of the surrounding register bank survives the update literally.
-/
namespace Decompiler.High.Flow.Routes.Window
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured Loops

variable {g : Group}

private def untouched (w : Window g) := List.range' (w.width+1) (g.width-w.width)

private theorem divide (w : Window g) {xs : List UInt256} (len : w.layout.names.length = xs.length)
    (ys : List UInt256) :
    locals g.layout.names (xs++ys) = locals w.layout.names xs ++ locals w.untouched ys := by
  have names : g.layout.names = w.layout.names ++ w.untouched := by
    change List.range' 0 (g.width+1) = List.range' 0 (w.width+1) ++ List.range' (w.width+1) (g.width-w.width)
    have le := w.fits
    rw [show g.width+1 = w.width+1 + (g.width-w.width) by omega, ← List.range'_append_1,Nat.zero_add]
  have size : w.layout.names.length = (xs.map Scalar.uint).length := by rw [List.length_map,len]
  rw [names,locals,List.map_append,List.zip_append size]
  rfl

theorem preserveTail {d src s} (w : Window g) (program : Expr) (ready : Ready src s)
    (env : Locals) (ks : List Kont) (old next : List UInt256)
    (oldSize : g.layout.names.length = old.length) (nextSize : w.layout.names.length = next.length) :
    Silent d (machine s (locals g.layout.names old++env)
        (w.latch::.boundary (.repeatBody program)::ks) (.values (yielded next)))
      (machine s (locals g.layout.names (next++old.drop (w.width+1))++env)
        ks (.runLoop (.repeatBody program))) := by
  have size : w.layout.names.length = (old.take (w.width+1)).length := by
    have le := w.fits
    rw [Group.length] at oldSize
    rw [length,List.length_take]
    omega
  have oldLayout := w.divide size (old.drop (w.width+1))
  rw [List.take_append_drop] at oldLayout
  rw [oldLayout,w.divide nextSize,List.append_assoc,List.append_assoc]
  apply install w.layout program ready _ _ _ _ size nextSize
  intro empty
  have bad := w.length
  rw [empty] at bad
  contradiction

end Decompiler.High.Flow.Routes.Window
