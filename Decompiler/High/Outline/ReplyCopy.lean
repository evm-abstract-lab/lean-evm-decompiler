import Decompiler.High.Outline.ReplyRun

namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Simplify Flow DecompilerBase.Structured

open private Forwarded.reply Forwarded.variableValue Forwarded.argument Forwarded.prepare
  from Decompiler.High.Outline.Forwarded
open private Simplify.calculate from Decompiler.High.Simplify.Terms

/-- Save the image and destination in the overlay continuation, then
    collect the strict slice arguments from the supplied reply and count. -/
theorem copyArguments {d : Document} {s : State} {x : Locals} {ks : List Kont}
    {u v : EvmLang.High.Expr} {i j : Nat} {image data dst count : Scalar}
    (live : s.isDone = false) (mem : Bytes.Eval d s x u image) (addr : x.lookup i = some dst)
    (read : Bytes.Eval d s x v data) (sz : x.lookup j = some count) :
    Silent d (machine s x ks (.eval (copy u v i j)))
      (machine s x (.collect (.prim "overlay" []) [dst,image] []::ks)
        (.args (.prim "slice" []) [count,.uint 0,data] [])) := by
  let op := Target.prim "overlay" []
  apply (silentStep live rfl).then
  apply (Forwarded.argument live op _ _ mem).then
  apply (Forwarded.argument live op _ _ (Forwarded.variableValue live addr)).then
  apply (silentStep live rfl).then
  exact Forwarded.prepare live read sz

/-- Both copies use the same strict slice and overlay. Only the source
    installs the image here. The helper returns it as a byte value. -/
theorem copyImage {s : State} {x y : Locals} {dst count : UInt256} {i j : Nat}
    (a : x.lookup i = some (.uint dst)) (b : x.lookup j = some (.uint count))
    (addr : y.lookup 9 = some (.uint dst)) (sz : y.lookup 8 = some (.uint count))
    (reply : y.lookup 2 = some (contents s.returnData)) (base : y.lookup 7 = some (contents s.memory)) :
    Together s x y (.setBuffer (copy .buffer dataRead i j))
      (copy (.var 7) (.var 2) 9 8) (Image (fun _ => True)) := by
  intro d d' buf pc ks ls R live top after
  have active : (held s buf pc).isDone = false := live
  have both {left right : List Kont} (op : String) (args : List Scalar)
      (kind : unaryOutput op [] = true)
      (next : ∀ w, Pair d d' R (machine s x left (.values [w]))
        (machine (held s buf pc) y right (.values [w]))) :
      Pair d d' R (machine s x left (.args (.prim op []) args.reverse []))
        (machine (held s buf pc) y right (.args (.prim op []) args.reverse [])) := by
    have lo := Simplify.calculate (d := d) (env := x) (ks := left) live kind args
    cases result : oneValue op [] args with
    | none =>
      rw [result] at lo
      obtain ⟨_,path,running,bad⟩ := lo
      exact before path ⟨0,.nil _⟩ (stuck running active bad)
    | some w =>
      have hi := Simplify.calculate (d := d') (env := y) (ks := right) active kind args
      rw [result] at lo hi
      exact before lo hi (next w)
  have mem : Bytes.Eval d s x .buffer (contents s.memory) := fun _ => silentStep live rfl
  apply before (silentStep live rfl) ⟨0,.nil _⟩
  apply before (copyArguments live mem a (Forwarded.reply live top) b)
    (copyArguments active (Forwarded.variableValue active base) addr
      (Forwarded.variableValue active reply) sz)
  apply both "slice" [contents s.returnData,.uint 0,.uint count] rfl
  intro part
  apply before (silentStep live rfl) (silentStep active rfl)
  apply both "overlay" [contents s.memory,.uint dst,part] rfl
  intro value
  cases value <;> try exact stuck live active (by rw [step_live live]; rfl)
  case bytes bs =>
    let t := withMemory s ⟨bs.toArray⟩
    exact before (silentStep live rfl) ⟨0,.nil _⟩
      (after (t := t) live top ⟨rfl,by simp [t,withMemory,contents],trivial⟩)

end Decompiler.High.Outline.ReplyBuffer
