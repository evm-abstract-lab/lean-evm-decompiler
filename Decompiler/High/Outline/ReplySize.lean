import Batteries.Tactic.OpenPrivate
import Decompiler.High.Outline.Forwarded

/-!
The first RETURNDATASIZE supplies the reply length. A later use of that
word still pays for the read at the original checkpoint, even when the
helper holds a different memory buffer and program counter.
-/
namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

open private Forwarded.readSize Forwarded.executeSize from Decompiler.High.Outline.Forwarded
open private paid from Decompiler.High.Outline.Payments

def held (s : State) (buf : ByteArray) (pc : UInt256) := raw {s with memory := buf} pc []

def size := Expr.apply "evm.returndatasize" [] []

variable {d d' : Document} {s : State} {buf : ByteArray} {pc : UInt256}
    {x y : Locals} {a b : List Kont} {e : Expr} {R : Machine → Machine → Prop}

private theorem enter (live : s.isDone = false) :
    Silent d (machine s x a (.eval size)) (machine s x a Forwarded.readSize) := by
  apply Silent.one
  rw [step_live live]
  rfl

private def readState (s : State) := (deduct s 2).replaceStackAndIncrPC []

private theorem faultDone (top : s.callStack = []) : (fault s).isDone = true := by
  simp [fault,State.isDone,State.isHalted,State.isRunning,top]

/-- The native read stages an empty stack, pushes the length, then collects it.
    Its base price reduces to two for an arbitrary fork. -/
private theorem readStep (live : s.isDone = false) (top : s.callStack = []) :
    d.step (machine s x a Forwarded.readSize) =
      if 2 ≤ s.gasAvailable then
        some (machine (readState s) x a (.values [.uint (UInt256.ofNat s.returnData.size)]),[])
      else
        some (machine (fault {s with stack := []}) x a (.values []),observeExit (fault s)) := by
  have running : s.halt = .Running := by
    cases h : s.halt <;> simp_all [State.isDone,State.isHalted,State.isRunning]
  let input := {s with stack := []}
  let op := Operation.RETURNDATASIZE
  let n := UInt256.ofNat s.returnData.size
  let t := (deduct input 2).replaceStackAndIncrPC [n]
  have result : native "evm.returndatasize" [] s =
      collect op (applyOperation op input) (observeExit (applyOperation op input)) := by
    cases s; simp only at top running; subst_vars; rfl
  have price : Gas.baseCost input.fork op = 2 := rfl
  have execution : applyOperation op input = if 2 ≤ s.gasAvailable then t else fault input := by
    change applyOperation op input = if 2 ≤ input.gasAvailable then t else fault input
    simp only [applyOperation,price]
    split <;> rfl
  have returned (u : State) (vs es) (here : u.callStack = []) :
      afterNative (machine s x a Forwarded.readSize) "evm.returndatasize" (some (u,vs,es)) =
        some (machine u x a (.values vs),es) := by
    simp [afterNative,here,machine]
  rw [Forwarded.executeSize live,result,execution]
  split
  · have active : t.isRunning = true := by
      change s.isRunning = true
      simp [State.isRunning,running]
    have stack : t.callStack = [] := top
    have quiet : observeExit t = [] := by simp [observeExit,show t.isDone = false from live]
    have got : collect op t [] = some ({t with stack := []},[.uint n],[]) := by
      unfold collect
      simp only [stack,List.isEmpty_nil,active,Bool.true_and,ite_true]
      rfl
    rw [quiet,got]
    exact returned _ _ _ stack
  · have stack : (fault input).callStack = [] := top
    have stopped : (fault input).isRunning = false := rfl
    have bad : collect op (fault input) (observeExit (fault input)) =
        some (fault input,[],observeExit (fault input)) := by simp [collect,stack,stopped]
    rw [bad]
    exact returned _ _ _ stack

/-- The helper retains its own PC and buffer. Paying a fixed fee leaves
    the active memory word count unchanged. -/
private theorem heldCharge :
    charge y (held s buf pc) (.fixed 2) =
      some (held (if 2 ≤ s.gasAvailable then readState s else fault s) buf pc) := by
  have words : UInt256.ofNat s.activeWords.toNat = s.activeWords := by
    simp [UInt256.ofNat,UInt256.toNat]
  change some (pay (held s buf pc) 2 s.activeWords.toNat) = _
  rw [pay,show (held s buf pc).gasAvailable = s.gasAvailable from rfl,words]
  split <;> rfl

/-- Pay exactly when the source repeats the read. An unaffordable charge
    exits both machines before the replacement expression can run. -/
theorem paidSize (live : s.isDone = false) (top : s.callStack = [])
    (next : ∀ {t : State}, t.isDone = false → t.callStack = [] → t.memory = s.memory →
      t.returnData = s.returnData → Pair d d' R
        (machine t x a (.values [.uint (UInt256.ofNat s.returnData.size)]))
        (machine (held t buf pc) y b (.eval e))) :
    Pair d d' R (machine s x a (.eval size))
      (machine (held s buf pc) y b (.eval (.meter [.fixed 2] e))) := by
  apply before (enter live) ⟨0,.nil _⟩
  have lo := readStep (d := d) (x := x) (a := a) live top
  have hi := paid (d := d') (a := b) (fees := []) (src := e)
    (show (held s buf pc).isDone = false from live) (heldCharge (y := y))
  by_cases enough : 2 ≤ s.gasAvailable
  · have active : (held (readState s) buf pc).isDone = false := live
    rw [ite_eq_left enough] at lo hi
    rw [show observeExit (held (readState s) buf pc) = [] by simp [observeExit,active]] at hi
    have resume : d'.step (machine (held (readState s) buf pc) y b (.eval (.meter [] e))) =
        some (machine (held (readState s) buf pc) y b (.eval e),[]) := by rw [step_live active]; rfl
    exact before (.one lo) ((Silent.one hi).then (.one resume)) (next (t := readState s) live top rfl rfl)
  · rw [ite_eq_right enough] at lo hi
    exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit lo hi (faultDone top) (faultDone top)⟩

/-- Both machines capture the actual reply length on the first read.
    A nested frame fails the native guard on the source side. -/
theorem firstSize (live : s.isDone = false)
    (next : ∀ {t : State}, t.isDone = false → t.callStack = [] → t.stack = [] →
      Pair d d' R (machine t x a (.values [.uint (UInt256.ofNat t.returnData.size)]))
        (machine t y b (.values [.uint (UInt256.ofNat t.returnData.size)]))) :
    Pair d d' R (machine s x a (.eval size)) (machine s y b (.eval size)) := by
  apply before (enter live) (enter live)
  cases top : s.callStack with
  | cons frame rest =>
    refine stuck live live ?_
    have bad : native "evm.returndatasize" [] s = none := by
      cases s; simp only at top; subst_vars; rfl
    rw [Forwarded.executeSize live,bad]
    rfl
  | nil =>
    have lo := readStep (d := d) (x := x) (a := a) live top
    have hi := readStep (d := d') (x := y) (a := b) live top
    by_cases enough : 2 ≤ s.gasAvailable
    · rw [ite_eq_left enough] at lo hi
      exact before (.one lo) (.one hi) (next (t := readState s) live top rfl)
    · rw [ite_eq_right enough] at lo hi
      exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit lo hi (faultDone top) (faultDone top)⟩

end Decompiler.High.Outline.ReplyBuffer
