import Decompiler.High.Track.LoopFrame
import Decompiler.High.Flow.Calls

/-!
An external call can run for an arbitrary number of physical steps. The
private bytes of the caller are suspended in its frame. The two child
executions agree, including nested calls. On resume, each caller receives
the same return data and only its own output window is updated.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Flow.halted_next from Decompiler.High.Flow.Child
open private Decompiler.High.Flow.Message.nestedStep Decompiler.High.Flow.childStep
  Decompiler.High.Flow.keepChild from Decompiler.High.Flow.Calls

private def saved (f : Frame) (m : ByteArray) : Frame := {f with memory := m}

private def Resumed (f : Frame) (m : ByteArray) (t u : State) : Prop :=
  ∃ v out, t.stack = [v] ∧ t.executionEnv = f.executionEnv ∧ t.halt = .Running ∧ t.callStack = [] ∧
    t.memory = State.writeReturn f.memory out f.retOffset f.retSize ∧
    u = changeMemory t (State.writeReturn m out f.retOffset f.retSize)

private theorem resumeWith (c : State) (f : Frame) (m : ByteArray) (flag : UInt256) (out : ByteArray)
    (credit : Nat) (accounts : AccountMap) (sub : Substate) (base : f.stack = []) :
    Resumed f m (c.resumeWith f [] flag out credit accounts sub)
      (c.resumeWith (saved f m) [] flag out credit accounts sub) :=
  ⟨flag,out,congrArg (List.cons flag) base,rfl,rfl,rfl,rfl,rfl⟩

private theorem resumedEvent (c t : State) (f : Frame) (m n : ByteArray)
    (ended : c.isRunning = false) (empty : c.callStack = []) :
    observe (appendFrames c [f]) t =
      observe (appendFrames c [saved f m]) (changeMemory t n) := by
  have parentStack (g : Frame) : (appendFrames c [g]).callStack = [g] := by simp [appendFrames,empty]
  have no (g : Frame) : (appendFrames c [g]).isRunning = false := ended
  simp only [observe,no,Bool.false_eq_true,ite_false,parentStack]
  rfl

private theorem returned (c : State) (f : Frame) (m : ByteArray)
    (ended : c.isRunning = false) (empty : c.callStack = []) (call : f.createAddr = none)
    (base : f.stack = []) :
    Resumed f m (Osaka.next (appendFrames c [f])) (Osaka.next (appendFrames c [saved f m])) := by
  rw [Decompiler.High.Flow.halted_next _ _ ended empty,Decompiler.High.Flow.halted_next _ _ ended empty]
  have kind : (saved f m).createAddr = none := call
  cases h : c.halt with
  | Running => simp [State.isRunning,h] at ended
  | Success | Returned =>
    simp only [State.resumeByHalt,call,kind,h,State.resumeSuccess]
    exact resumeWith c f m _ c.hReturn c.gasAvailable c.accountMap c.substate base
  | Reverted =>
    simp only [State.resumeByHalt,call,kind,h,State.resumeRevert]
    exact resumeWith c f m _ c.hReturn c.gasAvailable f.snapAccountMap f.snapSubstate base
  | Exception =>
    simp only [State.resumeByHalt,call,kind,h,State.resumeException]
    exact resumeWith c f m _ .empty 0 f.snapAccountMap f.snapSubstate base

variable {d : Document} {x : Locals} {a b : List Kont}

private theorem active (k : Message) (c : State) (f : Frame) (live : c.isDone = false) :
    let s := appendFrames c [f]
    let t := appendFrames (Osaka.next c) [f]
    d.step (machine s x a (.child k.name)) = some (machine t x a (.child k.name),observe s t) := by
  dsimp only
  have suspended (z : State) : (appendFrames z [f]).callStack.isEmpty = false := by simp [appendFrames]
  apply Decompiler.High.Flow.childStep (appendedLive c f)
  rw [Decompiler.High.Flow.Message.nestedStep k _ (suspended c),next_append c [f] live,
    Decompiler.High.Flow.keepChild k _ _ (suspended _)]
  simp [afterNative,appendFrames]

private theorem resumeChild (k : Message) (c : State) (f : Frame) (v : UInt256)
    (stack : (Osaka.next (appendFrames c [f])).stack = [v])
    (top : (Osaka.next (appendFrames c [f])).callStack = [])
    (running : (Osaka.next (appendFrames c [f])).halt = .Running) :
    let s := appendFrames c [f]
    let t := Osaka.next s
    d.step (machine s x a (.child k.name)) =
      some (machine {t with stack := []} x a (.values (resultValues t v)),observe s t) := by
  dsimp only
  have suspended : (appendFrames c [f]).callStack.isEmpty = false := by simp [appendFrames]
  apply Decompiler.High.Flow.childStep (appendedLive c f)
  rw [Decompiler.High.Flow.Message.nestedStep k _ suspended,collectFlag k _ v _ stack top running]
  simp [afterNative,top]

theorem suspended {J : Machine → Machine → Prop} (mode : Scoped.Matching d J)
    (k : Message) (f : Frame) (m : ByteArray) (initial : State)
    (call : f.createAddr = none) (base : f.stack = [])
    (resume : ∀ t : State, t.executionEnv = f.executionEnv → t.halt = .Running → t.callStack = [] →
      ∀ out, t.memory = State.writeReturn f.memory out f.retOffset f.retSize →
      ∀ v, J (machine t x a (.values (resultValues t v)))
        (machine (changeMemory t (State.writeReturn m out f.retOffset f.retSize)) x b
          (.values (resultValues t v)))) :
    J (machine (appendFrames initial [f]) x a (.child k.name))
      (machine (appendFrames initial [saved f m]) x b (.child k.name)) := by
  let g := saved f m
  let R := fun l r => ∃ c, l = machine (appendFrames c [f]) x a (.child k.name) ∧
                            r = machine (appendFrames c [g]) x b (.child k.name)
  refine mode.sync R ⟨initial,rfl,rfl⟩ ?_
  rintro _ _ ⟨c,rfl,rfl⟩
  refine ⟨(appendedLive c f).trans (appendedLive c g).symm,?_⟩
  intro t es step
  cases done : c.isDone with
  | false =>
    have left := active (d := d) (x := x) (a := a) k c f done
    have right := active (d := d) (x := x) (a := b) k c g done
    cases Option.some.inj (left.symm.trans step)
    dsimp only at right
    rw [observe_append c (Osaka.next c) g f done] at right
    exact ⟨_,right,.inl ⟨_,rfl,rfl⟩⟩
  | true =>
    have last : c.isRunning = false ∧ c.callStack = [] := by
      simpa [State.isDone,State.isHalted] using done
    obtain ⟨v,out,stack,env,run,top,mem,same⟩ := returned c f m last.1 last.2 call base
    have left := resumeChild (d := d) (x := x) (a := a) k c f v stack top run
    have right := resumeChild (d := d) (x := x) (a := b) k c (saved f m) v
      (by rw [same]; exact stack) (by rw [same]; exact top) (by rw [same]; exact run)
    cases Option.some.inj (left.symm.trans step)
    dsimp only at right
    rw [same,← resumedEvent c _ f m _ last.1 last.2] at right
    generalize Osaka.next (appendFrames c [f]) = t at env run top mem right ⊢
    exact ⟨_,right,.inr (resume {t with stack := []} env run top out mem v)⟩

end Decompiler.High.Track.Erase
