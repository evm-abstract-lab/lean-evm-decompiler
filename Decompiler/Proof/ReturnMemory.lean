import Decompiler.Proof.Registers
import Decompiler.IR.Activation
import Decompiler.Memory.ByteImageFacts

namespace Decompiler.Proof.Memory
open EvmSemantics EVM Decompiler.IR

private theorem restored (a : Activation) (p : Optimized.ReturnPoint) (outer : List Optimized.ReturnPoint)
    (parent : SuspendedMemory) (older : List SuspendedMemory) (same : parent.image = p.memory)
    (flag : UInt256) (out : ByteArray) (refund : Nat) (accounts : AccountMap) (sub : Substate) :
    (a.restore p outer parent older flag out refund accounts sub).erase =
      a.erase.restore p outer flag out refund accounts sub := by
  let bytes := out.extract 0 (min out.size p.size)
  have prefix_ : MachineState.readPadded out 0 (min out.size p.size) = bytes := by
    unfold MachineState.readPadded
    simp [bytes,Nat.min_eq_right (Nat.min_le_left out.size p.size)]
    exact ByteArray.append_empty
  have slice : (parent.registers.define p.offset (.view out 0 (min out.size p.size)) parent.site).bytes =
      State.writeReturn p.memory out p.offset p.size := by
    rw [MemoryRegisters.define_bytes,parent.correct,same]
    simp only [Fragment.bytes,prefix_]
    unfold State.writeReturn
    change MachineState.writeBytes p.memory bytes p.offset = if bytes.size = 0 then _ else _
    split
    · rename_i h; simp [MachineState.writeBytes,h]
    · rfl
  simp only [Activation.restore,Activation.erase,Optimized.Runtime.restore,Optimized.Runtime.restoreBytes,Optimized.Runtime.withBytes,
    Optimized.Runtime.follow]
  rw [slice]

/-- The analysis call-image transfer describes the actual caller activation
    after resumption. The frozen source is the complete `out` buffer supplied
    by `resumeWith`; the physical write is clipped to the suspended capacity.
    The snapshot premise names this dynamic visit and is not discharged by
    equality of source PCs or by the analysis worklist reaching closure. -/
theorem returned_image (a : Activation) (p : Optimized.ReturnPoint) (outer : List Optimized.ReturnPoint)
    (parent : SuspendedMemory) (older : List SuspendedMemory) (same : parent.image = p.memory)
    (flag : UInt256) (out : ByteArray) (refund : Nat) (accounts : AccountMap) (sub : Substate)
    {image next : MemoryBytes.ByteImage.Image} {env : MemoryBytes.Environment} {site : Nat}
    {start capacity : Expr} {offset width : UInt256}
    (holds : image.Holds env p.memory)
    (hp : start.eval env.words = some offset) (hn : capacity.eval env.words = some width)
    (offsetEq : offset.toNat = p.offset) (widthEq : width.toNat = p.size)
    (snapshot : env.sources .returndata site = out)
    (selected : MemoryBytes.ByteImage.returned image site start capacity = some next) :
    next.Holds env (a.restore p outer parent older flag out refund accounts sub).memory.bytes := by
  have exactMemory := congrArg (fun r : Optimized.Runtime => r.world.memory)
    (restored a p outer parent older same flag out refund accounts sub)
  change (a.restore p outer parent older flag out refund accounts sub).memory.bytes =
    State.writeReturn p.memory out p.offset p.size at exactMemory
  rw [exactMemory]
  simpa only [offsetEq,widthEq] using
    MemoryBytes.ByteImage.returned_holds holds hp hn snapshot selected

/-- A result binding is created after the call completes, even when no byte
    is copied into caller memory. This is the same full buffer exposed by
    RETURNDATASIZE/RETURNDATACOPY in the resumed activation. -/
theorem returned_snapshot (a : Activation) (p : Optimized.ReturnPoint)
    (outer : List Optimized.ReturnPoint) (parent : SuspendedMemory) (older : List SuspendedMemory)
    (flag : UInt256) (out : ByteArray) (refund : Nat) (accounts : AccountMap) (sub : Substate) :
    (a.restore p outer parent older flag out refund accounts sub).world.returnData = out := rfl

private theorem map_resume {α β : Type} (r : Optimized.Runtime) (p : Optimized.ReturnPoint) (idle : α)
    (k : UInt256 → ByteArray → Nat → AccountMap → Substate → α) (f : α → β) :
    f (r.resumeWith p idle k) = r.resumeWith p (f idle) (fun flag out g accounts sub => f (k flag out g accounts sub)) := by
  unfold Optimized.Runtime.resumeWith
  dsimp only [Id.run,pure]
  cases r.halt <;> repeat' first | rfl | split

private theorem resume_eq (a : Activation) (p : Optimized.ReturnPoint) (outer : List Optimized.ReturnPoint)
    (parent : SuspendedMemory) (older : List SuspendedMemory) (same : parent.image = p.memory) :
    (a.resume p outer parent older).erase = a.erase.resume p outer := by
  unfold Activation.resume Optimized.Runtime.resume
  rw [map_resume a.shell p a (a.restore p outer parent older) Activation.erase]
  have k : (fun flag out g accounts sub => (a.restore p outer parent older flag out g accounts sub).erase) =
      a.erase.restore p outer := by
    funext flag out g accounts sub
    exact restored _ _ _ _ _ same _ _ _ _ _
  rw [k]
  rfl

theorem resume_sound (a next : Activation) (got : a.resume? = some next) : next.erase = a.erase.step := by
  by_cases live : a.shell.running = true
  · simp [Activation.resume?,live] at got
  have halted := Bool.eq_false_iff.mpr live
  cases frames : a.callers with
  | nil => simp [Activation.resume?,halted,frames] at got
  | cons p rest =>
    cases saved : a.saved with
    | nil => simp [Activation.resume?,halted,frames,saved] at got
    | cons parent older =>
      by_cases same : parent.image = p.memory
      · simp [Activation.resume?,halted,frames,saved,same] at got
        obtain rfl := got
        rw [resume_eq _ _ _ _ _ same]
        have hr : a.erase.running = false := halted
        have hc : a.erase.callers = p :: rest := frames
        simp [Optimized.Runtime.step,Optimized.Runtime.rawStep,Optimized.Runtime.pad,hr,hc]
      · simp [Activation.resume?,halted,frames,saved,same] at got

end Decompiler.Proof.Memory
