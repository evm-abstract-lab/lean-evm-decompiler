import Decompiler.High.Track.Params
import Decompiler.High.Track.Agreement

/-!
The CALL kernel only consumes the requested input bytes. Its pricing,
account access, immediate failures, call mode and launched request are
unchanged when the rest of the suspended buffer changes.
-/
namespace Decompiler.High.Track.Transfer
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Erase
open private Decompiler.High.Flow.kernel Decompiler.High.Flow.Message.request from Decompiler.High.Flow.Message

def mapResult {α β : Type} (f : α → β) : Except ExecutionException α → Except ExecutionException β
  | .ok x => .ok (f x)
  | .error e => .error e

private theorem chain {α β : Type} {a : α → α} {b : β → β}
    {left right : Except ExecutionException α}
    {next other : α → Except ExecutionException β}
    (same : right = mapResult a left)
    (more : ∀ z, other (a z) = mapResult b (next z)) :
    (right >>= other) = mapResult b (left >>= next) := by
  rw [same]
  cases left with
  | error => rfl
  | ok z => exact more z

private abbrev replace (m : ByteArray) (w : IR.World) : IR.World := {w with memory := m}

private theorem charge (w : IR.World) (m : ByteArray) (fee : Nat) :
    (replace m w).charge fee = mapResult (replace m) (w.charge fee) := by
  unfold IR.World.charge
  split <;> rfl

private theorem touch (w : IR.World) (m : ByteArray) (i n o k) :
    (replace m w).touchTwo i n o k = mapResult (replace m) (w.touchTwo i n o k) := by
  unfold IR.World.touchTwo IR.World.expandTo
  exact chain (charge w m _) (fun _ => rfl)

def swap (m : ByteArray) : IR.SystemResult → IR.SystemResult
  | .bind w v => .bind (replace m w) v
  | .invoke w req => .invoke (replace m w) req
  | .halt w h keep => .halt (replace m w) h keep

private theorem branch {m : ByteArray} {p : Prop} [Decidable p]
    {a b c d : Except ExecutionException IR.SystemResult}
    (yes : a = mapResult (swap m) b) (no : c = mapResult (swap m) d) :
    (if p then a else c) = mapResult (swap m) (if p then b else d) := by
  split <;> assumption

private theorem invoke (kind : CallKind) (before paid : IR.World) (g t v i n o k : UInt256) (m : ByteArray)
    (equal : MachineState.readPadded paid.memory i.toNat n.toNat = MachineState.readPadded m i.toNat n.toNat) :
    IR.invokeCall kind (replace m before) (replace m paid) g t v i n o k =
      mapResult (swap m) (IR.invokeCall kind before paid g t v i n o k) := by
  unfold IR.invokeCall
  dsimp only
  refine branch ?_ ?_
  · rfl
  refine chain (touch paid m i n o k) ?_
  intro mem
  refine chain (charge mem m _) ?_
  intro w
  refine chain (charge w m _) ?_
  intro child
  simp only [replace,← equal]
  exact branch rfl rfl

abbrev kernel := Decompiler.High.Flow.kernel

theorem kernel_memory (k : Message) (a : Params) (s : State) (m : ByteArray)
    (equal : MachineState.readPadded s.memory a.i.toNat a.n.toNat = MachineState.readPadded m a.i.toNat a.n.toNat) :
    kernel k (changeMemory s m) (a.words k) = mapResult (swap m) (kernel k s (a.words k)) := by
  unfold kernel Decompiler.High.Flow.kernel
  dsimp only
  by_cases ok : Gas.baseCost .Osaka k.op ≤ s.gasAvailable
  · simp only [dite_eq_left (show Gas.baseCost .Osaka k.op ≤ (changeMemory s m).gasAvailable from ok)]
    let paid := (s.consumeGas _ ok).toSharedState
    cases k with
    | call => exact invoke .Call s.toSharedState paid a.gas a.target a.amount a.i a.n a.o a.size m equal
    | callcode => exact invoke .CallCode s.toSharedState paid a.gas a.target a.amount a.i a.n a.o a.size m equal
    | staticCall => exact invoke .StaticCall s.toSharedState paid a.gas a.target 0 a.i a.n a.o a.size m equal
    | delegate => exact invoke .DelegateCall s.toSharedState paid a.gas a.target 0 a.i a.n a.o a.size m equal
  · simp only [dite_eq_right (show ¬ Gas.baseCost .Osaka k.op ≤ (changeMemory s m).gasAvailable from ok)]
    rfl

private theorem payload (s : State) (m : ByteArray) (p n : UInt256) (off : Nat)
    (pos : s.stack[off]? = some p) (size : s.stack[off+1]? = some n)
    (h : MachineState.readPadded s.memory p.toNat n.toNat = MachineState.readPadded m p.toNat n.toNat) :
    payloadAt (changeMemory s m) off = payloadAt s off := by
  have same : (fun i => if i < n.toNat then m[p.toNat+i]?.getD 0 else 0) =
      (fun i => if i < n.toNat then s.memory[p.toNat+i]?.getD 0 else 0) := by
    funext i
    split
    next hi => rw [← Proof.Memory.read_byte _ _ _ _ hi,← Proof.Memory.read_byte _ _ _ _ hi,h]
    rfl
  simp [payloadAt,pos,size,same]

theorem events (k : Message) (a : Params) (s : State) (m : ByteArray) (t u : State)
    (input : MachineState.readPadded s.memory a.i.toNat a.n.toNat = MachineState.readPadded m a.i.toNat a.n.toNat)
    (halt : u.halt = t.halt) (depth : u.callStack.length = t.callStack.length)
    (world : snapshot u = snapshot t) (env : u.executionEnv = t.executionEnv) (gas : u.gasAvailable = t.gasAvailable) :
    operationEvents k.op (raw (changeMemory s m) s.pc (a.words k)) u =
      operationEvents k.op (raw s s.pc (a.words k)) t := by
  let numArg := decide (k.system = .CALL ∨ k.system = .CALLCODE)
  let site := if decide (k.system = .CREATE ∨ k.system = .CREATE2) then 1 else if numArg then 3 else 2
  let prior := raw s s.pc (a.words k)
  have pos : prior.stack[site]? = some a.i := by cases k <;> rfl
  have size : prior.stack[site+1]? = some a.n := by cases k <;> rfl
  have equal := payload prior m a.i a.n site pos size input
  rw [Decompiler.High.Flow.Message.request,Decompiler.High.Flow.Message.request]
  change callHistory (changeMemory prior m) u k.system prior.callStack.length _ =
    callHistory prior t k.system prior.callStack.length _
  unfold callHistory
  dsimp only
  rw [depth,halt,world,env,gas]
  dsimp only [site,numArg] at equal
  rw [equal]

end Decompiler.High.Track.Transfer
