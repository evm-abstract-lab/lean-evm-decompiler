import Decompiler.High.Flow.PackedRead
import Decompiler.High.Flow.Candidates

/-!
Forward a child result to RETURN or REVERT. The low frame really copies
the bytes, the high expression consumes the checked slice. Preserve the
two separate size charges and the original strict copy and exit fees.
-/
namespace Decompiler.High.Flow.Reply
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)
open Proof.Memory

/-- The second zero is either an immediate or a duplicate of the first. -/
structure Second (src : ByteArray) (pc : UInt256) where
  op : Operation
  imm : DecompilerBase.Formal.Imm
  site : Valid src pc op imm
  next : UInt256
  quiet : ∀ x y, operationEvents op x y = []
  room : ∀ n, n+1 ≤ 1024 → n+op.pushArity ≤ 1024+op.popArity
  paid : ∀ s vs, ∀ h : Gas.baseCost .Osaka op ≤ s.gasAvailable,
    callOperation op (raw s pc (0::vs)) ((raw s pc (0::vs)).consumeGas _ h) imm =
      .ok (raw (deduct s (Gas.baseCost .Osaka op)) next (0::0::vs))

private def second? (src : ByteArray) (pc : UInt256) : Option (Second src pc) := do
  if site : Valid src pc (.Dup ⟨0⟩) none then
    return ⟨_,_,site,pc+1,fun _ _ => rfl,
      fun n h => by change n+2 ≤ 1024+1; omega,fun _ _ _ => rfl⟩
  let z ← pushZero? src pc
  return ⟨_,_,z.site,pc+UInt256.ofNat z.width,fun _ _ => rfl,
    fun _ h => h,fun s vs => paidPush z.op z.imm 0 z.width z.encoding s pc (0::vs)⟩

structure Plan (src : ByteArray) (pc : UInt256) where
  zero : PushStep src (pc+1) 0
  another : Second src (pc+1+UInt256.ofNat zero.width)
  copy : Valid src another.next .RETURNDATACOPY none
  reload : Valid src (another.next+1) .RETURNDATASIZE none
  start : PushStep src (another.next+1+1) 0
  exit : Exit
  stop : Valid src (another.next+1+1+UInt256.ofNat start.width) exit.op none

def recognize (src : ByteArray) (pc : UInt256) : Option (Plan src pc) := do
  let zero ← pushZero? src (pc+1)
  let another ← second? src (pc+1+UInt256.ofNat zero.width)
  if copy : Valid src another.next .RETURNDATACOPY none then
    if reload : Valid src (another.next+1) .RETURNDATASIZE none then
      let start ← pushZero? src (another.next+1+1)
      let done := another.next+1+1+UInt256.ofNat start.width
      if ok : Valid src done .REVERT none then return ⟨zero,another,copy,reload,start,.reverted,ok⟩
      else if ok : Valid src done .RETURN none then return ⟨zero,another,copy,reload,start,.returned,ok⟩
  none

def Plan.rows {src pc} (p : Plan src pc) : List DecompilerBase.Formal.Row :=
  [sourceRow src (pc+1) (.Push p.zero.op),
   sourceRow src (pc+1+UInt256.ofNat p.zero.width) p.another.op,
   sourceRow src p.another.next .RETURNDATACOPY,
   sourceRow src (p.another.next+1) .RETURNDATASIZE,
   sourceRow src (p.another.next+1+1) (.Push p.start.op)]

def Plan.last {src pc} (p : Plan src pc) :=
  sourceRow src (p.another.next+1+1+UInt256.ofNat p.start.width) p.exit.op

private def bytes (len : Arg) :=
  Bytes.strictSlice (.apply "evm.returndata" [] []) (.literal 0) len

private def ending (exit : Exit) (len : Arg) :=
  Expr.meter [.memory 0 (.const 0) (Bytes.operand len) 0] (.apply exit.bytesName [] [bytes len])

private def body {src pc} (p : Plan src pc) (len : Arg) :=
  meterFirst (.fixed p.zero.cost) <|
  meterFirst (.fixed (Gas.baseCost .Osaka p.another.op)) <|
  meterFirst (.returnRange 3 (.const 0) (.const 0) (Bytes.operand len) 3) <|
  meterFirst (.fixed 2) <| meterFirst (.fixed p.start.cost) (ending p.exit len)

private theorem written (data old : ByteArray) (n : Nat) :
    let part := MachineState.readPadded data 0 n
    MachineState.readPadded (MachineState.writeBytes old part 0) 0 n = part := by
  dsimp only
  rw [inside_slice _ _ _ _ _ (by decide) (by simp)]
  apply bytes_ext (by simp)
  intro i h
  rw [read_size] at h
  rw [read_byte _ _ _ _ h]
  simp

private theorem reloadPaid (s : State) (pc n : UInt256) (vs : List UInt256)
    (same : UInt256.ofNat s.returnData.size = n) (h : 2 ≤ s.gasAvailable) :
    callOperation .RETURNDATASIZE (raw s pc vs) ((raw s pc vs).consumeGas 2 h) none =
      .ok (raw (deduct s 2) (pc+1) (n::vs)) := by
  subst n
  rfl

private theorem deliver {src pc s port d env ks len n mem}
    (p : Plan src pc) (rest : List Arg) (vs : List UInt256)
    (room : rest.length+3 ≤ 1024) (vals : arguments env rest = some vs)
    (r : Ready src s) (size : Arg.word env len = some n)
    (fits : n.toNat ≤ s.returnData.size) (sc : Scope src port d)
    (current : mem = MachineState.writeBytes s.memory (MachineState.readPadded s.returnData 0 n.toNat) 0) :
    Open d sc.cut (raw {s with memory := mem} (p.another.next+1+1+UInt256.ofNat p.start.width) (0::n::vs))
      (machine s env ks (.eval (ending p.exit len))) := by
  have full : arguments env (.literal 0::len::rest) = some (0::n::vs) := by
    rw [arguments_cons,arguments_cons,size,vals]; rfl
  apply Immutable.finish p.exit (.literal 0) len rest p.stop
    (by cases p.exit <;> change rest.length+1+1+0 ≤ 1024+2 <;> omega)
    r full sc (bytes len)
  intro next offset width live _ returnEq address amount
  have addr : offset = 0 := (Option.some.inj address).symm
  have widthEq := Option.some.inj (amount.symm.trans size)
  subst offset width
  change next.returnData = s.returnData at returnEq
  change Bytes.Eval d next env (bytes len) (Bytes.snapshot (MachineState.readPadded mem 0 n.toNat))
  rw [current]
  rw [written,← returnEq]
  apply Bytes.strictSlice_eval live (Bytes.returndata live)
    (show Arg.word env (.literal 0) = some 0 from rfl) size
  change 0+n.toNat ≤ next.returnData.size
  rw [returnEq,Nat.zero_add]
  exact fits

private theorem pushZero {src pc port d s env ks} (p : PushStep src pc 0)
    (mem : ByteArray) (vs : List UInt256) (room : vs.length+1 ≤ 1024)
    (r : Ready src s) (sc : Scope src port d) (body : Expr)
    (resume : Open d sc.cut (raw {deduct s p.cost with memory := mem} (pc+UInt256.ofNat p.width) (0::vs))
      (machine (deduct s p.cost) env ks (.eval body))) :
    Open d sc.cut (raw {s with memory := mem} pc vs)
      (machine s env ks (.eval (meterFirst (.fixed p.cost) body))) := by
  apply enterWireAt (next := pc+UInt256.ofNat p.width) (vs := vs) p.site room
    (fun _ _ => rfl) mem r sc body
  intro gas
  exact ⟨0::vs,paidPush p.op p.imm 0 p.width p.encoding {s with memory := mem} pc vs gas,resume⟩

private theorem reload {src pc port d s env ks n}
    (site : Valid src pc .RETURNDATASIZE none)
    (mem : ByteArray) (vs : List UInt256) (room : vs.length+1 ≤ 1024)
    (r : Ready src s) (same : UInt256.ofNat s.returnData.size = n) (sc : Scope src port d) (body : Expr)
    (resume : Open d sc.cut (raw {deduct s 2 with memory := mem} (pc+1) (n::vs))
      (machine (deduct s 2) env ks (.eval body))) :
    Open d sc.cut (raw {s with memory := mem} pc vs)
      (machine s env ks (.eval (meterFirst (.fixed 2) body))) := by
  apply enterWireAt (next := pc+1) (vs := vs) site room (fun _ _ => rfl) mem r sc body
  intro paid
  exact ⟨n::vs,reloadPaid {s with memory := mem} pc n vs same paid,resume⟩

private theorem complete {src pc s port d env ks len n}
    (p : Plan src pc) (rest : List Arg) (vs : List UInt256)
    (room : rest.length+3 ≤ 1024) (vals : arguments env rest = some vs)
    (r : Ready src s) (size : Arg.word env len = some n) (same : UInt256.ofNat s.returnData.size = n)
    (fits : n.toNat ≤ s.returnData.size) (sc : Scope src port d) :
    let part := MachineState.readPadded s.returnData 0 n.toNat
    let out := {s with memory := MachineState.writeBytes s.memory part 0}
    Open d sc.cut (raw out (p.another.next+1) vs) (machine s env ks (.eval
      (meterFirst (.fixed 2) (meterFirst (.fixed p.start.cost) (ending p.exit len))))) := by
  let part := MachineState.readPadded s.returnData 0 n.toNat
  let mem := MachineState.writeBytes s.memory part 0
  have count := argLength vals
  apply reload p.reload mem vs (by omega) r same sc
  apply pushZero p.start mem (n::vs) (by simp only [List.length_cons]; omega) (r.deduct 2) sc
  exact deliver p rest vs room vals ((r.deduct 2).deduct p.start.cost) size fits sc rfl

private theorem again {src pc port d s env ks} (p : Second src pc) (vs : List UInt256)
    (room : vs.length+2 ≤ 1024) (r : Ready src s) (sc : Scope src port d) (body : Expr)
    (resume : let t := deduct s (Gas.baseCost .Osaka p.op)
              Open d sc.cut (raw t p.next (0::0::vs)) (machine t env ks (.eval body))) :
    Open d sc.cut (raw s pc (0::vs))
      (machine s env ks (.eval (meterFirst (.fixed (Gas.baseCost .Osaka p.op)) body))) := by
  apply enterWireAt (next := p.next) (vs := 0::vs) p.site (p.room _ room) p.quiet s.memory r sc body
  intro gas
  exact ⟨0::0::vs,p.paid s vs gas,resume⟩

private theorem forward {src pc s port d env ks len n}
    (p : Plan src pc) (rest : List Arg) (vs : List UInt256)
    (room : rest.length+3 ≤ 1024) (vals : arguments env rest = some vs)
    (r : Ready src s) (size : Arg.word env len = some n) (same : UInt256.ofNat s.returnData.size = n)
    (sc : Scope src port d) :
    Open d sc.cut (raw s (pc+1) (n::vs)) (machine s env ks (.eval (body p len))) := by
  have count := argLength vals
  unfold body
  apply pushZero p.zero s.memory (n::vs) (by simp only [List.length_cons]; omega) r sc
  apply again p.another (n::vs) (by simp only [List.length_cons]; omega) (r.deduct p.zero.cost) sc
  apply Transfers.returnCopy vs p.copy (by omega)
    ((r.deduct p.zero.cost).deduct (Gas.baseCost .Osaka p.another.op)) size sc
  intro next live reply fits
  have exactSize : UInt256.ofNat next.returnData.size = n := by rw [reply]; exact same
  exact complete p rest vs room vals live size exactSize fits sc

/-- Certify the entire terminal suffix with one binding. Neither the
    strict window nor the second size read assumes a bound on ByteArray. -/
def lift {src pc port} (p : Plan src pc) (site : Valid src pc .RETURNDATASIZE none)
    (rest : List Arg) (room : rest.length+3 ≤ 1024) (n : Nat) (free : Fresh n rest) :
    Region src pc rest port :=
  Immutable.Suffix.region (Packed.sampleWith .returndatasize site rest
    (by change rest.length+1 ≤ 1024+0; omega) n free
    (by simp [Fresh,Immutable.Image.live]) (Nat.zero_le n) (body p (.local n)) (by
      intro q d s env ks vs mem r vals held sampled sc _
      cases held
      change Arg.word env (.local n) = some (UInt256.ofNat s.returnData.size) at sampled
      change arguments env (.local n::rest) = some vs at vals
      rw [arguments_cons,sampled] at vals
      cases remain : arguments env rest with
      | none => simp [remain] at vals
      | some ws =>
        have eq : UInt256.ofNat s.returnData.size :: ws = vs := by simpa [remain] using vals
        subst vs
        exact forward p rest ws room remain r sampled rfl sc))

end Decompiler.High.Flow.Reply
