import Decompiler.High.Flow.IndexCases
import Decompiler.High.Flow.ReadBytes
import Decompiler.High.Flow.Transfers
import Decompiler.High.Flow.Faults
import Decompiler.Proof.Segments

/-! Two-byte dispatch tables in the code image. A partial write preserves
    the other bytes of the buffer. Right-aligned entries need a check on
    the high bytes. A right shift can discard an unknown suffix exactly. -/
namespace Decompiler.High.Flow.CodeTable
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)
open Proof.Memory

private def entry (src : ByteArray) (offset : UInt256) :=
  MachineState.readPadded src offset.toNat 2

def target (src : ByteArray) (offset : UInt256) :=
  UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (entry src offset) % 65536)

private theorem legal_in_code {src : ByteArray} {pc : Nat} (ok : Decode.isValidJumpDest src pc = true) :
    pc < src.size := by
  suffices ∀ n pos, Decode.validJumpDestFrom src pc pos n = true → pc < src.size from this _ _ ok
  intro n
  induction n with
  | zero => intro _ h; contradiction
  | succ n ih =>
    intro pos h
    rw [Decode.validJumpDestFrom] at h
    split at h
    · subst pos; split at h <;> first | assumption | contradiction
    · split at h
      · contradiction
      · exact ih _ h

private def accumulate (n : Nat) (b : UInt8) := n * 256 + b.toNat

private theorem carry (xs : List UInt8) (a b : Nat) :
    xs.foldl accumulate (a+b) = xs.foldl accumulate b + a * 256^xs.length := by
  induction xs generalizing a b with
  | nil => simp [Nat.add_comm]
  | cons x xs ih =>
    have step : accumulate (a+b) x = a*256 + accumulate b x := by
      simp [accumulate,Nat.add_mul,Nat.add_assoc]
    rw [List.foldl_cons,step,ih,List.foldl_cons,List.length_cons,Nat.pow_succ',
      Nat.mul_assoc]

private theorem decode_append (front suffix : ByteArray) :
    Data.Bytes.bytesToBigEndianNat (front ++ suffix) =
      Data.Bytes.bytesToBigEndianNat suffix + Data.Bytes.bytesToBigEndianNat front * 256^suffix.size := by
  simp only [Data.Bytes.bytesToBigEndianNat,list_eq,ByteArray.data_append,Array.toList_append,
    List.foldl_append]
  have fold := carry suffix.data.toList (front.data.toList.foldl accumulate 0) 0
  rw [Nat.add_zero,Array.length_toList] at fold
  exact fold

private theorem low_bytes (front suffix : ByteArray) :
    Data.Bytes.bytesToBigEndianNat (front ++ suffix) % 2^(8*suffix.size) =
      Data.Bytes.bytesToBigEndianNat suffix % 2^(8*suffix.size) := by
  rw [decode_append,Nat.pow_mul,show 2^8 = 256 from rfl,Nat.add_mul_mod_self_right]

private theorem decode_lt (xs : List UInt8) : xs.foldl accumulate 0 < 256^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have fold := carry xs x.toNat 0
    rw [Nat.add_zero] at fold
    rw [List.foldl_cons,show accumulate 0 x = x.toNat by simp [accumulate],fold,List.length_cons,Nat.pow_succ']
    have bound := Nat.mul_le_mul_right (256^xs.length) x.toNat_lt
    rw [Nat.succ_mul] at bound
    omega

/-- The quotient of a word by the radix of its suffix depends only on
    the prefix, including when the read is padded or the suffix is dirty. -/
theorem read_prefix (mem : ByteArray) (dst n k : Nat) (width : n+k = 32) :
    (MachineState.readWord mem dst).toNat / 2^(8*k) =
      Data.Bytes.bytesToBigEndianNat (MachineState.readPadded mem dst n) % 2^(8*n) := by
  have size : UInt256.size = 2^(8*k) * 2^(8*n) := by
    rw [← Nat.pow_add,show 8*k+8*n = 256 by omega]; rfl
  have small : Data.Bytes.bytesToBigEndianNat (MachineState.readPadded mem (dst+n) k) < 256^k := by
    rw [Data.Bytes.bytesToBigEndianNat,list_eq]
    have bound := decode_lt (MachineState.readPadded mem (dst+n) k).data.toList
    rw [Array.length_toList,ByteArray.size_data,read_size] at bound
    exact bound
  change Data.Bytes.bytesToBigEndianNat (MachineState.readPadded mem dst 32) % UInt256.size / _ = _
  rw [size,Nat.mod_mul_right_div_self,← width,split_slice,decode_append,read_size,
    Nat.pow_mul,show 2^8 = 256 from rfl,Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt small,Nat.zero_add]

theorem read_written (old bytes : ByteArray) (dst : Nat) :
    MachineState.readPadded (MachineState.writeBytes old bytes dst) dst bytes.size = bytes := by
  rw [inside_slice _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)]
  apply bytes_ext (by simp)
  intro i h
  rw [read_size] at h
  rw [read_byte _ _ _ _ h,Nat.sub_self,Nat.zero_add]

/-- A right-aligned write determines the low bits of the loaded word
    for every previous buffer. Nothing requires the preceding bytes to be zero. -/
theorem read_suffix (old bytes : ByteArray) (dst : Nat) (aligned : dst + bytes.size = 32) :
    (MachineState.readWord (MachineState.writeBytes old bytes dst) 0).toNat % 2^(8*bytes.size) =
      Data.Bytes.bytesToBigEndianNat bytes % 2^(8*bytes.size) := by
  have divides : 2^(8*bytes.size) ∣ UInt256.size := Nat.pow_dvd_pow 2 (show 8*bytes.size ≤ 256 by omega)
  change Data.Bytes.bytesToBigEndianNat (MachineState.readPadded _ 0 32) % UInt256.size % _ = _
  rw [Nat.mod_mod_of_dvd _ divides,← aligned,split_slice,Nat.zero_add,read_written,low_bytes]

/-- Only the two bytes of the selected entry are known. Any other loaded
    value lies beyond the code image and must still take the bad jump. -/
private theorem only_target {src : ByteArray} (small : src.size ≤ 65536) (offset : UInt256)
    (old : ByteArray) (addr : UInt256)
    (load : addr = MachineState.readWord (MachineState.writeBytes old (entry src offset) 30) 0)
    (ok : Decode.isValidJumpDest src addr.toNat = true) : addr = target src offset := by
  have size : (entry src offset).size = 2 := read_size _ _ _
  have bound := Nat.lt_of_lt_of_le (legal_in_code ok) small
  have same : addr.toNat = (target src offset).toNat := by
    rw [← Nat.mod_eq_of_lt bound]
    change addr.toNat % 65536 = (Data.Bytes.bytesToBigEndianNat (entry src offset) % 65536) % UInt256.size
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 65536))
      (by decide : 65536 < UInt256.size))]
    rw [load]
    have low := read_suffix old (entry src offset) 30 (by omega)
    rw [size] at low
    exact low
  exact congrArg UInt256.mk (Fin.ext same)

private def bad : Expr := .apply "evm.bad_jump" [] []

private def loadBody (addr : UInt256) (yes : Expr) : Expr :=
  let word := Bytes.unpackWord (Bytes.slice .buffer (.literal 0) (.literal 32))
  .meter [.memory 3 (.const 0) (.const 32) 0] (.branch (IndexCases.test word addr) yes bad)

private theorem readThenJump {src pc} {rest : List Arg} {port offset}
    (small : ByteArray.size src ≤ 65536)
    (readSite : Valid src pc .MLOAD none)
    (jumpSite : Valid src (pc+1) .JUMP none)
    (room : rest.length + 1 ≤ 1024)
    (yes : Region src (pc+1) (.literal (target src offset)::rest) port)
    {doc s env ks ws} (r : Ready src s) (kept : arguments env rest = some ws)
    (old : ByteArray) (written : s.memory = MachineState.writeBytes old (entry src offset) 30)
    (sc : Scope src port doc) (inside : sc.valid env ks) :
    Open doc sc.cut (raw s pc (0::ws)) (machine s env ks (.eval (loadBody (target src offset) yes.body))) := by
  let addr := MachineState.readWord s.memory 0
  let cost := 3 + MachineState.memExpansionDelta s.activeWords.toNat 0 32
  let words := MachineState.activeWordsAfter s.activeWords.toNat 0 32
  let t := Bytes.paidRead s cost words
  let word := Bytes.unpackWord (Bytes.slice .buffer (.literal 0) (.literal 32))
  let test := Expr.branch (IndexCases.test word (target src offset)) yes.body bad
  have cap : ws.length+1 ≤ 1024 := argLength kept ▸ room
  have fits := Bytes.bound s.activeWords.toNat 0 32 s.activeWords.val.isLt
  change MachineState.activeWordsAfter s.activeWords.toNat 0 32 < UInt256.size at fits
  have quote : Fee.quote env s.activeWords.toNat (.memory 3 (.const 0) (.const 32) 0) =
      some (cost,words) := by
    simp [Fee.quote,Operand.resolve,cost,words,guard,fits]
  have high := Bytes.charged (d := doc) (ks := ks) (e := test) r quote
  have reached : Osaka.next (raw s pc (0::ws)) =
      if cost ≤ s.gasAvailable then raw t (pc+1) (addr::ws) else fault (raw s pc (0::ws)) :=
    (instruction r readSite (show (0::ws).length + 1 ≤ 1024 + 1 by simpa using cap)).trans
      (Bytes.sourceLoad s pc 0 ws)
  have step := lowStep r reached
  have quiet : ∀ u v, operationEvents .MLOAD u v = [] := fun _ _ => rfl
  rw [instructionEvents r readSite,quiet,List.nil_append] at step
  by_cases enough : cost ≤ s.gasAvailable
  · have live : Ready src t := Bytes.paidReady r cost words
    have paid : pay s cost words = t := ite_eq_left enough
    rw [ite_eq_left enough,observeLive (live.raw _ _)] at step
    rw [paid,observeLive live] at high
    have read := Bytes.load_eval (d := doc) live (show Arg.word env (.literal 0) = some 0 from rfl)
    rw [show t.memory = s.memory from rfl,show (0 : UInt256).toNat = 0 from rfl] at read
    have pick := IndexCases.select (ks := ks) live read (target src offset) yes.body bad
    have next : Open doc sc.cut (raw t (pc+1) (addr::ws))
        (machine t env ks (.eval (if addr = target src offset then yes.body else bad))) := by
      split
      · rename_i eq
        have input : arguments env (.literal (target src offset)::rest) = some (addr::ws) := by
          rw [arguments_cons,kept,eq]; rfl
        exact yes.closes doc t env ks _ live input sc inside
      · rename_i other
        have invalid : Decode.isValidJumpDest src addr.toNat = false :=
          Bool.eq_false_iff.mpr fun h => other (only_target small offset old addr (by unfold addr; rw [written]) h)
        have input : arguments env (.literal addr::rest) = some (addr::ws) := by rw [arguments_cons,kept]; rfl
        exact (Faults.badJump (port := port) (rest := rest) (addr := addr) jumpSite (Nat.le.step room)
          invalid).closes doc t env ks _ live input sc inside
    obtain ⟨k,steps⟩ := pick
    exact Open.join ⟨0,Steps.one step⟩ (scopes high ⟨k,Steps.cons (a := []) (afterFee live) steps⟩) next
  · have failed : pay s cost words = fault s := ite_eq_right enough
    rw [ite_eq_right enough] at step
    rw [failed] at high
    exact Open.join ⟨0,Steps.one step⟩ ⟨0,Steps.one high⟩ (Open.done (r.raw _ _).faultDone r.faultDone)

/-- A zero address can be encoded by PUSH0 or any complete PUSH
    immediate. Width, transfer PCs and price come from that instruction. -/
structure Dispatch (src : ByteArray) (pc : UInt256) where
  small : src.size ≤ 65536
  zero : PushStep src (pc+1) 0
  read : Valid src (pc+1+UInt256.ofNat zero.width) .MLOAD none
  jump : Valid src (pc+1+UInt256.ofNat zero.width+1) .JUMP none

def Dispatch.loadPC {src pc} (d : Dispatch src pc) := pc+1+UInt256.ofNat d.zero.width

def dispatch? (src : ByteArray) (pc : UInt256) : Option (Dispatch src pc) := do
  let zero ← pushZero? src (pc+1)
  let load := pc+1+UInt256.ofNat zero.width
  if ok : src.size ≤ 65536 ∧ Valid src load .MLOAD none ∧ Valid src (load+1) .JUMP none then
    return ⟨ok.1,zero,ok.2.1,ok.2.2⟩
  else none

def lift {src pc} {rest : List Arg} {port} (offset : UInt256)
    (site : Valid src pc .CODECOPY none) (shape : Dispatch src pc)
    (room : rest.length + 1 ≤ 1024)
    (yes : Region src (shape.loadPC+1) (.literal (target src offset)::rest) port) :
    Region src pc (.literal 30::.literal offset::.literal 2::rest) port :=
  Transfers.codeThen 30 offset 2 rest site (by omega)
    (prependFee (.fixed shape.zero.cost) (loadBody (target src offset) yes.body)) (by
      intro doc s env ks ws done kept old written sc inside
      have cap : ws.length+1 ≤ 1024 := argLength kept ▸ room
      refine ZeroBranch.advance done shape.zero.site cap (fun _ _ => rfl) shape.loadPC (0::ws)
        (paidPush _ _ _ _ shape.zero.encoding _ _ _) ⟨0,.nil _⟩ ?_
      exact readThenJump shape.small shape.read shape.jump room yes (done.deduct _) kept old written sc inside)

end Decompiler.High.Flow.CodeTable
