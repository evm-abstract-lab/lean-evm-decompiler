import Decompiler.High.Flow.IndexCases
import Decompiler.High.Flow.ReadBytes
import Decompiler.High.Flow.Transfers
import Decompiler.High.Flow.Faults
import Decompiler.Proof.Segments

/-! A bounded, two-byte dispatch table. The table index is computed by
    ordinary scalar operations and the table is part of the code image.
    The read still sees the original high 30 bytes of the buffer. -/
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

private theorem low_bytes (prefixBytes suffix : ByteArray) (size : suffix.size = 2) :
    Data.Bytes.bytesToBigEndianNat (prefixBytes ++ suffix) % 65536 =
      Data.Bytes.bytesToBigEndianNat suffix % 65536 := by
  have shape : ∃ a b, suffix.data.toList = [a,b] := by
    have length : suffix.data.toList.length = 2 := by simpa using size
    generalize suffix.data.toList = xs at length ⊢
    rcases xs with _|⟨a,_|⟨b,_|⟨c,rest⟩⟩⟩ <;> simp_all
  obtain ⟨a,b,bytes⟩ := shape
  simp only [Data.Bytes.bytesToBigEndianNat,list_eq,ByteArray.data_append,Array.toList_append,
    bytes,List.foldl_append,List.foldl_cons,List.foldl_nil]
  omega

/-- Only the two bytes of the selected entry are known. Any other loaded
    value lies beyond the code image and must still take the bad jump. -/
private theorem only_target {src : ByteArray} (small : src.size ≤ 65536) (offset : UInt256)
    (old : ByteArray) (addr : UInt256)
    (load : addr = MachineState.readWord (MachineState.writeBytes old (entry src offset) 30) 0)
    (ok : Decode.isValidJumpDest src addr.toNat = true) : addr = target src offset := by
  have size : (entry src offset).size = 2 := read_size _ _ _
  let m := MachineState.writeBytes old (entry src offset) 30
  have low : MachineState.readPadded m 30 2 = entry src offset := by
    unfold m
    rw [inside_slice _ _ _ _ _ (by decide) (by omega)]
    apply bytes_ext (by simp [size])
    intro i h
    rw [read_size] at h
    rw [read_byte _ _ _ _ h, Nat.sub_self,Nat.zero_add]
  have bound := Nat.lt_of_lt_of_le (legal_in_code ok) small
  have same : addr.toNat = (target src offset).toNat := by
    rw [← Nat.mod_eq_of_lt bound]
    change addr.toNat % 65536 = (Data.Bytes.bytesToBigEndianNat (entry src offset) % 65536) % UInt256.size
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 65536))
      (by decide : 65536 < UInt256.size))]
    rw [load]
    change Data.Bytes.bytesToBigEndianNat (MachineState.readPadded m 0 (30+2)) % UInt256.size % 65536 = _
    rw [Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ UInt256.size),split_slice,Nat.zero_add,low]
    exact low_bytes _ _ size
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
    have paid : pay s cost words = t := if_pos enough
    rw [if_pos enough,observeLive (live.raw _ _)] at step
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
  · have failed : pay s cost words = fault s := if_neg enough
    rw [if_neg enough] at step
    rw [failed] at high
    exact Open.join ⟨0,Steps.one step⟩ ⟨0,Steps.one high⟩ (Open.done (r.raw _ _).faultDone r.faultDone)

/-- Limit splitting to a small table of two-byte offsets. This lookahead
    only selects a plan. The producer proves every intervening instruction. -/
def candidate (src : ByteArray) (pc : Nat) : Bool := Id.run do
  unless src.size ≤ 65536 && src[pc+1]? == some 0x60 && src[pc+2]? == some 1 &&
    src[pc+3]? == some 0x1b do return false
  let some (.Push _,some (_,width)) := DecompilerBase.Formal.decode src (pc+4) | return false
  let add := pc+5+width
  return src[add]? == some 1 && src[add+1]? == some 0x60 && src[add+2]? == some 30 &&
    src[add+3]? == some 0x39 && src[add+4]? == some 0x5f && src[add+5]? == some 0x51 &&
    src[add+6]? == some 0x56

def Matches (src : ByteArray) (pc : UInt256) :=
  src.size ≤ 65536 ∧ Valid src (pc+1) (.Push ⟨0⟩) (some (0,0)) ∧
    Valid src (pc+1+1) .MLOAD none ∧ Valid src (pc+1+1+1) .JUMP none

instance (src pc) : Decidable (Matches src pc) := by unfold Matches; infer_instance

private def assign (offset : UInt256) : Expr :=
  Bytes.put (.literal 30) (Bytes.slice (.apply "evm.code" [] []) (.literal offset) (.literal 2))

private def fee : Fee := .memory 3 (.const 30) (.const 2) 3

private theorem ready_write {src s} (r : Ready src s) (value : ByteArray) :
    Ready src {s with memory := value} := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

def lift {src pc} {rest : List Arg} {port} (offset : UInt256)
    (site : Valid src pc .CODECOPY none) (shape : Matches src pc)
    (room : rest.length + 1 ≤ 1024)
    (yes : Region src (pc+1+1+1) (.literal (target src offset)::rest) port) :
    Region src pc (.literal 30::.literal offset::.literal 2::rest) port where
  body := .seq (.meter [fee] (assign offset)) (.meter [.fixed 2] (loadBody (target src offset) yes.body))
  closes := by
    intro doc s env ks vs r vals sc inside
    rw [arguments_cons,arguments_cons,arguments_cons] at vals
    cases kept : arguments env rest <;> simp [kept,Arg.word] at vals
    rename_i ws
    subst vs
    have cap : ws.length+1 ≤ 1024 := argLength kept ▸ room
    let cost := 3 + MachineState.memExpansionDelta s.activeWords.toNat 30 2 + Gas.copyWordCost 2
    let words := MachineState.activeWordsAfter s.activeWords.toNat 30 2
    let t := Bytes.paidRead s cost words
    let mem := MachineState.writeBytes s.memory (entry src offset) 30
    let out := {t with memory := mem}
    let lo := raw s pc (30::offset::2::ws)
    let after := Expr.meter [.fixed 2] (loadBody (target src offset) yes.body)
    let k := Kont.next after
    have fits := Bytes.bound s.activeWords.toNat 30 2 s.activeWords.val.isLt
    change MachineState.activeWordsAfter s.activeWords.toNat 30 2 < UInt256.size at fits
    have price : Fee.quote env s.activeWords.toNat fee = some (cost,words) := by
      simp [fee,Fee.quote,Operand.resolve,cost,words,guard,fits]
      rfl
    have enter : doc.step (machine s env ks (.eval (.seq (.meter [fee] (assign offset)) after))) =
        some (machine s env (k::ks) (.eval (.meter [fee] (assign offset))),[]) := liveStep r rfl
    have high := Bytes.charged (d := doc) (ks := k::ks) (e := assign offset) r price
    have reached : Osaka.next lo =
        if cost ≤ s.gasAvailable then raw out (pc+1) ws else fault lo :=
      (instruction r site (vs := 30::offset::2::ws) (by change ws.length+1+1+1+0 ≤ 1024+3; omega)).trans
        (Transfers.codeStep r pc 30 offset 2 ws)
    have step := lowStep r reached
    have quiet : ∀ u v, operationEvents .CODECOPY u v = [] := fun _ _ => rfl
    rw [instructionEvents r site,quiet,List.nil_append] at step
    by_cases enough : cost ≤ s.gasAvailable
    · have live : Ready src t := Bytes.paidReady r cost words
      have done : Ready src out := ready_write live mem
      have paid : pay s cost words = t := if_pos enough
      rw [if_pos enough,observeLive (done.raw _ _)] at step
      rw [paid,observeLive live] at high
      have source := Bytes.code (d := doc) (env := env) live
      rw [live.code] at source
      have write := Bytes.put_eval (ks := k::ks) live
        (show Arg.word env (.literal 30) = some 30 from rfl)
        (Bytes.slice_eval live source (show Arg.word env (.literal offset) = some offset from rfl)
          (show Arg.word env (.literal 2) = some 2 from rfl))
      have resume : doc.step (machine out env (k::ks) (.values [.unit])) =
          some (machine out env ks (.eval after),[]) := liveStep done rfl
      refine Open.join ⟨0,Steps.one step⟩ (scopes enter (scopes high
        (scopes (afterFee live) (write.finish ⟨0,Steps.one resume⟩)))) ?_
      refine ZeroBranch.advance done shape.2.1 cap (fun _ _ => rfl) (pc+1+1) (0::ws)
        (fun _ => rfl) ⟨0,.nil _⟩ ?_
      exact readThenJump shape.1 shape.2.2.1 shape.2.2.2 room yes (done.deduct 2) kept s.memory rfl sc inside
    · have failed : pay s cost words = fault s := if_neg enough
      rw [if_neg enough] at step
      rw [failed] at high
      exact Open.join ⟨0,Steps.one step⟩ (scopes enter ⟨0,Steps.one high⟩)
        (Open.done (r.raw _ _).faultDone r.faultDone)

end Decompiler.High.Flow.CodeTable
