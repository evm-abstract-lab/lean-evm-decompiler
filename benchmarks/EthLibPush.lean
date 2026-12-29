import Lean.Elab.Command
import Lean.Util.CollectAxioms
import DecompilerBase.Osaka
import EthLib.Execution.Evm.Instructions.StackOnly
import EthLib.Execution.Proofs.Evm.Interpreter
import EthLib.Execution.Evm.Call.MessageCall

/-!
Compare one successful PUSH1 through PUSH32 in an Osaka frame with a
short immediate against EthLib's Fusaka instruction dispatcher. No library
or interpreter definition is changed here.
-/
namespace PushComparison
open EvmSemantics EvmSemantics.EVM
open EthLib.Execution.Evm
open EthLib.Base.ByteOrder (ofBE ofBE_eq_foldl ofBE_lt)

def opcode (n : Fin 33) : UInt8 := UInt8.ofNat (0x5f + n.val)

theorem decode_push : ∀ n : Fin 33, Decode.opcodeOf (opcode n) = some (.Push ⟨n⟩) ∧
    Op.ofByte .fusaka (opcode n) = some (.push n) ∧ Decompiler.pushWidth (opcode n) = n.val := by
  decide +kernel

/-- Compatibility of the two byte array projections used by the engines.
The loop invariant follows the decompiler's Decompiler/Proof/Bytes.lean. -/
private theorem bytes_list (b : ByteArray) : b.toList = b.data.toList := by
  have go (i : Nat) (acc : List UInt8) :
      ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
    fun_induction ByteArray.toList.loop b i acc with
    | case1 i r h ih =>
      rw [ih, List.drop_eq_getElem_cons (l := b.data.toList) (i := i) (by simpa using h)]
      rw [List.reverse_cons]
      simp [ByteArray.get!, getElem!_pos b.data i (by simpa using h : i < b.data.size)]
    | case2 i r h =>
      simp [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt h : b.data.toList.length ≤ i)]
  simpa [ByteArray.toList] using go 0 []

private theorem same_bytes (b : ByteArray) :
    Data.Bytes.bytesToBigEndianNat b = ofBE b.data.toList := by
  rw [Data.Bytes.bytesToBigEndianNat, bytes_list, ofBE_eq_foldl]
  simp only [Nat.mul_comm 256]

private theorem pad_zeros (xs : List UInt8) (k : Nat) :
    ofBE (xs ++ List.replicate k 0) = ofBE xs <<< (8 * k) := by
  have zeros : ofBE (List.replicate k 0) = 0 := by
    rw [ofBE_eq_foldl]
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.foldl_cons]; exact ih
  rw [ofBE_eq_foldl, List.foldl_append, EthLib.Base.ByteOrder.foldl_ofBE,
    zeros, List.length_replicate, Nat.add_zero, ← ofBE_eq_foldl, Nat.shiftLeft_eq,
    Nat.pow_mul, Nat.mul_comm]

/-- EthLib's padded buffer is precisely the prefix the fork decodes
followed by one zero byte for each absent immediate byte. -/
theorem truncated_buffer (code : ByteArray) (start n : Nat)
    (short : code.size - start < n) :
    bufferRead code start n = (code.extract start (start+n)).data.toList ++
      List.replicate (n - (code.size - start)) 0 := by
  have same : (if start < code.size then code.extract start (min (start+n) code.size)
      else ByteArray.empty) = code.extract start (start+n) := by
    split
    · apply ByteArray.ext
      rw [ByteArray.data_extract, ByteArray.data_extract, Array.extract_eq_extract_right]
      change min _ (code.size - start) = min _ (code.size - start)
      omega
    · symm
      exact ByteArray.extract_eq_empty_iff.mpr (by omega)
  have len : (code.extract start (start+n)).size = code.size - start := by
    rw [ByteArray.size_extract]; omega
  simp only [bufferRead, bufferBytes, same, len, ite_eq_right (Nat.ne_of_lt short),
    ByteArray.toList_data_append, Array.toList_replicate]

private theorem fits {xs : List UInt8} (h : xs.length ≤ 32) :
    ofBE xs < UInt256.size := by
  exact Nat.lt_of_lt_of_le (ofBE_lt xs) (Nat.pow_le_pow_right (by decide : 0 < 256) h)

/-- The big-endian integer of just the physical bytes. -/
def raw (code : ByteArray) (pc : Nat) (n : Fin 33) : Nat :=
  Data.Bytes.bytesToBigEndianNat (code.extract (pc + 1) (pc + 1 + n.val))

/-- The mathematical result, moving the physical prefix left by eight bits
for each absent byte. -/
def padded (code : ByteArray) (pc : Nat) (n : Fin 33) : Nat :=
  raw code pc n <<< (8 * (n.val - (code.size - (pc + 1))))

theorem raw_fits (code : ByteArray) (pc : Nat) (n : Fin 33) :
    raw code pc n < UInt256.size := by
  rw [raw, same_bytes]
  apply fits
  rw [Array.length_toList, ByteArray.size_data, ByteArray.size_extract]
  omega

theorem read_padded (code : ByteArray) (pc : Nat) (n : Fin 33)
    (short : code.size - (pc + 1) < n.val) :
    ofBE (bufferRead code (pc + 1) n.val) = padded code pc n := by
  rw [truncated_buffer _ _ _ short, pad_zeros, padded, raw, same_bytes]

theorem padded_fits (code : ByteArray) (pc : Nat) (n : Fin 33)
    (short : code.size - (pc + 1) < n.val) :
    padded code pc n < UInt256.size := by
  rw [← read_padded _ _ _ short]
  apply fits
  rw [truncated_buffer _ _ _ short, List.length_append, List.length_replicate,
    Array.length_toList, ByteArray.size_data, ByteArray.size_extract]
  omega

private theorem word_toNat {x : Nat} (small : x < UInt256.size) :
    (UInt256.ofNat x).toNat = x := Nat.mod_eq_of_lt small

structure ShortPush (s : State) (n : Fin 33) : Prop where
  osaka : s.fork = .Osaka
  running : s.halt = .Running
  bytecode : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig
    s.executionEnv.fork s.executionEnv.codeAddr = false
  inside : s.pc.toNat < s.executionEnv.code.size
  op : s.executionEnv.code[s.pc.toNat]'inside = opcode n
  short : s.executionEnv.code.size - (s.pc.toNat + 1) < n.val
  room : s.stack.length < 1024
  gas : 3 ≤ s.gasAvailable

variable {s : State} {e : Evm .fusaka Nat} {n : Fin 33}

theorem ShortPush.nonzero (h : ShortPush s n) : n.val ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h.short)

theorem ShortPush.decoded (h : ShortPush s n) :
    s.decoded = some (.Push ⟨n⟩,
      some (UInt256.ofNat (raw s.executionEnv.code s.pc.toNat n), n.val)) := by
  have enabled : (Operation.Push ⟨n⟩).availableInFork s.fork = true := by
    simp [Operation.availableInFork, h.nonzero]
  unfold State.decoded Decode.decodeAt
  rw [dite_eq_left h.inside, h.op, (decode_push n).1]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, enabled, ite_true]
  rfl

private theorem push_ok (s paid : State) (n : Fin 33) (v : UInt256) (nz : n.val ≠ 0) :
    stepF.push s paid ⟨n⟩ (some (v, n.val)) =
      .ok (paid.replaceStackAndIncrPC (v :: s.stack) (n.val + 1)) := by
  unfold stepF.push
  split <;> simp_all

theorem ShortPush.unpadded (h : ShortPush s n) :
    stepFE s = .ok {s with
      stack := UInt256.ofNat (raw s.executionEnv.code s.pc.toNat n) :: s.stack
      pc := s.pc + UInt256.ofNat (n.val + 1)
      gasAvailable := s.gasAvailable - 3} := by
  have space : ¬(s.stack.length + (Operation.Push ⟨n⟩).pushArity >
      1024 + (Operation.Push ⟨n⟩).popArity) := Nat.not_lt.mpr h.room
  have fee : Gas.baseCost s.fork (.Push ⟨n⟩) = 3 := by
    simp [Gas.baseCost, h.nonzero]
  simp only [stepFE, Id.run, h.running]
  split
  · rename_i active
    rw [h.bytecode] at active
    contradiction
  · simp only [h.decoded, ite_eq_right space, fee, dite_eq_left h.gas,
      push_ok _ _ _ _ h.nonzero, State.replaceStackAndIncrPC, State.consumeGas, h.running]

theorem ShortPush.osaka_step (h : ShortPush s n) :
    Decompiler.Osaka.next s = {s with
      stack := UInt256.ofNat (padded s.executionEnv.code s.pc.toNat n) :: s.stack
      pc := s.pc + UInt256.ofNat (n.val + 1)
      gasAvailable := s.gasAvailable - 3} := by
  have op : s.executionEnv.code[s.pc.toNat]? = some (opcode n) := by
    rw [getElem?_pos s.executionEnv.code s.pc.toNat h.inside, h.op]
  have missing : n.val - (s.executionEnv.code.size - (s.pc.toNat + 1)) ≠ 0 :=
    Nat.ne_of_gt (Nat.sub_pos_of_lt h.short)
  have ordinary : Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig
      s.fork s.executionEnv.codeAddr = false := h.bytecode
  simp [Decompiler.Osaka.next, stepF, h.unpadded, Decompiler.Osaka.padFinalPush,
    op, (decode_push n).2.2, missing, State.isRunning, h.running, ordinary, padded,
    word_toNat (raw_fits _ _ _)]

/-- Matched local inputs. Word equality is numeric across UInt256 and
BitVec 256. The PC bound rules out a wrap on the UInt256 side. -/
structure Matching (s : State) (e : Evm .fusaka Nat) (n : Fin 33) : Prop extends ShortPush s n where
  ethRunning : e.running = true
  clean : e.error = none
  code : e.code = s.executionEnv.code
  pc : e.pc = s.pc.toNat
  noWrap : s.pc.toNat + (n.val + 1) < UInt256.size
  sameGas : e.gas = s.gasAvailable
  sameStack : e.stack.val.map (·.toNat) = s.stack.map UInt256.toNat

theorem Matching.eth_room (h : Matching s e n) : e.stack.val.length < STACK_LIMIT := by
  have eq : e.stack.val.length = s.stack.length := by
    simpa using congrArg List.length h.sameStack
  rw [eq]
  exact h.room

theorem Matching.eth_decoded (h : Matching s e n) :
    ∃ i : e.pc < e.code.size, Op.ofByte .fusaka (e.code[e.pc]'i) = some (.push n) := by
  rw [h.code, h.pc]
  refine ⟨h.inside, ?_⟩
  rw [h.op, (decode_push n).2.1]

private theorem eth_push (e : Evm .fusaka Nat) (nz : n.val ≠ 0)
    (room : e.stack.val.length < STACK_LIMIT) (enough : 3 ≤ e.gas) :
    pushN n e = .ok {e with
      stack := ⟨pushData e.code e.pc n.val :: e.stack.val, room⟩
      gas := e.gas - 3
      pc := e.pc + (n.val + 1)} := by
  have cost : ¬ e.gas < GasCosts.OPCODE_PUSH := Nat.not_lt.mpr enough
  have space := Nat.ne_of_lt room
  simp [pushN, nz, chargeGas, GasMeter.charge, cost, bind, Except.bind, pure, Except.pure,
    pushWord, Stack.push, space, advance, Nat.add_comm 1 n.val]
  rfl

theorem Matching.eth_step (h : Matching s e n) :
    step .fusaka e = .ok (.next {e with
      stack := ⟨BitVec.ofNat 256 (padded s.executionEnv.code s.pc.toNat n) :: e.stack.val,
        h.eth_room⟩
      gas := e.gas - 3
      pc := e.pc + (n.val + 1)}) := by
  obtain ⟨inside, op⟩ := h.eth_decoded
  have run : instruction (Meter := Nat) .fusaka (.push n) = some (pushN n) := rfl
  have enough : 3 ≤ e.gas := h.sameGas.symm ▸ h.gas
  rw [step_of_instruction inside op run, eth_push e h.toShortPush.nonzero h.eth_room enough]
  have data : pushData e.code e.pc n.val =
      BitVec.ofNat 256 (padded s.executionEnv.code s.pc.toNat n) := by
    rw [pushData, h.code, h.pc, read_padded _ _ _ h.short]
  rw [data]
  rfl

private theorem pc_nat (pc : UInt256) (k : Nat) (bound : pc.toNat + k < UInt256.size) :
    (pc + UInt256.ofNat k).toNat = pc.toNat + k := by
  change (pc.toNat + k % UInt256.size) % UInt256.size = pc.toNat + k
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt bound]

/-- Both actual one-step interpreters keep running. They agree on the
entire numerical stack, the advanced PC, remaining gas and unchanged code.
The per-engine equalities above also specify which local fields are unchanged.
No cross-model equality of the rest of the world is assumed or concluded. -/
theorem truncated_push (h : Matching s e n) :
    ∃ after : Evm .fusaka Nat,
      step .fusaka e = .ok (.next after) ∧
      (Decompiler.Osaka.next s).halt = .Running ∧ after.running = true ∧ after.error = none ∧
      (Decompiler.Osaka.next s).stack.map UInt256.toNat =
        padded s.executionEnv.code s.pc.toNat n :: s.stack.map UInt256.toNat ∧
      after.stack.val.map (·.toNat) = (Decompiler.Osaka.next s).stack.map UInt256.toNat ∧
      (Decompiler.Osaka.next s).pc.toNat = s.pc.toNat + (n.val + 1) ∧
      after.pc = (Decompiler.Osaka.next s).pc.toNat ∧
      (Decompiler.Osaka.next s).gasAvailable = s.gasAvailable - 3 ∧
      after.gas = (Decompiler.Osaka.next s).gasAvailable ∧
      (Decompiler.Osaka.next s).executionEnv.code = s.executionEnv.code ∧
      after.code = (Decompiler.Osaka.next s).executionEnv.code := by
  refine ⟨_, h.eth_step, ?_⟩
  have fit := padded_fits _ _ _ h.short
  have bit : (BitVec.ofNat 256 (padded s.executionEnv.code s.pc.toNat n)).toNat =
      padded s.executionEnv.code s.pc.toNat n := Nat.mod_eq_of_lt fit
  rw [h.toShortPush.osaka_step]
  simp only [h.running, h.ethRunning, h.clean, h.code, h.sameGas, h.pc, h.sameStack,
    List.map_cons, word_toNat fit, bit, pc_nat _ _ h.noWrap, and_self]

/-- The matching hypotheses have witnesses for every width and every
short immediate. These are local frame witnesses, without a claim about
transaction-level reachability. -/
theorem pair_exists (n : Fin 33) (xs : List UInt8) (short : xs.length < n.val)
    (g : Nat) (gas : 3 ≤ g) :
    ∃ (s : State) (e : Evm .fusaka Nat), Matching s e n ∧
      s.executionEnv.code = ⟨(opcode n :: xs).toArray⟩ ∧
      s.pc.toNat = 0 ∧ s.stack = [] ∧ s.gasAvailable = g := by
  let code : ByteArray := ⟨(opcode n :: xs).toArray⟩
  let s : State := { (default : State) with
    executionEnv := { (default : ExecutionEnv) with
      address := 90, codeAddr := 90, code, depth := 0, fork := .Osaka,
      precompileConfig := {} }
    gasAvailable := g, halt := .Running, pc := 0, stack := [], callStack := [] }
  let a := EthLib.Base.Address.ofNat 90
  let msg : Message .fusaka := {
    blockEnv := {
      chainId := 1, coinbase := default, number := 0, gasLimit := 30000000,
      timestamp := 0, difficulty := 0, blockHashes := [], baseFeePerGas := fun _ => 0,
      prevRandao := fun _ => default, excessBlobGas := fun _ => 0,
      parentBeaconBlockRoot := fun _ => default, slotNumber := fun _ => 0 }
    txEnv := { origin := default, gasPrice := 0, blobVersionedHashes := fun _ => [] }
    caller := default, target := some a, currentTarget := a, value := 0, calldata := .empty,
    codeAddress := some a, code, depth := 0, gas := g,
    shouldTransferValue := false, isStatic := false, disablePrecompiles := false }
  let snapshot : EthLib.Execution.State.TransactionState :=
    .ofBlock ⟨⟨∅, ∅, ∅⟩, ∅, ∅, ∅, ∅⟩
  let e := startFrame msg snapshot .empty g
  have len : code.size = xs.length + 1 := by simp [code, ByteArray.size]
  have inside : 0 < code.size := by omega
  have op : code[0]'inside = opcode n := by
    simp [code, ByteArray.getElem_eq_getElem_data]
  have missing : code.size - (0 + 1) < n.val := by omega
  have safe : 0 + (n.val + 1) < UInt256.size := by unfold UInt256.size; omega
  refine ⟨s, e, ?_, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨rfl, rfl, rfl, inside, op, missing, Nat.zero_lt_succ 1023, gas⟩,
    rfl, rfl, rfl, rfl, safe, rfl, rfl⟩

/-- On the two physical bytes 0x61 b, the raw fork leaves b. Osaka.next
and EthLib both push b * 256, skip three bytes and consume three gas. -/
theorem push2_byte (b : UInt8) (g : Nat) (gas : 3 ≤ g) :
    ∃ (s : State) (e after : Evm .fusaka Nat),
      Matching s e 2 ∧ s.executionEnv.code = ⟨#[0x61, b]⟩ ∧
      s.pc.toNat = 0 ∧ s.stack = [] ∧ s.gasAvailable = g ∧
      step .fusaka e = .ok (.next after) ∧
      (stepF s).stack.map UInt256.toNat = [b.toNat] ∧
      (Decompiler.Osaka.next s).stack.map UInt256.toNat = [b.toNat * 256] ∧
      after.stack.val.map (·.toNat) = [b.toNat * 256] ∧
      (Decompiler.Osaka.next s).pc.toNat = 3 ∧ after.pc = 3 ∧
      (Decompiler.Osaka.next s).gasAvailable = g - 3 ∧ after.gas = g - 3 := by
  obtain ⟨s, e, h, code, pc, stk, gas'⟩ := pair_exists 2 [b] (Nat.lt_succ_self 1) g gas
  obtain ⟨after, ran, _, _, _, out, out', endPC, endPC', left, left', _, _⟩ := truncated_push h
  let bs : ByteArray := ⟨#[0x61, b]⟩
  have bytes : s.executionEnv.code = bs := code
  have actual : raw bs 0 2 = b.toNat := by
    rw [raw, same_bytes]
    change ofBE [b] = b.toNat
    simp [ofBE_eq_foldl]
  have value : padded bs 0 2 = b.toNat * 256 := by
    rw [padded, actual, Nat.shiftLeft_eq]
    rfl
  have small : b.toNat < UInt256.size := actual ▸ raw_fits bs 0 2
  have before : (stepF s).stack.map UInt256.toNat = [b.toNat] := by
    simp only [stepF, h.toShortPush.unpadded, List.map_cons, word_toNat small,
      bytes, pc, stk, actual, List.map_nil]
  rw [bytes, pc, stk, value, List.map_nil] at out
  rw [pc] at endPC
  rw [gas'] at left
  exact ⟨s, e, after, h, bytes, pc, stk, gas', ran, before, out, out'.trans out,
    endPC, endPC'.trans endPC, left, left'.trans left⟩

run_cmd do
  for name in [``ShortPush.osaka_step,
               ``Matching.eth_step,
               ``truncated_push,
               ``pair_exists,
               ``push2_byte] do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        Lean.throwError m!"{name} uses unapproved axiom {ax}"
    Lean.logInfo m!"{name}  {deps.toList}"

end PushComparison
