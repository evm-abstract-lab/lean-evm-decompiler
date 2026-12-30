import Decompiler.High.Flow.CodeTable
import Decompiler.High.Flow.Bounds
import Decompiler.High.Flow.LoopValues

/-!
A dispatch table addressed by base + (index << scale). Retain the
entire CODECOPY and its memory effect. Decode the first two bytes
instead of binding a 32-byte word and shifting away the old suffix.
Only the subsequent JUMP needs alternatives, one per distinct label.
-/
namespace Decompiler.High.Flow.CodeTable
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Row)
open Dispatcher (Valid)

private def offset (base scale index : UInt256) := base + index.shiftLeft scale

private def labels (src : ByteArray) (base scale : UInt256) (index : Arg) :=
  let span := Bounds.interval index
  ((List.range' span.1 (span.2-span.1)).map fun n => (target src (offset base scale (.ofNat n))).toNat).eraseDups

/-- Keep the stride and modular addition. Enumerating the interval after
    SHL would include offsets between entries. Invalid words stay in the
    list for the ordinary checked indirect jump to handle. -/
private theorem covers {env index v} (src : ByteArray) (base scale : UInt256)
    (read : Arg.word env index = some v) :
    (target src (offset base scale v)).toNat ∈ labels src base scale index := by
  obtain ⟨lo,hi⟩ := Bounds.within read
  apply List.mem_eraseDups.mpr
  refine List.mem_map.mpr ⟨v.toNat,List.mem_range'.mpr ⟨v.toNat-(Bounds.interval index).1,by omega,?_⟩,?_⟩
  · rw [Nat.one_mul,Nat.add_sub_of_le lo]
  · rw [show UInt256.ofNat v.toNat = v by unfold UInt256.ofNat UInt256.toNat; simp]

/-- The two-byte read is independent of the original contents of the
    other thirty bytes. No size or valid-destination assumption is needed. -/
theorem shifted_target {src dst} {pos : UInt256} (mem : ByteArray)
    (written : MachineState.readPadded mem dst 2 = MachineState.readPadded src pos.toNat 2) :
    (MachineState.readWord mem dst).shiftRight 240 = target src pos := by
  have high := read_prefix mem dst 2 30 rfl
  rw [written] at high
  apply congrArg UInt256.mk
  apply Fin.ext
  change ((MachineState.readWord mem dst).shiftRight 240).toNat =
    Data.Bytes.bytesToBigEndianNat (MachineState.readPadded src pos.toNat 2) % 65536 % UInt256.size
  rw [Bounds.shift _ (by decide),Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 65536))
    (by decide : 65536 < UInt256.size))]
  exact high

private def short (dst : UInt256) :=
  Expr.apply "unpack_bytes" [.uint 16] [Bytes.slice .buffer (.literal dst) (.literal 2)]

private theorem layout (data : ByteArray) (len : data.size = 2) :
    Layout.unpackBytes [.uint 16] data.data.toList =
      some [.uint (UInt256.ofNat (Data.Bytes.bytesToBigEndianNat data % 65536))] := by
  let xs := data.data.toList
  have size : xs.length = 2 := by simpa [xs] using len
  have chunk : Octets.strict xs 0 2 = some xs := by
    simp [Octets.strict,Octets.InRange,Octets.clamped,← size]
  have last : xs.drop 2 = [] := List.drop_eq_nil_of_le (Nat.le_of_eq size)
  change (do
    let bytes ← Octets.strict xs 0 2
    let more ← (if (xs.drop 2).isEmpty then some ([] : List Scalar) else none)
    return (Field.uint 16).decode (Data.Bytes.bytesToBigEndianNat ⟨bytes.toArray⟩) :: more) = _
  rw [chunk,last]
  simp [Field.decode,Field.width,xs]

private theorem unpack (data : ByteArray) (len : data.size = 2) :
    pureValues "unpack_bytes" [.uint 16] [Bytes.snapshot data] =
      some [.uint (UInt256.ofNat (Data.Bytes.bytesToBigEndianNat data % 65536))] := by
  change (do
    let vs ← Layout.unpackBytes [.uint 16] data.data.toList
    guard ([Pure.Kind.number] = vs.map Pure.ScalarKind)
    return vs) = _
  rw [layout data len]; rfl

private def part (base scale amount : UInt256) (index : Arg) : Expr :=
  let scaled := Expr.apply "<<" [] [index.expr,.literal (.uint scale)]
  let pos := Expr.apply "+" [] [.literal (.uint base),scaled]
  .apply "slice_zero_padded" [] [.apply "evm.code" [] [],pos,.literal (.uint amount)]

private theorem part_eval {d src s env index v} (r : Ready src s) (base scale amount : UInt256)
    (read : Arg.word env index = some v) :
    Bytes.Eval d s env (part base scale amount index)
      (Bytes.snapshot (MachineState.readPadded src (offset base scale v).toNat amount.toNat)) := by
  have lit (n : UInt256) : Bytes.Eval d s env (.literal (.uint n)) (.uint n) :=
    Bytes.word r (show Arg.word env (.literal n) = some n from rfl)
  have scaled := Bytes.binary r (Bytes.word r read) (lit scale)
    (show pureValues "<<" [] [.uint v,.uint scale] = some [.uint (v.shiftLeft scale)] from rfl)
  have pos := Bytes.binary r (lit base) scaled
    (show pureValues "+" [] [.uint base,.uint (v.shiftLeft scale)] = some [.uint (offset base scale v)] from rfl)
  intro ks
  apply Bytes.applyThree r r r (Bytes.code r) pos (lit amount)
  change some [Scalar.bytes (Octets.padded s.executionEnv.code.data.toList (offset base scale v).toNat amount.toNat)] = _
  rw [r.code,Bytes.padded]; rfl

/-- Apply a memory checkpoint before evaluating its operand. On success
    the continuation accounts for the actual update (if any) in the HIR. -/
private theorem memoryStep {src s d env ks pc vs port op fee cost words out stack body}
    (r : Ready src s) (site : Valid src pc op none)
    (quiet : ∀ x y, operationEvents op x y = [])
    (q : Fee.quote env s.activeWords.toNat fee = some (cost,words))
    (next : Ready src out)
    (low : Osaka.next (raw s pc vs) = if cost ≤ s.gasAvailable then
      raw out (pc+1) stack else fault (raw s pc vs))
    (sc : Scope src port d)
    (tail : Open d sc.cut (raw out (pc+1) stack)
      (machine (Bytes.paidRead s cost words) env ks (.eval body))) :
    Open d sc.cut (raw s pc vs) (machine s env ks (.eval (meterFirst fee body))) := by
  let t := Bytes.paidRead s cost words
  have live := Bytes.paidReady r cost words
  have enter := enterFee (d := d) (env := env) (ks := ks) r fee body
  have high := firstStep r (Bytes.charged (d := d) (ks := feeStack body ks) (e := feeOperand body) r q)
  have step := lowStep r low
  rw [instructionEvents r site,quiet,List.nil_append] at step
  by_cases enough : cost ≤ s.gasAvailable
  · rw [ite_eq_left enough,observeLive (next.raw _ _)] at step
    have paid : pay s cost words = t := ite_eq_left enough
    rw [paid,observeLive live] at high
    exact Open.join ⟨0,Steps.one step⟩ (enter.finish ⟨0,Steps.one high⟩)
      (resumeFee live sc (next.raw _ _).live body tail)
  · rw [ite_eq_right enough] at step
    rw [show pay s cost words = fault s from ite_eq_right enough] at high
    exact Open.join ⟨0,Steps.one step⟩ (enter.finish ⟨0,Steps.one high⟩)
      (Open.done (r.raw pc _).faultDone r.faultDone)

private theorem short_eval {src d s env} (r : Ready src s) (dst pos : UInt256)
    (written : MachineState.readPadded s.memory dst.toNat 2 = MachineState.readPadded src pos.toNat 2) :
    Bytes.Eval d s env (short dst) (.uint (target src pos)) := by
  have bytes := Bytes.slice_eval (d := d) r (Bytes.buffer r)
    (show Arg.word env (.literal dst) = some dst from rfl)
    (show Arg.word env (.literal 2) = some 2 from rfl)
  rw [show (2 : UInt256).toNat = 2 from rfl,written] at bytes
  exact Bytes.unary r bytes (unpack _ (Proof.Memory.read_size ..))

private theorem bindTarget {src pc port rest d s env ks ws n possible}
    (r : Ready src s) (kept : arguments env rest = some ws)
    (free : Fresh n rest) (safe : floor port ≤ n) (dst pos : UInt256)
    (written : MachineState.readPadded s.memory dst.toNat 2 = MachineState.readPadded src pos.toNat 2)
    (mem : (target src pos).toNat ∈ possible)
    (tail : Region src pc (.choices n possible::rest) port)
    (sc : Scope src port d) (inside : sc.valid env ks) :
    Open d sc.cut (raw s pc ((MachineState.readWord s.memory dst.toNat).shiftRight 240::ws))
      (machine s env ks (.eval (.bind false [some n] (short dst) tail.body))) := by
  rw [shifted_target _ written]
  let k := Kont.bind [some n] tail.body
  let v := target src pos
  have enter : d.step (machine s env ks (.eval (.bind false [some n] (short dst) tail.body))) =
      some (machine s env (k::ks) (.eval (short dst)),[]) := liveStep r rfl
  have store : d.step (machine s env (k::ks) (.values [.uint v])) =
      some (machine s ((n,.uint v)::env) (.pop 1::ks) (.eval tail.body),[]) := liveStep r rfl
  have val : Arg.word ((n,.uint v)::env) (.choices n possible) = some v :=
    Arg.choices_word.mpr ⟨by simp [List.lookup],mem⟩
  refine Open.before (r.raw pc _).live enter ?_
  refine Loops.prepend (r.raw pc _).live (short_eval r dst pos written _) ?_
  refine Open.before (r.raw pc _).live store ?_
  exact tail.closes d s _ _ _ r (by rw [arguments_cons,val,arguments_extend free,kept]; rfl)
    sc (sc.push (.uint v) inside safe)

private def loadShiftBody (dst : UInt256) (cost n : Nat) (body : Expr) :=
  meterFirst (.memory 3 (.const dst.toNat) (.const 32) 0)
    (meterFirst (.fixed cost) (meterFirst (.fixed 3) (.bind false [some n] (short dst) body)))

private theorem loadShift {src pc port rest d s env ks ws n possible}
    (site : Valid src pc .MLOAD none) (k : PushStep src (pc+1) 240)
    (shift : Valid src (pc+1+UInt256.ofNat k.width) .SHR none)
    (r : Ready src s) (kept : arguments env rest = some ws) (room : ws.length+2 ≤ 1024)
    (free : Fresh n rest) (safe : floor port ≤ n) (dst pos : UInt256)
    (written : MachineState.readPadded s.memory dst.toNat 2 = MachineState.readPadded src pos.toNat 2)
    (mem : (target src pos).toNat ∈ possible)
    (tail : Region src (pc+1+UInt256.ofNat k.width+1) (.choices n possible::rest) port)
    (sc : Scope src port d) (inside : sc.valid env ks) :
    Open d sc.cut (raw s pc (dst::ws))
      (machine s env ks (.eval (loadShiftBody dst k.cost n tail.body))) := by
  let word := MachineState.readWord s.memory dst.toNat
  let cost := 3 + MachineState.memExpansionDelta s.activeWords.toNat dst.toNat 32
  let words := MachineState.activeWordsAfter s.activeWords.toNat dst.toNat 32
  have paid := Bytes.paidReady r cost words
  have price := Bytes.quoteRead s 3 0 (show Arg.word env (.literal dst) = some dst from rfl)
    (show Arg.word env (.literal 32) = some 32 from rfl)
  have low := (instruction r site (vs := dst::ws) (by change ws.length+1+1 ≤ 1024+1; omega)).trans
    (Bytes.sourceLoad s pc dst ws)
  unfold loadShiftBody
  refine memoryStep r site (fun _ _ => rfl) price paid low sc ?_
  refine enterValues paid sc k.site room (fun _ _ => rfl) (pc+1+UInt256.ofNat k.width)
    (240::word::ws) (fun t => paidPush _ _ _ _ k.encoding t _ _) ?_
  refine enterValues (paid.deduct k.cost) sc shift (by change ws.length+1+1+1 ≤ 1024+2; omega)
    (fun _ _ => rfl) (pc+1+UInt256.ofNat k.width+1) (word.shiftRight 240::ws) (fun _ _ => rfl) ?_
  exact bindTarget ((paid.deduct k.cost).deduct 3) kept free safe dst pos written mem tail sc inside

/-- A record can have a suffix after its two-byte label. Copy and charge
    the entire record, including zero padding on a short final entry.
    The label is determined by the prefix even if the original buffer was
    not empty or the destination was unaligned. -/
theorem prefix_after_copy (old src : ByteArray) (dst pos n : Nat) (wide : 2 ≤ n) :
    MachineState.readPadded (MachineState.writeBytes old
      (MachineState.readPadded src pos n) dst) dst 2 = MachineState.readPadded src pos 2 := by
  rw [Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (by simpa using wide)]
  apply Proof.Memory.bytes_ext (by simp)
  intro i h
  rw [Proof.Memory.read_size] at h
  rw [Proof.Memory.read_byte _ _ _ _ h,Nat.sub_self,Nat.zero_add,
    Proof.Memory.read_byte _ _ _ _ (Nat.lt_of_lt_of_le h wide),Proof.Memory.read_byte _ _ _ _ h]

private def copyBody (dst amount : UInt256) (bytes body : Expr) :=
  meterFirst (.memory 3 (.const dst.toNat) (.const amount.toNat) 3)
    (.seq (Bytes.put (.literal dst) bytes) body)

private theorem copyStep {src pc port d s env ks ws bytes body} (dst pos amount : UInt256) (wide : 2 ≤ amount.toNat)
    (site : Valid src pc .CODECOPY none) (r : Ready src s) (room : List.length ws ≤ 1024)
    (get : ∀ {t}, Ready src t → Bytes.Eval d t env bytes
      (Bytes.snapshot (MachineState.readPadded src pos.toNat amount.toNat)))
    (sc : Scope src port d)
    (resume : ∀ {t}, Ready src t →
      MachineState.readPadded t.memory dst.toNat 2 = MachineState.readPadded src pos.toNat 2 →
      Open d sc.cut (raw t (pc+1) ws) (machine t env ks (.eval body))) :
    Open d sc.cut (raw s pc (dst::pos::amount::ws))
      (machine s env ks (.eval (copyBody dst amount bytes body))) := by
  let data := MachineState.readPadded src pos.toNat amount.toNat
  let cost := 3 + MachineState.memExpansionDelta s.activeWords.toNat dst.toNat amount.toNat + Gas.copyWordCost amount
  let words := MachineState.activeWordsAfter s.activeWords.toNat dst.toNat amount.toNat
  let t := Bytes.paidRead s cost words
  let out := {t with memory := MachineState.writeBytes s.memory data dst.toNat}
  have paid : Ready src t := Bytes.paidReady r cost words
  have next : Ready src out := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
  have count : Arg.word env (.literal amount) = some amount := rfl
  have addr : Arg.word env (.literal dst) = some dst := rfl
  have low := (instruction r site (vs := dst::pos::amount::ws)
    (by change ws.length+1+1+1+0 ≤ 1024+3; omega)).trans (Transfers.codeStep r pc dst pos amount ws)
  unfold copyBody
  refine memoryStep r site (fun _ _ => rfl) (Bytes.quoteRead s 3 3 addr count) next low sc ?_
  let write := Bytes.put (.literal dst) bytes
  have enter : d.step (machine t env ks (.eval (.seq write body))) =
      some (machine t env (.next body::ks) (.eval write),[]) := liveStep paid rfl
  have save : d.step (machine out env (.next body::ks) (.values [.unit])) =
      some (machine out env ks (.eval body),[]) := liveStep next rfl
  have written : MachineState.readPadded out.memory dst.toNat 2 =
      MachineState.readPadded src pos.toNat 2 := by
    exact prefix_after_copy s.memory src dst.toNat pos.toNat amount.toNat wide
  exact Loops.prepend (next.raw (pc+1) ws).live
    ((Silent.one enter).then ((Bytes.put_eval paid addr (get paid)).then (Silent.one save)))
    (resume (t := out) next written)

private structure Lookup (src : ByteArray) (pc dst : UInt256) where
  copy : Valid src pc .CODECOPY none
  address : PushStep src (pc+1) dst
  load : Valid src (pc+1+UInt256.ofNat address.width) .MLOAD none
  bits : PushStep src (pc+1+UInt256.ofNat address.width+1) 240
  shift : Valid src (pc+1+UInt256.ofNat address.width+1+UInt256.ofNat bits.width) .SHR none

private def Lookup.loadPC {src pc dst} (x : Lookup src pc dst) := pc+1+UInt256.ofNat x.address.width
private def Lookup.shiftPC {src pc dst} (x : Lookup src pc dst) := x.loadPC+1+UInt256.ofNat x.bits.width

private def Lookup.body {src pc dst} (x : Lookup src pc dst) (base scale amount : UInt256) (index : Arg)
    (n : Nat) (body : Expr) :=
  copyBody dst amount (part base scale amount index)
    (meterFirst (.fixed x.address.cost) (loadShiftBody dst x.bits.cost n body))

private theorem Lookup.run {src pc dst port rest d s env ks ws n index v}
    (x : Lookup src pc dst) (base scale amount : UInt256)
    (wide : 2 ≤ amount.toNat) (r : Ready src s) (read : Arg.word env index = some v) (kept : arguments env rest = some ws)
    (room : ws.length+2 ≤ 1024) (free : Fresh n rest) (safe : floor port ≤ n)
    (tail : Region src (x.shiftPC+1) (.choices n (labels src base scale index)::rest) port)
    (sc : Scope src port d) (inside : sc.valid env ks) :
    Open d sc.cut (raw s pc (dst::offset base scale v::amount::ws))
      (machine s env ks (.eval (x.body base scale amount index n tail.body))) := by
  refine copyStep dst (offset base scale v) amount wide x.copy r (by omega)
    (fun live => part_eval live base scale amount read) sc ?_
  intro t live written
  refine enterValues live sc x.address.site (by change ws.length+1 ≤ 1024; omega)
    (fun _ _ => rfl) x.loadPC (dst::ws) (fun u => paidPush _ _ _ _ x.address.encoding u _ _) ?_
  exact loadShift x.load x.bits x.shift (live.deduct x.address.cost) kept room free safe
    dst (offset base scale v) written (covers src base scale read) tail sc inside

private structure Addressing (src : ByteArray) (pc base dst : UInt256) where
  scale : Valid src pc .SHL none
  start : PushStep src (pc+1) base
  add : Valid src (pc+1+UInt256.ofNat start.width) .ADD none
  amount : UInt256
  wide : 2 ≤ amount.toNat
  count : PushStep src (pc+1+UInt256.ofNat start.width+1) amount
  swap : Valid src (pc+1+UInt256.ofNat start.width+1+UInt256.ofNat count.width) (.Swap ⟨0⟩) none
  write : PushStep src (pc+1+UInt256.ofNat start.width+1+UInt256.ofNat count.width+1) dst

private def Addressing.addPC {src pc base dst} (a : Addressing src pc base dst) :=
  pc+1+UInt256.ofNat a.start.width

private def Addressing.swapPC {src pc base dst} (a : Addressing src pc base dst) :=
  a.addPC+1+UInt256.ofNat a.count.width

private def Addressing.copyPC {src pc base dst} (a : Addressing src pc base dst) :=
  a.swapPC+1+UInt256.ofNat a.write.width

/-- The checked address, register shuffles and copy form one assignment.
    All six fixed checkpoints precede the copy's own memory charge. -/
private def Addressing.lift {src pc base dst port n} (a : Addressing src pc base dst)
    (x : Lookup src a.copyPC dst) (scale : UInt256) (index : Arg) (rest : List Arg)
    (room : rest.length+3 ≤ 1024) (free : Fresh n rest) (safe : floor port ≤ n)
    (tail : Region src (x.shiftPC+1) (.choices n (labels src base scale index)::rest) port) :
    Region src pc (.literal scale::index::rest) port where
  body := meterFirst (.fixed 3) (meterFirst (.fixed a.start.cost)
    (meterFirst (.fixed 3) (meterFirst (.fixed a.count.cost)
    (meterFirst (.fixed 3) (meterFirst (.fixed a.write.cost)
      (x.body base scale a.amount index n tail.body))))))
  closes := by
    intro d s env ks vs live vals sc inside
    rw [arguments_cons,arguments_cons] at vals
    cases read : index.word env <;> simp [read,show Arg.word env (.literal scale) = some scale from rfl] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i v ws
    subst vs
    have cap : ws.length+3 ≤ 1024 := argLength kept ▸ room
    let scaled := v.shiftLeft scale
    let pos := offset base scale v
    refine enterValues live sc a.scale (by change ws.length+1+1+1 ≤ 1024+2; omega)
      (fun _ _ => rfl) (pc+1) (scaled::ws) (fun _ _ => rfl) ?_
    have r := live.deduct 3
    refine enterValues r sc a.start.site (by change ws.length+1+1 ≤ 1024; omega)
      (fun _ _ => rfl) a.addPC (base::scaled::ws) (fun t => paidPush _ _ _ _ a.start.encoding t _ _) ?_
    have r := r.deduct a.start.cost
    refine enterValues r sc a.add (by change ws.length+1+1+1 ≤ 1024+2; omega)
      (fun _ _ => rfl) (a.addPC+1) (pos::ws) (fun _ _ => rfl) ?_
    have r := r.deduct 3
    refine enterValues r sc a.count.site (by change ws.length+1+1 ≤ 1024; omega)
      (fun _ _ => rfl) a.swapPC (a.amount::pos::ws) (fun t => paidPush _ _ _ _ a.count.encoding t _ _) ?_
    have r := r.deduct a.count.cost
    refine enterValues r sc a.swap (by change ws.length+1+1+2 ≤ 1024+2; omega)
      (fun _ _ => rfl) (a.swapPC+1) (pos::a.amount::ws) (fun _ _ => rfl) ?_
    have r := r.deduct 3
    refine enterValues r sc a.write.site cap (fun _ _ => rfl) a.copyPC (dst::pos::a.amount::ws)
      (fun t => paidPush _ _ _ _ a.write.encoding t _ _) ?_
    exact x.run base scale a.amount a.wide (r.deduct a.write.cost) read kept (by omega) free safe tail sc inside

private def literal? (src : ByteArray) (pc expected : UInt256) : Option (PushStep src pc expected) := do
  let ⟨value,step⟩ ← pushAt? src pc
  if eq : value = expected then return eq ▸ step
  else none

private def lookup? (src : ByteArray) (pc dst : UInt256) : Option (Lookup src pc dst) := do
  let address ← literal? src (pc+1) dst
  let load := pc+1+UInt256.ofNat address.width
  let bits ← literal? src (load+1) 240
  let shift := load+1+UInt256.ofNat bits.width
  if ok : Valid src pc .CODECOPY none ∧ Valid src load .MLOAD none ∧
      Valid src shift .SHR none ∧ Valid src (shift+1) .JUMP none then
    return ⟨ok.1,address,ok.2.1,bits,ok.2.2.1⟩
  else none

/-- Feed the original JUMP a single finite operand. The continuation is
    still responsible for checking the destinations and paying for JUMP. -/
structure ShiftPlan (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port) where
  jumpPC : UInt256
  args : List Arg
  entries : Nat
  beforeCopy : List Row
  copy : Row
  beforeShift : List Row
  shift : Row
  lift : Region src jumpPC args port → Region src pc slots port

/-- Start at SHL, while the index bound still describes table entries.
    Every PUSH is checked for completeness, value and physical width.
    The read and the write must name the same buffer offset. The copied
    record must contain both bytes, even if the source supplies only padding. -/
def shifted? {src pc port} (site : Valid src pc .SHL none) (slots : List Arg)
    (n : Nat) (safe : floor port ≤ n) : Option (ShiftPlan src pc slots port) := do
  match hs : slots with
  | .literal scale::index::rest =>
    let span := Bounds.interval index
    let entries := span.2-span.1
    guard (index.binding.isSome && 0 < entries && entries ≤ Context.indexLimit)
    let ⟨base,start⟩ ← pushAt? src (pc+1)
    let add := pc+1+UInt256.ofNat start.width
    let ⟨amount,count⟩ ← pushAt? src (add+1)
    let swap := add+1+UInt256.ofNat count.width
    let ⟨dst,write⟩ ← pushAt? src (swap+1)
    if ok : Valid src add .ADD none ∧ Valid src swap (.Swap ⟨0⟩) none ∧
        rest.length+3 ≤ 1024 ∧ Fresh n rest ∧ 2 ≤ amount.toNat then
      let a : Addressing src pc base dst := ⟨site,start,ok.1,amount,ok.2.2.2.2,count,ok.2.1,write⟩
      let x ← lookup? src a.copyPC dst
      let row := sourceRow src
      return ⟨x.shiftPC+1,.choices n (labels src base scale index)::rest,entries,
        [row pc .SHL,row (pc+1) (.Push start.op),row add .ADD,row (add+1) (.Push count.op),
          row swap (.Swap ⟨0⟩),row (swap+1) (.Push write.op)],row a.copyPC .CODECOPY,
        [row (a.copyPC+1) (.Push x.address.op),row x.loadPC .MLOAD,row (x.loadPC+1) (.Push x.bits.op)],
        row x.shiftPC .SHR,fun tail => hs ▸ a.lift x scale index rest ok.2.2.1 ok.2.2.2.1 safe tail⟩
    else none
  | _ => none

end Decompiler.High.Flow.CodeTable
