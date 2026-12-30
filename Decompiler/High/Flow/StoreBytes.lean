import Decompiler.High.Flow.SmallConstants

/-!
Recover a general source write as one byte-valued assignment. The typed
encoder truncates a narrow value to its low byte. The source operation and
the assignment pay the same expansion cost before changing the buffer.
-/
namespace Decompiler.High.Flow.Bytes

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

private def width (narrow : Bool) : Nat := if narrow then 1 else 32

private def storeFee (narrow : Bool) (p : Arg) : Fee :=
  .memory 3 (operand p) (.const (width narrow)) 0

private def encode (narrow : Bool) (value : Arg) : Expr :=
  .apply "pack_bytes" [.uint (if narrow then 8 else 256)] [SmallConstants.compactArg value]

private def encoded (narrow : Bool) (v : UInt256) : ByteArray :=
  if narrow then ⟨#[UInt8.ofNat (v.toNat % 256)]⟩ else Data.Bytes.natToBytesPadded v.toNat 32

private theorem oneByte (n : Nat) :
    Data.Bytes.natToBytesPadded n 1 = ⟨#[UInt8.ofNat (n % 256)]⟩ := by
  simp [Data.Bytes.natToBytesPadded,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl,List.range'_succ]

theorem packValue (narrow : Bool) (v : UInt256) :
    pureValues "pack_bytes" [.uint (if narrow then 8 else 256)] [.uint v] =
      some [snapshot (encoded narrow v)] := by
  cases narrow
  · change (do let xs ← Layout.packBytes [.uint 256] [.uint v]; pure [Scalar.bytes xs]) = _
    simp [Layout.packBytes,Layout.packField,Layout.validBytes,Field.validByte,Field.width,
      Field.raw,Scalar.numeric,snapshot,encoded,guard]
  · change (do let xs ← Layout.packBytes [.uint 8] [.uint v]; pure [Scalar.bytes xs]) = _
    simp [Layout.packBytes,Layout.packField,Layout.validBytes,Field.validByte,Field.width,
      Field.raw,Scalar.numeric,snapshot,encoded,guard,oneByte]

private def storeCost (narrow : Bool) (s : State) (offset : UInt256) :=
  3 + MachineState.memExpansionDelta s.activeWords.toNat offset.toNat (width narrow)

private def active (narrow : Bool) (s : State) (offset : UInt256) :=
  MachineState.activeWordsAfter s.activeWords.toNat offset.toNat (width narrow)

private theorem quoteStore {env p offset} (pos : Arg.word env p = some offset)
    (narrow : Bool) (s : State) :
    (storeFee narrow p).quote env s.activeWords.toNat =
      some (storeCost narrow s offset,active narrow s offset) := by
  have fits : MachineState.activeWordsAfter s.activeWords.toNat offset.toNat (width narrow) < UInt256.size := by
    cases narrow
    · exact bound _ offset 32 s.activeWords.val.isLt
    · exact bound _ offset 1 s.activeWords.val.isLt
  have size : Operand.resolve env (.const (width narrow)) = some (width narrow) := rfl
  simp [storeFee,Fee.quote,resolve pos,size,fits,storeCost,active,guard]

private def expanded (narrow : Bool) (s : State) (offset : UInt256) : State :=
  {s with
    gasAvailable := s.gasAvailable - storeCost narrow s offset
    activeWords := UInt256.ofNat (active narrow s offset)}

private def written (narrow : Bool) (s : State) (offset v : UInt256) : State :=
  {s with memory := MachineState.writeBytes s.memory (encoded narrow v) offset.toNat}

/-- Both handlers share the expansion rule and differ in the encoded width. -/
private theorem handler (narrow : Bool) (s t : State) (pc offset v : UInt256) (rest : List UInt256) :
    callOperation (if narrow then .MSTORE8 else .MSTORE) (raw s pc (offset::v::rest)) t none =
      match chargeMem t offset.toNat (width narrow) with
      | .ok u => .ok (raw (written narrow u offset v) (u.pc+1) rest)
      | .error ex => .error ex := by
  cases narrow <;> rfl

theorem sourceStore (narrow : Bool) (s : State) (pc offset v : UInt256) (rest : List UInt256) :
    runOp (if narrow then .MSTORE8 else .MSTORE) (raw s pc (offset::v::rest)) none =
      if storeCost narrow s offset ≤ s.gasAvailable then
        raw (written narrow (expanded narrow s offset) offset v) (pc+1) rest
      else fault (raw s pc (offset::v::rest)) := by
  let lo := raw s pc (offset::v::rest)
  have gas : Gas.baseCost .Osaka (if narrow then .MSTORE8 else .MSTORE) = 3 := by
    cases narrow <;> rfl
  unfold runOp
  rw [gas]
  dsimp only
  by_cases base : 3 ≤ s.gasAvailable
  · rw [dite_eq_left (show 3 ≤ lo.gasAvailable from base),handler]
    unfold chargeMem
    by_cases paid : storeCost narrow s offset ≤ s.gasAvailable
    · have enough : (lo.consumeGas 3 base).canExpandMemory offset.toNat (width narrow) := by
        change MachineState.memExpansionDelta s.activeWords.toNat offset.toNat (width narrow) ≤ s.gasAvailable-3
        unfold storeCost at paid; omega
      rw [dite_eq_left enough,ite_eq_left paid]
      simp only [DecompilerBase.Formal.finish,State.consumeMemExp,State.consumeGas,raw,expanded,
        written,storeCost,active,MachineState.memExpansionDelta,Nat.sub_sub]
    · have short : ¬ (lo.consumeGas 3 base).canExpandMemory offset.toNat (width narrow) := by
        change ¬ MachineState.memExpansionDelta s.activeWords.toNat offset.toNat (width narrow) ≤ s.gasAvailable-3
        unfold storeCost at paid; omega
      rw [dite_eq_right short,ite_eq_right paid]; rfl
  · have short : ¬ storeCost narrow s offset ≤ s.gasAvailable := by unfold storeCost; omega
    rw [dite_eq_right (show ¬ 3 ≤ lo.gasAvailable from base),ite_eq_right short]; rfl

/-- The offset and value can both be live names. On failure the original
    gas and buffer survive, and the continuation never runs. -/
def storeFramed {src pc port before after} (narrow : Bool) (p value : Arg) (rest : List Arg)
    (site : Dispatcher.Valid src pc (if narrow then .MSTORE8 else .MSTORE) none)
    (cap : rest.length+2 ≤ 1024+2)
    (recorded : ∀ {env off v mem}, p.word env = some off → value.word env = some v →
      HoldsCells before mem →
        HoldsCells after (MachineState.writeBytes mem (encoded narrow v) off.toNat))
    (tail : Framed src (pc+1) rest port after) :
    Framed src pc (p::value::rest) port before where
  body := .seq (.meter [storeFee narrow p] (put p (encode narrow value))) tail.body
  closes := by
    intro d s env ks vs ready read facts sc inside
    rw [arguments_cons,arguments_cons] at read
    cases pos : p.word env <;> simp [pos] at read
    cases val : value.word env <;> simp [val] at read
    cases more : arguments env rest <;> simp [more] at read
    rename_i offset v ws
    subst vs
    let op : Operation := if narrow then .MSTORE8 else .MSTORE
    have capacity : (offset::v::ws).length+op.pushArity ≤ 1024+op.popArity := by
      have room : ws.length+2 ≤ 1024+2 := argLength more ▸ cap
      cases narrow <;> exact room
    have quiet : ∀ x y, operationEvents op x y = [] := by cases narrow <;> intro _ _ <;> rfl
    have low := (instruction ready site capacity).trans (sourceStore narrow s pc offset v ws)
    let expr := put p (encode narrow value)
    let cont := Kont.next tail.body::ks
    let work := Expr.meter [storeFee narrow p] expr
    have enter : d.step (machine s env ks (.eval (.seq work tail.body))) =
        some (machine s env cont (.eval work),[]) := liveStep ready rfl
    have high := charged (d := d) (ks := cont) (e := expr) ready (quoteStore pos narrow s)
    by_cases enough : storeCost narrow s offset ≤ s.gasAvailable
    · rw [ite_eq_left enough] at low
      let paid := expanded narrow s offset
      let next := written narrow paid offset v
      have live : Ready src paid := ⟨ready.running,ready.top,ready.code,ready.osaka,ready.inactive⟩
      have after : Ready src next := ⟨live.running,live.top,live.code,live.osaka,live.inactive⟩
      have step := lowStep ready low
      rw [instructionEvents ready site,quiet,observeLive (after.raw (pc+1) ws)] at step
      have settled : pay s (storeCost narrow s offset) (active narrow s offset) = paid := by
        rw [pay,ite_eq_left enough]; rfl
      rw [settled,observeLive live] at high
      have packed : Eval d paid env (encode narrow value) (snapshot (encoded narrow v)) :=
        unary live (SmallConstants.compactArg_eval live val) (packValue narrow v)
      have update := put_eval (ks := cont) live pos packed
      have resume : d.step (machine next env cont (.values [.unit])) =
          some (machine next env ks (.eval tail.body),[]) := liveStep after rfl
      exact Open.join ⟨0,Steps.one step⟩
        (scopes enter (scopes high (scopes (afterFee live) (update.finish ⟨0,Steps.one resume⟩))))
        (tail.closes d next env ks ws after more (recorded pos val facts) sc inside)
    · rw [ite_eq_right enough] at low
      have step := lowStep ready low
      rw [instructionEvents ready site,quiet,List.nil_append] at step
      have failed : pay s (storeCost narrow s offset) (active narrow s offset) = fault s := by
        rw [pay,ite_eq_right enough]; rfl
      rw [failed] at high
      exact Open.join ⟨0,Steps.one step⟩ (scopes enter ⟨0,Steps.one high⟩)
        (Open.done (ready.raw pc _).faultDone ready.faultDone)

def store {src pc port} (narrow : Bool) (p value : Arg) (rest : List Arg)
    (site : Dispatcher.Valid src pc (if narrow then .MSTORE8 else .MSTORE) none)
    (cap : rest.length+2 ≤ 1024+2) (tail : Region src (pc+1) rest port) :
    Region src pc (p::value::rest) port :=
  (storeFramed narrow p value rest site cap (fun _ _ _ => emptyCells _) (tail.frame [])).region

end Decompiler.High.Flow.Bytes
