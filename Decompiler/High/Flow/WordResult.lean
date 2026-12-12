import Decompiler.High.Flow.Exit
import Decompiler.High.Flow.StoreBytes
import Decompiler.High.Flow.Stack

namespace Decompiler.High.Flow.WordResult
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

private def data (v : UInt256) := IR.be32 v

private def written (s : State) (p v : UInt256) : State :=
  {s with memory := MachineState.writeBytes s.memory (data v) p.toNat}

private theorem readyWritten {src s} (r : Ready src s) (p v : UInt256) : Ready src (written s p v) :=
  ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

/-- Bounds are checked in natural numbers so a source range cannot wrap
    around the 256-bit address space and appear to be inside the write. -/
def Covered (p offset count : UInt256) : Prop :=
  0 < count.toNat ∧ p.toNat ≤ offset.toNat ∧ offset.toNat + count.toNat ≤ p.toNat + 32

instance (p offset count) : Decidable (Covered p offset count) := by unfold Covered; infer_instance

private def part (p offset count v : UInt256) :=
  MachineState.readPadded (data v) (offset.toNat - p.toNat) count.toNat

private theorem wordAt (s : State) (p offset count v : UInt256) (cover : Covered p offset count) :
    MachineState.readPadded (written s p v).memory offset.toNat count.toNat = part p offset count v := by
  apply Proof.Memory.inside_slice s.memory (data v) p.toNat offset.toNat count.toNat cover.2.1
  rw [show (data v).size = 32 from Proof.Memory.be32_size v]
  exact cover.2.2

private theorem whole (v : UInt256) :
    MachineState.readPadded (data v) 0 32 = data v := by
  have size : (data v).size = 32 := Proof.Memory.be32_size v
  apply Proof.Memory.bytes_ext (by simp [size])
  intro i hi
  have bound : i < 32 := by simpa using hi
  rw [Proof.Memory.read_byte _ _ _ _ bound, Nat.zero_add]

private def active (s : State) (p : UInt256) :=
  MachineState.activeWordsAfter s.activeWords.toNat p.toNat 32

private theorem active_fits (s : State) (p : UInt256) : active s p < UInt256.size := by
  exact Bytes.bound _ p 32 s.activeWords.val.isLt

private def storeCost (s : State) (p : UInt256) :=
  3 + MachineState.memExpansionDelta s.activeWords.toNat p.toNat 32

private def expanded (s : State) (p : UInt256) : State :=
  {s with gasAvailable := s.gasAvailable - storeCost s p,activeWords := UInt256.ofNat (active s p)}

private theorem readyExpanded {src s} (r : Ready src s) (p : UInt256) : Ready src (expanded s p) :=
  ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

private def fits (s : State) (p : UInt256) :=
  MachineState.activeWordsAfter s.activeWords.toNat p.toNat 32 = s.activeWords.toNat

private theorem fitsExpanded (s : State) (p : UInt256) : fits (expanded s p) p := by
  have n : (UInt256.ofNat (active s p)).toNat = active s p := Nat.mod_eq_of_lt (active_fits s p)
  change MachineState.activeWordsAfter (UInt256.ofNat (active s p)).toNat p.toNat 32 = (UInt256.ofNat (active s p)).toNat
  rw [n]
  simp [active,MachineState.activeWordsAfter,Nat.max_assoc]

private def memoryFee (p : UInt256) : Fee := .memory 3 (.const p.toNat) (.const 32) 0

private theorem highStore {d : Document} {src s env ks e} (r : Ready src s) (p : UInt256) :
    let t := if storeCost s p ≤ s.gasAvailable then expanded s p else fault s
    d.step (machine s env ks (.eval (.meter [memoryFee p] e))) =
      some (machine t env ks (.eval (.meter [] e)),observeExit t) := by
  apply liveStep r
  change (do let t ← charge env s (memoryFee p)
             some (machine t env ks (.eval (.meter [] e)),observeExit t)) = _
  have q : (memoryFee p).quote env s.activeWords.toNat = some (storeCost s p,active s p) := by
    have fits : MachineState.activeWordsAfter s.activeWords.toNat p.toNat 32 < UInt256.size := active_fits s p
    simp [memoryFee,Fee.quote,Operand.resolve,fits,active,storeCost,guard]
  rw [charge_of_quote q]
  by_cases ok : storeCost s p ≤ s.gasAvailable <;> simp [pay,ok,expanded,fault,machine]

private theorem sourceStore (s : State) (pc p v : UInt256) (rest : List UInt256) :
    runOp .MSTORE (raw s pc (p::v::rest)) none =
      if storeCost s p ≤ s.gasAvailable then raw (written (expanded s p) p v) (pc+1) rest
      else fault (raw s pc (p::v::rest)) := by
  exact Bytes.sourceStore false s pc p v rest

private theorem paidRange (s : State) (p n : Nat)
    (same : MachineState.activeWordsAfter s.activeWords.toNat p n = s.activeWords.toNat)
    (can : s.canExpandMemory p n) : s.consumeMemExp p n can = s := by
  have words : UInt256.ofNat s.activeWords.toNat = s.activeWords := by unfold UInt256.ofNat UInt256.toNat; simp
  simp [State.consumeMemExp,State.consumeGas,same,words]

private theorem terminalState (a : Exit) (s : State) (pc p offset count v : UInt256)
    (rest : List UInt256) (enough : fits s p) (cover : Covered p offset count) :
    Exit.complete a (raw (written s p v) pc (offset::count::rest)) offset count rest =
      a.finish (raw (written s p v) pc rest) (part p offset count v) := by
  let lo := raw (written s p v) pc (offset::count::rest)
  have same : MachineState.activeWordsAfter lo.activeWords.toNat offset.toNat count.toNat =
      lo.activeWords.toNat := by
    change MachineState.activeWordsAfter s.activeWords.toNat offset.toNat count.toNat = s.activeWords.toNat
    obtain ⟨len,_,stop⟩ := cover
    simp only [fits, MachineState.activeWordsAfter,if_neg (Nat.ne_of_gt len),
      if_neg (by decide : (32 : Nat) ≠ 0)] at enough ⊢
    have old : (p.toNat + 32 - 1) / 32 + 1 ≤ s.activeWords.toNat :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_eq enough)
    exact Nat.max_eq_left (by omega)
  have supported : lo.canExpandMemory offset.toNat count.toNat := by
    unfold State.canExpandMemory MachineState.memExpansionDelta
    rw [same,Nat.sub_self]
    exact Nat.zero_le _
  unfold Exit.complete
  rw [dif_pos supported,paidRange lo _ _ same supported]
  change a.finish (raw (written s p v) pc rest)
    (MachineState.readPadded (written s p v).memory offset.toNat count.toNat) = _
  rw [wordAt _ _ _ _ _ cover]

private def payload (value : Arg) : Expr := .apply "pack_bytes" [.uint 256] [value.expr]

private def result (p offset count : UInt256) (arg : Arg) : Expr :=
  if count.toNat = 32 then payload arg
  else Bytes.slice (payload arg) (.literal (.ofNat (offset.toNat - p.toNat))) (.literal count)

private theorem result_eval {d src s env p offset count v arg}
    (ready : Ready src s) (cover : Covered p offset count) (value : Arg.word env arg = some v) :
    Bytes.Eval d s env (result p offset count arg) (Bytes.snapshot (part p offset count v)) := by
  have get : Bytes.Eval d s env (payload arg) (Bytes.snapshot (data v)) :=
    Bytes.unary ready (Bytes.word ready value) (Bytes.packValue false v)
  unfold result part
  split
  · rename_i full
    have start : offset.toNat - p.toNat = 0 := by unfold Covered at cover; omega
    rw [start,full,whole]
    exact get
  · let relative := UInt256.ofNat (offset.toNat - p.toNat)
    have same : relative.toNat = offset.toNat - p.toNat :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) offset.val.isLt)
    have sliced := Bytes.slice_eval ready get (p := .literal relative) (n := .literal count)
      (offset := relative) (count := count) rfl rfl
    rw [same] at sliced
    exact sliced

private theorem returned {d : Document} {cut src pc s env ks} (a : Exit)
    (p offset count v : UInt256) (rest : List UInt256) (cover : Covered p offset count)
    (site : Valid src pc a.op none) (cap : (offset::count::rest).length+a.op.pushArity ≤ 1024+a.op.popArity)
    (ready : Ready src s) (enough : fits s p) (arg : Arg) (value : arg.word env = some v) :
    Open d cut (raw (written s p v) pc (offset::count::rest))
      (machine s env ks (.eval (.apply a.bytesName [] [result p offset count arg]))) := by
  let lo := raw (written s p v) pc (offset::count::rest)
  let out := part p offset count v
  let ending := a.finish (raw (written s p v) pc rest) out
  let hi := a.finish s out
  have r := readyWritten ready p v
  have low : Osaka.next lo = ending := ((instruction r site cap).trans
    (a.windowStep (written s p v) pc offset count rest)).trans
    (terminalState a s pc p offset count v rest enough cover)
  have events : observe lo ending = observeExit hi := by rw [instructionEvents r site]; cases a <;> rfl
  have step := lowStep r low
  change reference.step lo = some (ending,observe lo ending) at step
  rw [events] at step
  have get := result_eval (d := d) ready cover value
  exact Open.join ⟨0,Steps.one step⟩ (a.deliver ready get)
    (Open.done (a.done (r.raw pc rest) out) (a.done ready out))

/-- A physical PUSH used to construct the final return window. -/
structure PushStep (src : ByteArray) (pc v : UInt256) where
  op : Operation.PushOp
  imm : DecompilerBase.Formal.Imm
  width : Nat
  site : Valid src pc (.Push op) imm
  encoding : if op.width.val = 0 then v = 0 ∧ width = 1 else ∃ n, imm = some (v,n) ∧ width = n+1

def PushStep.cost {src pc v} (p : PushStep src pc v) := Gas.baseCost .Osaka (.Push p.op)

private theorem pushSource (op : Operation.PushOp) (imm : DecompilerBase.Formal.Imm) (width : Nat) (v : UInt256)
    (encoding : if op.width.val = 0 then v = 0 ∧ width = 1 else ∃ n, imm = some (v,n) ∧ width = n+1)
    (s : State) (pc : UInt256) (ws : List UInt256) :
    runOp (.Push op) (raw s pc ws) imm =
      if Gas.baseCost .Osaka (.Push op) ≤ s.gasAvailable then
        raw (deduct s (Gas.baseCost .Osaka (.Push op))) (pc+UInt256.ofNat width) (v::ws)
      else fault (raw s pc ws) := by
  unfold runOp; dsimp only
  by_cases paid : Gas.baseCost .Osaka (.Push op) ≤ s.gasAvailable
  · rw [dif_pos (show Gas.baseCost .Osaka (.Push op) ≤ (raw s pc ws).gasAvailable from paid),if_pos paid]
    rw [paidPush op imm v width encoding s pc ws paid]; rfl
  · rw [dif_neg (show ¬ Gas.baseCost .Osaka (.Push op) ≤ (raw s pc ws).gasAvailable from paid),if_neg paid]
    rfl

private theorem throughPush {d : Document} {cut src pc value s env ks body} (ins : PushStep src pc value)
    (p v : UInt256) (ws : List UInt256) (ready : Ready src s) (capacity : ws.length+1 ≤ 1024)
    (tail : Open d cut (raw (written (deduct s ins.cost) p v) (pc+UInt256.ofNat ins.width) (value::ws))
      (machine (deduct s ins.cost) env ks (.eval body))) :
    Open d cut (raw (written s p v) pc ws) (machine s env ks (.eval (.meter [.fixed ins.cost] body))) := by
  let source := written s p v
  have r := readyWritten ready p v
  have low := (instruction r ins.site capacity).trans (pushSource ins.op ins.imm ins.width value ins.encoding source pc ws)
  have high := feeStep (d := d) (env := env) (ks := ks) ready ins.cost body
  dsimp only at high
  have quiet : ∀ x y, operationEvents (.Push ins.op) x y = [] := fun _ _ => rfl
  by_cases enough : ins.cost ≤ s.gasAvailable
  · rw [if_pos (show Gas.baseCost .Osaka (.Push ins.op) ≤ source.gasAvailable from enough)] at low
    have next : Ready src (raw (deduct source (Gas.baseCost .Osaka (.Push ins.op)))
        (pc+UInt256.ofNat ins.width) (value::ws)) :=
      (r.deduct (Gas.baseCost .Osaka (.Push ins.op))).raw _ _
    have step := lowStep r low
    rw [instructionEvents r ins.site,quiet,observeLive next] at step
    rw [if_pos enough,observeLive (ready.deduct ins.cost)] at high
    exact Open.join ⟨0,Steps.one step⟩ (scopes high ⟨0,Steps.one (afterFee (ready.deduct ins.cost))⟩) tail
  · rw [if_neg (show ¬ Gas.baseCost .Osaka (.Push ins.op) ≤ source.gasAvailable from enough)] at low
    have step := lowStep r low
    rw [instructionEvents r ins.site,quiet,List.nil_append] at step
    rw [if_neg enough] at high
    have same : observeExit (fault (raw source pc ws)) = observeExit (fault s) := rfl
    rw [same] at step
    exact Open.join ⟨0,Steps.one step⟩ ⟨0,Steps.one high⟩ (Open.done (r.raw pc ws).faultDone ready.faultDone)

private def pushAt? (src : ByteArray) (pc : UInt256) : Option (Σ v, PushStep src pc v) := do
  let (.Push op,imm) ← DecompilerBase.Formal.decode src pc.toNat | none
  if site : Valid src pc (.Push op) imm then
    if zero : op.width.val = 0 then
      return ⟨0,op,imm,1,site,by simp [zero]⟩
    else
      match h : imm with
      | some (x,n) => return ⟨x,op,imm,n+1,site,by simp [zero,h]⟩
      | none => none
  else none

structure Window (src : ByteArray) (pc p : UInt256) where
  count : UInt256
  offset : UInt256
  cover : Covered p offset count
  length : PushStep src (pc+1) count
  address : PushStep src ((pc+1)+UInt256.ofNat length.width) offset
  action : Exit
  site : Valid src (((pc+1)+UInt256.ofNat length.width)+UInt256.ofNat address.width) action.op none

def window? (src : ByteArray) (pc p : UInt256) : Option (Window src pc p) := do
  let ⟨count,size⟩ ← pushAt? src (pc+1)
  let ⟨offset,pos⟩ ← pushAt? src ((pc+1)+UInt256.ofNat size.width)
  if cover : Covered p offset count then
    let last := ((pc+1)+UInt256.ofNat size.width)+UInt256.ofNat pos.width
    let action : Exit := if src[last.toNat]? == some 0xf3 then .returned else .reverted
    if site : Valid src last action.op none then return ⟨count,offset,cover,size,pos,action,site⟩ else none
  else none

/-- The last write covers the entire observed byte range. Charge expansion
    and both source pushes, then return or revert with the word or a slice.
    No initial-memory, caller or gas assumption is used. -/
def lift {src pc p port} (w : Window src pc p) (arg : Arg) (rest : List Arg)
    (site : Valid src pc .MSTORE none) (cap : rest.length+2 ≤ 1024) : Region src pc (.literal p::arg::rest) port where
  body := .meter [memoryFee p] (.meter [.fixed w.length.cost] (.meter [.fixed w.address.cost]
    (.apply w.action.bytesName [] [result p w.offset w.count arg])))
  closes := by
    intro d s env ks words ready read sc inside
    rw [arguments_cons,arguments_cons] at read
    simp only [show (Arg.literal p).word env = some p from rfl] at read
    cases value : arg.word env <;> simp [value] at read
    cases tail : arguments env rest <;> simp [tail] at read
    rename_i v ws
    subst words
    let lo := raw s pc (p::v::ws)
    have enoughStack : ws.length+2 ≤ 1024 := argLength tail ▸ cap
    have low := (instruction ready site (show (p::v::ws).length+Operation.MSTORE.pushArity ≤ 1024+Operation.MSTORE.popArity by
      change ws.length+1+1+0 ≤ 1024+2; omega)).trans (sourceStore s pc p v ws)
    let last := Expr.apply w.action.bytesName [] [result p w.offset w.count arg]
    let middle := Expr.meter [.fixed w.address.cost] last
    let after := Expr.meter [.fixed w.length.cost] middle
    have high := highStore (d := d) (env := env) (ks := ks) (e := after) ready p
    dsimp only at high
    by_cases enough : storeCost s p ≤ s.gasAvailable
    · rw [if_pos enough] at low
      let next := expanded s p
      have live := readyExpanded ready p
      have step := lowStep ready low
      rw [instructionEvents ready site] at step
      change reference.step lo = some (_,[] ++ observeExit (raw (written next p v) (pc+1) ws)) at step
      rw [observeLive ((readyWritten live p v).raw (pc+1) ws)] at step
      rw [if_pos enough,observeLive live] at high
      have live1 := live.deduct w.length.cost
      have live2 := live1.deduct w.address.cost
      have exitCap : (w.offset::w.count::ws).length+w.action.op.pushArity ≤ 1024+w.action.op.popArity := by
        cases w.action <;> change ws.length+1+1+0 ≤ 1024+2 <;> omega
      have endAt := returned (d := d) (ks := ks) (cut := sc.cut) w.action p w.offset w.count v ws
        w.cover w.site exitCap live2 (show fits _ p from fitsExpanded s p) arg value
      have two := throughPush w.address p v (w.count::ws) live1 (by change ws.length+1+1 ≤ 1024; omega) endAt
      have one := throughPush w.length p v ws live (by omega) two
      exact Open.join ⟨0,Steps.one step⟩ (scopes high ⟨0,Steps.one (afterFee live)⟩) one
    · rw [if_neg enough] at low high
      have step := lowStep ready low
      rw [instructionEvents ready site] at step
      change reference.step lo = some (fault lo,[] ++ observeExit (fault s)) at step
      exact Open.join ⟨0,Steps.one step⟩ ⟨0,Steps.one high⟩ (Open.done (ready.raw pc _).faultDone ready.faultDone)

end Decompiler.High.Flow.WordResult
