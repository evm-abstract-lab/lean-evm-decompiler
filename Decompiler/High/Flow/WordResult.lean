import Decompiler.High.Flow.Exit
import Decompiler.High.Flow.Stack

namespace Decompiler.High.Flow.WordResult
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

private def data (v : UInt256) := IR.be32 v

private def written (s : State) (p v : UInt256) : State :=
  {s with memory := MachineState.writeBytes s.memory (data v) p.toNat}

private theorem readyWritten {src s} (r : Ready src s) (p v : UInt256) : Ready src (written s p v) :=
  ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

private theorem wordAt (s : State) (p v : UInt256) :
    MachineState.readPadded (written s p v).memory p.toNat 32 = data v := by
  have size : (data v).size = 32 := Proof.Memory.be32_size v
  change MachineState.readPadded (MachineState.writeBytes s.memory (data v) p.toNat) p.toNat 32 = _
  rw [Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (by omega),Nat.sub_self]
  apply Proof.Memory.bytes_ext (by simp [size])
  intro i hi
  have bound : i < 32 := by simpa using hi
  rw [Proof.Memory.read_byte _ _ _ _ bound, Nat.zero_add]

private def active (s : State) (p : UInt256) :=
  MachineState.activeWordsAfter s.activeWords.toNat p.toNat 32

private theorem active_fits (s : State) (p : UInt256) : active s p < UInt256.size := by
  have old : s.activeWords.toNat < UInt256.size := s.activeWords.val.isLt
  have off : p.toNat < UInt256.size := p.val.isLt
  have large : 64 < UInt256.size := by decide
  simp only [active,MachineState.activeWordsAfter,show (32 : Nat) ≠ 0 by decide,if_false,Nat.max_lt]
  omega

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
  rw [charge,q]
  simp only [Option.pure_def]
  by_cases ok : storeCost s p ≤ s.gasAvailable <;> simp [pay,ok,expanded,fault,machine]

private theorem sourceStore (s : State) (pc p v : UInt256) (rest : List UInt256) :
    runOp .MSTORE (raw s pc (p::v::rest)) none =
      if storeCost s p ≤ s.gasAvailable then raw (written (expanded s p) p v) (pc+1) rest
      else fault (raw s pc (p::v::rest)) := by
  let lo := raw s pc (p::v::rest)
  unfold runOp
  have gas : Gas.baseCost .Osaka .MSTORE = 3 := rfl
  rw [gas]
  dsimp only
  by_cases base : 3 ≤ s.gasAvailable
  · rw [dif_pos (show 3 ≤ lo.gasAvailable from base)]
    change DecompilerBase.Formal.finish lo
      ((stepF.stackMemFlow lo (lo.consumeGas 3 _) .MSTORE)) = _
    simp only [stepF.stackMemFlow,show lo.stack = p::v::rest from rfl]
    unfold chargeMem
    by_cases paid : storeCost s p ≤ s.gasAvailable
    · have enough : (lo.consumeGas 3 base).canExpandMemory p.toNat 32 := by
        change MachineState.memExpansionDelta s.activeWords.toNat p.toNat 32 ≤ s.gasAvailable-3
        unfold storeCost at paid; omega
      rw [dif_pos enough,if_pos paid]
      simp [DecompilerBase.Formal.finish,MachineState.mstore,State.consumeMemExp,State.consumeGas,
        raw,lo,written,expanded,storeCost,active,data,IR.be32,MachineState.memExpansionDelta,Nat.sub_sub]
      rfl
    · have short : ¬ (lo.consumeGas 3 base).canExpandMemory p.toNat 32 := by
        change ¬ MachineState.memExpansionDelta s.activeWords.toNat p.toNat 32 ≤ s.gasAvailable-3
        unfold storeCost at paid; omega
      rw [dif_neg short,if_neg paid]; rfl
  · have short : ¬ storeCost s p ≤ s.gasAvailable := by unfold storeCost; omega
    rw [dif_neg (show ¬ 3 ≤ lo.gasAvailable from base),if_neg short]; rfl

private theorem paidRange (s : State) (p n : Nat)
    (same : MachineState.activeWordsAfter s.activeWords.toNat p n = s.activeWords.toNat)
    (can : s.canExpandMemory p n) : s.consumeMemExp p n can = s := by
  have words : UInt256.ofNat s.activeWords.toNat = s.activeWords := by unfold UInt256.ofNat UInt256.toNat; simp
  simp [State.consumeMemExp,State.consumeGas,same,words]

private theorem terminalState (a : Exit) (s : State) (pc p v : UInt256) (rest : List UInt256)
    (enough : fits s p) :
    Exit.complete a (raw (written s p v) pc (p::32::rest)) p 32 rest =
      {raw (written s p v) pc rest with halt := a.halt,hReturn := data v} := by
  let lo := raw (written s p v) pc (p::32::rest)
  have zero : MachineState.memExpansionDelta lo.activeWords.toNat p.toNat 32 = 0 := by
    change MachineState.memCost (MachineState.activeWordsAfter s.activeWords.toNat p.toNat 32) - _ = 0
    rw [enough]; exact Nat.sub_self _
  have supported : lo.canExpandMemory p.toNat 32 := by change MachineState.memExpansionDelta _ _ _ ≤ _; rw [zero]; omega
  have supported' : (raw (written s p v) pc (p::32::rest)).canExpandMemory p.toNat (32 : UInt256).toNat := supported
  unfold Exit.complete
  have unchanged : lo.consumeMemExp p.toNat (32 : UInt256).toNat supported' = lo :=
    paidRange lo p.toNat (32 : UInt256).toNat (show MachineState.activeWordsAfter lo.activeWords.toNat p.toNat (32 : UInt256).toNat = lo.activeWords.toNat from enough) supported'
  rw [dif_pos supported',unchanged]
  change {raw (written s p v) pc rest with halt := a.halt,hReturn := MachineState.readPadded (written s p v).memory p.toNat 32} = _
  rw [wordAt]

private def payload (value : Arg) : Expr := .apply "pack_bytes" [.uint 256] [value.expr]

private theorem packWord (v : UInt256) :
    pureValues "pack_bytes" [.uint 256] [.uint v] = some [.bytes (data v).data.toList] := by
  change (do let xs ← Layout.packBytes [.uint 256] [.uint v]; pure [Scalar.bytes xs]) = _
  simp [Layout.packBytes,Layout.packField,Layout.validBytes,Field.validByte,Field.width,Field.raw,
    Scalar.numeric,data,IR.be32,guard]

private theorem payloadValue {d : Document} {src s env ks} (ready : Ready src s)
    (arg : Arg) (v : UInt256) (val : arg.word env = some v) :
    Silent d (machine s env ks (.eval (payload arg))) (machine s env ks (.values [.bytes (data v).data.toList])) := by
  let target := Target.prim "pack_bytes" [.uint 256]
  have enter : d.step (machine s env ks (.eval (payload arg))) =
      some (machine s env ks (.args target [] [arg.expr]),[]) := liveStep ready rfl
  have inputs : arguments env [arg] = some [v] := by rw [arguments_cons,val]; rfl
  have args := args_eval (d := d) (ks := ks) ready target [arg] [v] [] inputs
  have output : d.step (machine s env ks (.args target [.uint v] [])) =
      some (machine s env ks (.values [.bytes (data v).data.toList]),[]) := by
    apply liveStep ready
    change (do let vs ← pureValues "pack_bytes" [.uint 256] [.uint v]
               pure (machine s env ks (.values vs),[])) = _
    rw [packWord]; rfl
  exact (Silent.one enter).then (args.then (Silent.one output))

private theorem returned {d : Document} {cut src pc s env ks} (a : Exit) (p v : UInt256) (rest : List UInt256)
    (site : Valid src pc a.op none) (cap : (p::32::rest).length+a.op.pushArity ≤ 1024+a.op.popArity)
    (ready : Ready src s) (enough : fits s p) (arg : Arg) (value : arg.word env = some v) :
    Open d cut (raw (written s p v) pc (p::32::rest))
      (machine s env ks (.eval (.apply a.bytesName [] [payload arg]))) := by
  let lo := raw (written s p v) pc (p::32::rest)
  let ending := {raw (written s p v) pc rest with halt := a.halt,hReturn := data v}
  let hi := {s with halt := a.halt,hReturn := data v}
  have r := readyWritten ready p v
  have low : Osaka.next lo = ending := ((instruction r site cap).trans
    (a.windowStep (written s p v) pc p 32 rest)).trans (terminalState a s pc p v rest enough)
  have events : observe lo ending = observeExit hi := by rw [instructionEvents r site]; cases a <;> rfl
  have step := lowStep r low
  change reference.step lo = some (ending,observe lo ending) at step
  rw [events] at step
  let t := Target.prim a.bytesName []
  have enter : d.step (machine s env ks (.eval (.apply a.bytesName [] [payload arg]))) =
      some (machine s env ks (.args t [] [payload arg]),[]) := liveStep ready rfl
  have take : d.step (machine s env ks (.args t [] [payload arg])) =
      some (machine s env (.collect t [] []::ks) (.eval (payload arg)),[]) := liveStep ready rfl
  have give : d.step (machine s env (.collect t [] []::ks) (.values [.bytes (data v).data.toList])) =
      some (machine s env ks (.args t [.bytes (data v).data.toList] []),[]) := liveStep ready rfl
  have primitive : EntersPrimitive a.bytesName := by cases a <;> intro _ _ _ _ _ <;> rfl
  have nativeOut : native a.bytesName [.bytes (data v).data.toList] s = some (hi,[],observeExit hi) := by
    have same : (⟨(data v).data.toList.toArray⟩ : ByteArray) = data v := by simp
    cases a <;> change some (_,[],observeExit _) = some (_,[],observeExit _) <;> rw [same] <;> rfl
  have finish := nativeStep (d := d) (env := env) (ks := ks) ready primitive nativeOut (show hi.callStack = [] from ready.top)
  have done : hi.isDone = true := by cases a <;> simp [hi,Exit.halt,State.isDone,State.isHalted,State.isRunning,ready.top]
  have lowDone : ending.isDone = true := by cases a <;> exact done
  exact Open.join ⟨0,Steps.one step⟩ (scopes enter (scopes take
    ((payloadValue (ks := .collect t [] []::ks) ready arg v value).finish (scopes give ⟨0,Steps.one finish⟩))))
    (Open.done lowDone done)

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

private def pushAt? (src : ByteArray) (pc w : UInt256) : Option (PushStep src pc w) := do
  let (.Push op,imm) ← DecompilerBase.Formal.decode src pc.toNat | none
  if site : Valid src pc (.Push op) imm then
    if zero : op.width.val = 0 then
      if same : w = 0 then return ⟨op,imm,1,site,by simp [zero,same]⟩ else none
    else
      match h : imm with
      | some (x,n) =>
        if same : x = w then return ⟨op,imm,n+1,site,by simp [zero,h,same]⟩ else none
      | none => none
  else none

structure Window (src : ByteArray) (pc p : UInt256) where
  length : PushStep src (pc+1) 32
  address : PushStep src ((pc+1)+UInt256.ofNat length.width) p
  action : Exit
  site : Valid src (((pc+1)+UInt256.ofNat length.width)+UInt256.ofNat address.width) action.op none

def window? (src : ByteArray) (pc p : UInt256) : Option (Window src pc p) := do
  let size ← pushAt? src (pc+1) 32
  let pos ← pushAt? src ((pc+1)+UInt256.ofNat size.width) p
  let last := ((pc+1)+UInt256.ofNat size.width)+UInt256.ofNat pos.width
  let action : Exit := if src[last.toNat]? == some 0xf3 then .returned else .reverted
  if site : Valid src last action.op none then return ⟨size,pos,action,site⟩ else none

/-- The last write covers the entire observed byte range. Charge expansion
    and the two source pushes, then return or revert with the word encoder.
    No initial-memory, caller or gas assumption is used. -/
def lift {src pc p port} (w : Window src pc p) (arg : Arg) (rest : List Arg)
    (site : Valid src pc .MSTORE none) (cap : rest.length+2 ≤ 1024) : Region src pc (.literal p::arg::rest) port where
  body := .meter [memoryFee p] (.meter [.fixed w.length.cost] (.meter [.fixed w.address.cost]
    (.apply w.action.bytesName [] [payload arg])))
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
    let last := Expr.apply w.action.bytesName [] [payload arg]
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
      have exitCap : (p::(32 : UInt256)::ws).length+w.action.op.pushArity ≤ 1024+w.action.op.popArity := by
        cases w.action <;> change ws.length+1+1+0 ≤ 1024+2 <;> omega
      have endAt := returned (d := d) (ks := ks) (cut := sc.cut) w.action p v ws w.site exitCap live2
        (show fits _ p from fitsExpanded s p) arg value
      have two := throughPush w.address p v (32::ws) live1 (by change ws.length+1+1 ≤ 1024; omega) endAt
      have one := throughPush w.length p v ws live (by omega) two
      exact Open.join ⟨0,Steps.one step⟩ (scopes high ⟨0,Steps.one (afterFee live)⟩) one
    · rw [if_neg enough] at low high
      have step := lowStep ready low
      rw [instructionEvents ready site] at step
      change reference.step lo = some (fault lo,[] ++ observeExit (fault s)) at step
      exact Open.join ⟨0,Steps.one step⟩ ⟨0,Steps.one high⟩ (Open.done (ready.raw pc _).faultDone ready.faultDone)

end Decompiler.High.Flow.WordResult
