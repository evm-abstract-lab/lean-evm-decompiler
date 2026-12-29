import Decompiler.High.Flow.ByteValues

/-!
Each transfer takes a snapshot of the source bytes before overlaying the
destination. The resource checkpoint accounts for both ranges of MCOPY,
the return data bound and cold account access.
-/
namespace Decompiler.High.Flow.Transfers
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

private inductive Origin (α : Type) where
  | calldata | code | buffer | returndata | account (owner : α)

private def Origin.op {α} : Origin α → Operation
  | .calldata => .CALLDATACOPY
  | .code => .CODECOPY
  | .buffer => .MCOPY
  | .returndata => .RETURNDATACOPY
  | .account _ => .EXTCODECOPY

private def Origin.args {α} (x : Origin α) (dst pos len : α) (rest : List α) : List α :=
  match x with
  | .account owner => owner::dst::pos::len::rest
  | _ => dst::pos::len::rest

private def Origin.data (x : Origin UInt256) (s : State) : ByteArray :=
  match x with
  | .calldata => s.executionEnv.calldata
  | .code => s.executionEnv.code
  | .buffer => s.memory
  | .returndata => s.returnData
  | .account a => (s.accountMap (.ofUInt256 a)).code

private def Origin.read (x : Origin UInt256) (s : State) : State :=
  match x with
  | .account a => {s with substate := s.substate.addAccessedAccount (.ofUInt256 a)}
  | _ => s

private def Origin.write (x : Origin UInt256) (s : State) (dst pos len : UInt256) : State :=
  let part := MachineState.readPadded (x.data s) pos.toNat len.toNat
  {x.read s with memory := MachineState.writeBytes s.memory part dst.toNat}

private def Origin.words (x : Origin UInt256) (s : State) (dst pos len : UInt256) : Nat :=
  let toWords := MachineState.activeWordsAfter s.activeWords.toNat dst.toNat len.toNat
  match x with
  | .buffer => MachineState.activeWordsAfter toWords pos.toNat len.toNat
  | _ => toWords

private def Origin.dynamic (x : Origin UInt256) (s : State) (len : UInt256) : Nat :=
  match x with
  | .account a => Gas.copyWordCost len + Gas.accountColdSurcharge s (.ofUInt256 a)
  | _ => Gas.copyWordCost len

private def invalid (s : State) : State := {s with halt := .Exception .InvalidMemoryAccess}

private def Origin.outside (x : Origin UInt256) (s : State) (pos len : UInt256) : Bool :=
  match x with
  | .returndata => decide (pos.toNat + len.toNat > s.returnData.size)
  | _ => false

/-- The reference handler checks the base cost, the return window (if
    applicable), expansion and the dynamic fee in this order. Every error
    is reported against the original frame. -/
private def staged (s : State) (base words dyn : Nat) (bad : Bool)
    (success failure : State → State) : State :=
  let expansion := MachineState.memCost words - MachineState.memCost s.activeWords.toNat
  if base ≤ s.gasAvailable then
    if bad then failure (invalid s)
    else if expansion ≤ s.gasAvailable - base then
      if dyn ≤ s.gasAvailable - base - expansion then
        success {s with gasAvailable := s.gasAvailable - base - expansion - dyn,
                        activeWords := .ofNat words}
      else failure (fault s)
    else failure (fault s)
  else failure (fault s)

private def checkpoint (s : State) (base words dyn : Nat) (bad : Bool) : State :=
  if base ≤ s.gasAvailable ∧ bad then invalid s
  else pay s (base + (MachineState.memCost words - MachineState.memCost s.activeWords.toNat) + dyn) words

private theorem staged_eq (s : State) (base words dyn : Nat) (bad : Bool)
    (success failure : State → State) (live : s.halt = .Running) :
    staged s base words dyn bad success failure =
      let t := checkpoint s base words dyn bad
      if t.isRunning then success t else failure t := by
  dsimp only [staged,checkpoint]
  generalize MachineState.memCost words - MachineState.memCost s.activeWords.toNat = delta
  by_cases initial : base ≤ s.gasAvailable
  · by_cases outside : bad
    · rw [ite_eq_left initial,ite_eq_left outside,ite_eq_left (And.intro initial outside)]
      rfl
    · have checked : ¬(base ≤ s.gasAvailable ∧ bad) := fun h => outside h.2
      rw [ite_eq_left initial,ite_eq_right outside,ite_eq_right checked]
      by_cases paid : base + delta + dyn ≤ s.gasAvailable
      · have expanded : delta ≤ s.gasAvailable - base := by omega
        have copied : dyn ≤ s.gasAvailable - base - delta := by omega
        rw [ite_eq_left expanded,ite_eq_left copied,pay,ite_eq_left paid]
        simp [State.isRunning,live,Nat.sub_sub]
      · rw [pay,ite_eq_right paid]
        by_cases expanded : delta ≤ s.gasAvailable - base
        · have short : ¬dyn ≤ s.gasAvailable - base - delta := by omega
          rw [ite_eq_left expanded,ite_eq_right short]
          rfl
        · rw [ite_eq_right expanded]
          rfl
  · have short : ¬base + delta + dyn ≤ s.gasAvailable := by omega
    have failed : ¬(base ≤ s.gasAvailable ∧ bad) := fun h => initial h.1
    rw [ite_eq_right initial,ite_eq_right failed,pay,ite_eq_right short]
    rfl

/-- Split on the check in the schedule, then reduce the corresponding
    dependent gas check in the reference handler. -/
private theorem stage_if {p : Prop} [Decidable p] {s t u : State}
    (yes : p → s = t) (no : ¬p → s = u) : s = if p then t else u := by
  split
  · exact yes ‹_›
  · exact no ‹_›

private theorem source_stages (x : Origin UInt256) (s : State) (pc dst pos len : UInt256)
    (rest : List UInt256) :
    runOp x.op (raw s pc (x.args dst pos len rest)) none =
      staged s (Gas.baseCost .Osaka x.op) (x.words s dst pos len) (x.dynamic s len)
        (x.outside s pos len) (fun t => raw (x.write t dst pos len) (pc+1) rest)
        (fun t => raw t pc (x.args dst pos len rest)) := by
  cases x <;>
    simp only [runOp,Origin.op,Origin.args,Origin.words,Origin.dynamic,Origin.outside,
      staged,raw,callOperation,Operation.CALLDATACOPY,Operation.CODECOPY,Operation.MCOPY,
      Operation.RETURNDATACOPY,Operation.EXTCODECOPY,stepF.env,stepF.stackMemFlow,
      chargeMem,chargeMem2,State.canExpandMemory,State.canExpandMemory2,
      MachineState.memExpansionDelta,MachineState.memExpansionDelta2,
      State.consumeMemExp,State.consumeMemExp2,State.consumeGas,Gas.accountColdSurcharge,decide_eq_true_eq,
      Bool.false_eq_true,ite_false,dite_eq_ite] <;>
    repeat' first
      | rfl
      | apply stage_if <;> intro h <;> simp only [h,↓reduceDIte,↓reduceIte]

private def Origin.payment (x : Origin UInt256) (s : State) (dst pos len : UInt256) : State :=
  checkpoint s (Gas.baseCost .Osaka x.op) (x.words s dst pos len) (x.dynamic s len) (x.outside s pos len)

private theorem source {src s} (r : Ready src s) (x : Origin UInt256) (pc dst pos len : UInt256)
    (rest : List UInt256) :
    runOp x.op (raw s pc (x.args dst pos len rest)) none =
      let t := x.payment s dst pos len
      if t.isRunning then raw (x.write t dst pos len) (pc+1) rest
      else raw t pc (x.args dst pos len rest) := by
  rw [source_stages,staged_eq _ _ _ _ _ _ _ r.running]
  rfl

/-- Exact one-step equation for clients specializing a CODECOPY followed
    by a read of the resulting byte value. -/
theorem codeStep {src s} (r : Ready src s) (pc dst pos len : UInt256) (rest : List UInt256) :
    let cost := 3 + MachineState.memExpansionDelta s.activeWords.toNat dst.toNat len.toNat + Gas.copyWordCost len
    let words := MachineState.activeWordsAfter s.activeWords.toNat dst.toNat len.toNat
    let t := {s with gasAvailable := s.gasAvailable - cost,activeWords := UInt256.ofNat words}
    let part := MachineState.readPadded src pos.toNat len.toNat
    let lo := raw s pc (dst::pos::len::rest)
    runOp .CODECOPY lo none =
      if cost ≤ s.gasAvailable then
        raw {t with memory := MachineState.writeBytes s.memory part dst.toNat} (pc+1) rest
      else fault lo := by
  have eq := source r .code pc dst pos len rest
  simp only [Origin.op,Origin.args,Origin.payment,Origin.outside,Origin.dynamic,Origin.words,
    checkpoint,Bool.false_eq_true,and_false,ite_false,show Gas.baseCost .Osaka .CODECOPY = 3 from rfl,
    pay] at eq
  dsimp only
  unfold MachineState.memExpansionDelta
  rw [eq]
  split
  · simp only [State.isRunning, r.running,ite_true,Origin.write,Origin.data,r.code]; rfl
  · rfl

private theorem payment_result {src s} (r : Ready src s) (x : Origin UInt256) (dst pos len : UInt256) :
    let t := x.payment s dst pos len
    (Ready src t ∧ x.outside t pos len = false) ∨ t.isDone = true := by
  unfold Origin.payment checkpoint pay
  split
  · right; simp [invalid,State.isDone,State.isHalted,State.isRunning,r.top]
  · split
    · rename_i checked paid
      have base : Gas.baseCost .Osaka x.op ≤ s.gasAvailable := by omega
      have within : x.outside s pos len = false :=
        Bool.eq_false_iff.mpr (fun outside => checked ⟨base,outside⟩)
      refine .inl ⟨⟨r.running,r.top,r.code,r.osaka,r.inactive⟩,?_⟩
      cases x <;> exact within
    · right; simp [State.isDone,State.isHalted,State.isRunning,r.top]

private inductive Resolves (env : Locals) : Origin Arg → Origin UInt256 → Prop where
  | calldata : Resolves env .calldata .calldata
  | code : Resolves env .code .code
  | buffer : Resolves env .buffer .buffer
  | returndata : Resolves env .returndata .returndata
  | account {arg addr} (h : Arg.word env arg = some addr) : Resolves env (.account arg) (.account addr)

private theorem split_arg {env a rest vs} (h : arguments env (a::rest) = some vs) :
    ∃ v ws, a.word env = some v ∧ arguments env rest = some ws ∧ vs = v::ws := by
  rw [arguments_cons] at h
  cases av : a.word env <;> simp [av] at h
  cases rv : arguments env rest <;> simp [rv] at h
  exact ⟨_,_,rfl,rfl,h.symm⟩

private theorem decode_origin {env x dst pos len rest vs}
    (h : arguments env (Origin.args x dst pos len rest) = some vs) :
    ∃ y ws, Resolves env x y ∧ arguments env (dst::pos::len::rest) = some ws ∧
      ∀ d p n tail, ws = d::p::n::tail → vs = y.args d p n tail := by
  cases x with
  | account arg =>
    obtain ⟨v,ws,av,rv,rfl⟩ := split_arg h
    exact ⟨_,ws,.account av,rv,by rintro _ _ _ _ rfl; rfl⟩
  | calldata => exact ⟨_,vs,.calldata,h,fun _ _ _ _ e => e⟩
  | code => exact ⟨_,vs,.code,h,fun _ _ _ _ e => e⟩
  | buffer => exact ⟨_,vs,.buffer,h,fun _ _ _ _ e => e⟩
  | returndata => exact ⟨_,vs,.returndata,h,fun _ _ _ _ e => e⟩

private def Origin.expr : Origin Arg → Expr
  | .calldata => .apply "evm.calldata" [] []
  | .code => .apply "evm.code" [] []
  | .buffer => .buffer
  | .returndata => .apply "evm.returndata" [] []
  | .account a => .apply "evm.accountCode" [] [a.expr]

private def Origin.fee (x : Origin Arg) (dst pos len : Arg) : Fee :=
  let d := Bytes.operand dst
  let p := Bytes.operand pos
  let n := Bytes.operand len
  match x with
  | .buffer => .ranges 3 d p n 3
  | .returndata => .returnRange 3 d p n 3
  | .account a => .accountRange 100 (Bytes.operand a) d n 3
  | _ => .memory 3 d n 3

private theorem charge_eq {env x y dst pos len d p n} (s : State) (h : Resolves env x y)
    (toWord : Arg.word env dst = some d) (fromWord : Arg.word env pos = some p)
    (count : Arg.word env len = some n) :
    charge env s (x.fee dst pos len) = some (y.payment s d p n) := by
  have toOff := Bytes.resolve toWord
  have fromOff := Bytes.resolve fromWord
  have size := Bytes.resolve count
  have fits := Bytes.bound s.activeWords.toNat d n s.activeWords.val.isLt
  have fitsBoth := Bytes.bound _ p n fits
  have q : (Fee.memory 3 (Bytes.operand dst) (Bytes.operand len) 3).quote env s.activeWords.toNat =
      some (3 + MachineState.memExpansionDelta s.activeWords.toNat d.toNat n.toNat + Gas.copyWordCost n,
        MachineState.activeWordsAfter s.activeWords.toNat d.toNat n.toNat) := by
    simp [Fee.quote,toOff,size,guard,fits,Gas.copyWordCost]
  cases h <;> simp only [Origin.fee,Origin.payment,Origin.op,Origin.words,Origin.dynamic,
    Origin.outside,checkpoint,Bool.false_eq_true,and_false,ite_false,decide_eq_true_eq]
  · exact charge_of_quote q
  · exact charge_of_quote q
  · apply charge_of_quote
    simp [Fee.quote,toOff,fromOff,size,guard,fitsBoth,Gas.copyWordCost,
      show Gas.baseCost .Osaka .MCOPY = 3 from rfl]
  · exact charge_returnRange toOff fromOff size fits
  · rename_i arg addr val
    rw [← Nat.add_assoc]
    exact charge_accountRange (Bytes.resolve val) toOff size fits

private theorem ready_read {src s} (r : Ready src s) (x : Origin UInt256) :
    Ready src (x.read s) := by
  cases x <;> exact ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

private theorem ready_replace {src s} (r : Ready src s) (bytes : ByteArray) :
    Ready src {s with memory := bytes} := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

private theorem ready_write {src s} (r : Ready src s) (x : Origin UInt256) (d p n : UInt256) :
    Ready src (x.write s d p n) :=
  ready_replace (ready_read r x) (MachineState.writeBytes s.memory
    (MachineState.readPadded (x.data s) p.toNat n.toNat) d.toNat)

/-- In particular, reading external code warms the account once. Evaluation
    of the enclosing slice and overlay uses that resulting world. -/
private theorem read_steps {doc src s env x y} (r : Ready src s) (h : Resolves env x y) :
    ∀ ks, Silent doc (machine s env ks (.eval x.expr))
      (machine (y.read s) env ks (.values [Bytes.snapshot (y.data s)])) := by
  cases h with
  | calldata => exact Bytes.calldata r
  | code => exact Bytes.code r
  | buffer => exact Bytes.buffer r
  | returndata => exact Bytes.returndata r
  | @account arg addr val =>
    intro ks
    have inputs : arguments env [arg] = some [addr] := by rw [arguments_cons,val]; rfl
    have invoke : EntersPrimitive "evm.accountCode" := by intro _ _ _ _ _; rfl
    let a := Origin.account addr
    have result : native "evm.accountCode" [.uint addr] s =
        some (a.read s,[Bytes.snapshot (a.data s)],[]) := rfl
    exact (primArgs r "evm.accountCode" inputs).then (Silent.one (nativeStep r invoke result r.top))

private def Origin.body (x : Origin Arg) (dst pos len : Arg) : Expr :=
  Bytes.put dst (match x with
    | .returndata => Bytes.strictSlice x.expr pos len
    | _ => Bytes.slice x.expr pos len)

private theorem write_steps {doc src s env x y dst pos len d p n ks}
    (r : Ready src s) (h : Resolves env x y)
    (toWord : Arg.word env dst = some d) (fromWord : Arg.word env pos = some p)
    (count : Arg.word env len = some n) (within : y.outside s p n = false) :
    Silent doc (machine s env ks (.eval (x.body dst pos len)))
      (machine (y.write s d p n) env ks (.values [.unit])) := by
  have padded := Bytes.put_steps (d := doc) (ks := ks) r (ready_read r y) toWord
    (Bytes.slice_steps r (ready_read r y) (read_steps r h) fromWord count)
  cases h with
  | returndata =>
    have inside : p.toNat + n.toNat ≤ s.returnData.size := by
      simpa [Origin.outside] using within
    exact Bytes.put_eval r toWord (Bytes.strictSlice_eval r (Bytes.returndata r) fromWord count inside)
  | _ => exact padded

private theorem meter_step {doc : Document} {src s env ks fee t e}
    (r : Ready src s) (charged : charge env s fee = some t) :
    doc.step (machine s env ks (.eval (.meter [fee] e))) =
      some (machine t env ks (.eval (.meter [] e)),observeExit t) := by
  apply liveStep r
  change (do let v ← charge env s fee
             some (machine v env ks (.eval (.meter [] e)),observeExit v)) = _
  rw [charged]; rfl

/-- Specialization for forwarding a slice of the last result. The source
    performs the copy. The target keeps the bytes as a value and the
    caller must prove every subsequent use against the written image. -/
theorem returnCopy {src pc d s env ks port len n} (rest : List UInt256)
    (site : Valid src pc .RETURNDATACOPY none) (room : rest.length ≤ 1024)
    (r : Ready src s) (amount : Arg.word env len = some n)
    (sc : Scope src port d) (body : Expr)
    (resume : ∀ t, Ready src t → t.returnData = s.returnData → n.toNat ≤ t.returnData.size →
      let part := MachineState.readPadded t.returnData 0 n.toNat
      let out := {t with memory := MachineState.writeBytes t.memory part 0}
      Open d sc.cut (raw out (pc+1) rest) (machine t env ks (.eval body))) :
    Open d sc.cut (raw s pc (0::0::n::rest))
      (machine s env ks (.eval (meterFirst (.returnRange 3 (.const 0) (.const 0)
        (Bytes.operand len) 3) body))) := by
  let ret : Origin UInt256 := .returndata
  let fee := (Origin.returndata : Origin Arg).fee (.literal 0) (.literal 0) len
  let t := ret.payment s 0 0 n
  have cap : (0::0::n::rest).length + Operation.RETURNDATACOPY.pushArity ≤
      1024 + Operation.RETURNDATACOPY.popArity := by
    change rest.length+1+1+1+0 ≤ 1024+3
    omega
  have low := lowStep r ((instruction r site cap).trans (source r ret pc 0 0 n rest))
  have quiet : ∀ x y, operationEvents .RETURNDATACOPY x y = [] := fun _ _ => rfl
  rw [instructionEvents r site,quiet,List.nil_append] at low
  have zero : Arg.word env (.literal 0) = some 0 := rfl
  have cost : charge env s fee = some t := charge_eq s .returndata zero zero amount
  have enter := enterFee (d := d) (env := env) (ks := ks) r fee body
  have high := firstStep r (meter_step (doc := d) (ks := feeStack body ks) (e := feeOperand body) r cost)
  dsimp only at low
  rcases payment_result r ret 0 0 n with ⟨live,within⟩ | ended
  · have running : t.isRunning = true := by simp [t,State.isRunning,live.running]
    have same : t.returnData = s.returnData := by
      unfold t Origin.payment checkpoint pay
      split <;> try rfl
      split <;> rfl
    have fits : n.toNat ≤ t.returnData.size := by
      simpa [Origin.outside,ret,show (0 : UInt256).toNat = 0 from rfl] using within
    have next := ready_write live ret 0 0 n
    rw [ite_eq_left running,observeLive (next.raw _ rest)] at low
    rw [observeLive live] at high
    exact Open.join ⟨0,Steps.one low⟩ (enter.finish ⟨0,Steps.one high⟩)
      (resumeFee live sc (next.raw (pc+1) rest).live body (resume t live same fits))
  · have halted : ¬t.isRunning = true := by
      intro running
      change t.isDone = true at ended
      simp [State.isDone,State.isHalted,running] at ended
    rw [ite_eq_right halted] at low
    exact Open.join ⟨0,Steps.one low⟩ (enter.finish ⟨0,Steps.one high⟩) (Open.done ended ended)

private def liftWith {src pc port} (x : Origin Arg) (dst pos len : Arg) (rest : List Arg)
    (site : Valid src pc x.op none)
    (cap : (x.args dst pos len rest).length + x.op.pushArity ≤ 1024 + x.op.popArity)
    (bodyAfter : Expr)
    (resumeAt : ∀ doc t env ks ws y d p n, Ready src t → Resolves env x y →
      Arg.word env dst = some d → Arg.word env pos = some p → Arg.word env len = some n →
      Ready src (y.write t d p n) → arguments env rest = some ws →
      ∀ sc : Scope src port doc, sc.valid env ks →
        Open doc sc.cut (raw (y.write t d p n) (pc+1) ws) (machine (y.write t d p n) env ks (.eval bodyAfter))) :
    Region src pc (x.args dst pos len rest) port where
  body := .seq (.meter [x.fee dst pos len] (x.body dst pos len)) bodyAfter
  closes := by
    intro doc s env ks vs r input sc inside
    have actual := instruction r site (argLength input ▸ cap)
    obtain ⟨y,ws,h,vals,stack⟩ := decode_origin input
    obtain ⟨d,_,toWord,more,rfl⟩ := split_arg vals
    obtain ⟨p,_,fromWord,last,rfl⟩ := split_arg more
    obtain ⟨n,remaining,count,keep,rfl⟩ := split_arg last
    have args := stack d p n remaining rfl
    subst vs
    have same : x.op = y.op := by cases h <;> rfl
    rw [same] at actual site
    have low := lowStep r (actual.trans (source r y pc d p n remaining))
    have quiet : ∀ u v, operationEvents y.op u v = [] := by cases y <;> intros <;> rfl
    rw [instructionEvents r site,quiet,List.nil_append] at low
    let t := y.payment s d p n
    let k := Kont.next bodyAfter
    let body := x.body dst pos len
    let operation := Expr.meter [x.fee dst pos len] body
    have enter : doc.step (machine s env ks (.eval (.seq operation bodyAfter))) =
        some (machine s env (k::ks) (.eval operation),[]) := liveStep r rfl
    have high := meter_step (doc := doc) (ks := k::ks) (e := body) r
      (charge_eq s h toWord fromWord count)
    dsimp only at low
    rcases payment_result r y d p n with ⟨live,within⟩ | ended
    · have running : t.isRunning = true := by simp [t,State.isRunning,live.running]
      let out := y.write t d p n
      have next : Ready src out := ready_write live y d p n
      rw [ite_eq_left running,observeLive (next.raw (pc+1) remaining)] at low
      rw [observeLive live] at high
      have write := write_steps (doc := doc) (ks := k::ks) live h toWord fromWord count within
      have resume : doc.step (machine out env (k::ks) (.values [.unit])) =
          some (machine out env ks (.eval bodyAfter),[]) := liveStep next rfl
      exact Open.join ⟨0,Steps.one low⟩ (scopes enter (scopes high
        (scopes (afterFee live) (write.finish ⟨0,Steps.one resume⟩))))
        (resumeAt doc t env ks remaining y d p n live h toWord fromWord count next keep sc inside)
    · have halted : ¬t.isRunning = true := by
        intro running
        change t.isDone = true at ended
        simp [State.isDone,State.isHalted,running] at ended
      rw [ite_eq_right halted] at low
      exact Open.join ⟨0,Steps.one low⟩ (scopes enter ⟨0,Steps.one high⟩) (Open.done ended ended)

private def lift {src pc port} (x : Origin Arg) (dst pos len : Arg) (rest : List Arg)
    (site : Valid src pc x.op none)
    (cap : (x.args dst pos len rest).length + x.op.pushArity ≤ 1024 + x.op.popArity)
    (tail : Region src (pc+1) rest port) : Region src pc (x.args dst pos len rest) port :=
  liftWith x dst pos len rest site cap tail.body
    (fun doc _ env ks ws _ _ _ _ _ _ _ _ _ => tail.closes doc _ env ks ws)

/-- Hand the next step the actual image written by a constant CODECOPY.
    The previous bytes outside the copied range remain unconstrained. -/
def codeThen {src pc port} (dst pos len : UInt256) (rest : List Arg)
    (site : Valid src pc .CODECOPY none) (room : rest.length ≤ 1024)
    (body : Expr)
    (resumeAt : ∀ doc s env ks ws, Ready src s → arguments env rest = some ws →
      ∀ old, s.memory = MachineState.writeBytes old (MachineState.readPadded src pos.toNat len.toNat) dst.toNat →
      ∀ sc : Scope src port doc, sc.valid env ks →
        Open doc sc.cut (raw s (pc+1) ws) (machine s env ks (.eval body))) :
    Region src pc (.literal dst::.literal pos::.literal len::rest) port :=
  liftWith .code (.literal dst) (.literal pos) (.literal len) rest site
    (by change rest.length+1+1+1+0 ≤ 1024+3; omega) body (by
      intro doc t env ks ws y d p n live h writeAt fromAt size next read
      cases h
      cases writeAt; cases fromAt; cases size
      apply resumeAt doc _ env ks ws next read t.memory
      simp only [Origin.write,Origin.data,live.code])

/-- Each recognized transfer contributes one atomic fee and one byte-value
    assignment. The certificate covers all input bytes, aliases and gas. -/
def compile? {src : ByteArray} {pc : UInt256} {slots : List Arg} {port : Option Port}
    (op : Operation) (site : Valid src pc op none)
    (cap : slots.length + op.pushArity ≤ 1024 + op.popArity)
    (tail : Region src (pc+1) (slots.drop op.popArity) port) : Option (Region src pc slots port) :=
  match op, slots with
  | .CALLDATACOPY, d::p::n::rest => some (lift .calldata d p n rest site cap tail)
  | .CODECOPY, d::p::n::rest => some (lift .code d p n rest site cap tail)
  | .MCOPY, d::p::n::rest => some (lift .buffer d p n rest site cap tail)
  | .RETURNDATACOPY, d::p::n::rest => some (lift .returndata d p n rest site cap tail)
  | .EXTCODECOPY, a::d::p::n::rest => some (lift (.account a) d p n rest site cap tail)
  | _, _ => none

end Decompiler.High.Flow.Transfers
