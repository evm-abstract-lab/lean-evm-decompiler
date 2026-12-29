import Decompiler.High.Flow.ByteValues

namespace Decompiler.High.Flow.Bytes
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

def unpackWord (data : Expr) := Expr.apply "unpack_bytes" [.uint 256] [data]

/-- A 32-byte big-endian field has exactly the source word's bit pattern. -/
private theorem unpackWord_layout (data : ByteArray) (len : data.size = 32) :
    Layout.unpackBytes [.uint 256] data.data.toList =
      some [.uint (UInt256.ofNat (Data.Bytes.bytesToBigEndianNat data))] := by
  let xs := data.data.toList
  have size : xs.length = 32 := by simpa [xs] using len
  have chunk : Octets.strict xs 0 32 = some xs := by
    simp [Octets.strict,Octets.InRange,Octets.clamped,← size]
  have last : xs.drop 32 = [] := List.drop_eq_nil_of_le (Nat.le_of_eq size)
  change (do
    let bytes ← Octets.strict xs 0 32
    let more ← (if (xs.drop 32).isEmpty then some ([] : List Scalar) else none)
    return (Field.uint 256).decode (Data.Bytes.bytesToBigEndianNat ⟨bytes.toArray⟩) :: more) = _
  rw [chunk,last]
  have truncate (x : Nat) : UInt256.ofNat (x % 2^256) = UInt256.ofNat x := by
    exact congrArg UInt256.mk (Fin.ext (Nat.mod_mod x UInt256.size))
  simp [Field.decode,Field.width,xs,truncate]

theorem unpackWord_value (data : ByteArray) (len : data.size = 32) :
    pureValues "unpack_bytes" [.uint 256] [snapshot data] =
      some [.uint (UInt256.ofNat (Data.Bytes.bytesToBigEndianNat data))] := by
  change (do
    let vs ← Layout.unpackBytes [.uint 256] data.data.toList
    guard ([Pure.Kind.number] = vs.map Pure.ScalarKind)
    return vs) = _
  rw [unpackWord_layout data len]; rfl

theorem load_eval {d src s env p off} (r : Ready src s) (pos : Arg.word env p = some off) :
    Eval d s env (unpackWord (slice .buffer p (.literal 32)))
      (.uint (MachineState.readWord s.memory off.toNat)) := by
  have data := slice_eval (d := d) r (buffer r) pos (show Arg.word env (.literal 32) = some 32 from rfl)
  exact unary r data (unpackWord_value _ (Proof.Memory.read_size _ _ 32))

private def hashWord (p n : Arg) (layout : List Field) :=
  unpackWord (.apply "evm.keccak256" [] [packedSlice layout p n])

private theorem digest_value (data : ByteArray) :
    pureValues "evm.keccak256" [] [snapshot data] = some [snapshot (IR.be32 (keccak256 data))] := by
  change some [snapshot (IR.be32 (keccak256 ⟨data.data.toList.toArray⟩))] = _
  simp

theorem digest_eval {d src s env e input} (r : Ready src s)
    (data : Eval d s env e (snapshot input)) :
    Eval d s env (unpackWord (.apply "evm.keccak256" [] [e])) (.uint (keccak256 input)) := by
  have hashed := unary r data (digest_value _)
  apply unary r hashed
  rw [unpackWord_value _ (Proof.Memory.be32_size _),Proof.Memory.decode_be32]

private theorem hash_eval {d src s env p n off count} (r : Ready src s)
    (pos : Arg.word env p = some off) (len : Arg.word env n = some count) :
    ∀ layout, Eval d s env (hashWord p n layout)
      (.uint (keccak256 (MachineState.readPadded s.memory off.toNat count.toNat))) := by
  intro layout
  have data := packedSlice_eval (d := d) r pos len layout
  exact digest_eval r data

def paidRead (s : State) (cost words : Nat) : State :=
  {s with gasAvailable := s.gasAvailable - cost, activeWords := .ofNat words}

theorem paidReady {src s} (r : Ready src s) (cost words : Nat) :
    Ready src (paidRead s cost words) := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

theorem quoteRead {env p n off count} (s : State) (base rate : Nat)
    (pos : Arg.word env p = some off) (len : Arg.word env n = some count) :
    (Fee.memory base (operand p) (operand n) rate).quote env s.activeWords.toNat =
      some (base + MachineState.memExpansionDelta s.activeWords.toNat off.toNat count.toNat +
        rate * ((count.toNat+31)/32), MachineState.activeWordsAfter s.activeWords.toNat off.toNat count.toNat) := by
  simp [Fee.quote, resolve pos, resolve len, bound s.activeWords.toNat off count s.activeWords.val.isLt, guard]

theorem sourceLoad (s : State) (pc off : UInt256) (rest : List UInt256) :
    let lo := raw s pc (off::rest)
    let cost := 3 + MachineState.memExpansionDelta s.activeWords.toNat off.toNat 32
    let words := MachineState.activeWordsAfter s.activeWords.toNat off.toNat 32
    runOp .MLOAD lo none =
      if cost ≤ s.gasAvailable then
        raw (paidRead s cost words) (pc+1) (MachineState.readWord s.memory off.toNat::rest)
      else fault lo := by
  let lo := raw s pc (off::rest)
  let delta := MachineState.memExpansionDelta s.activeWords.toNat off.toNat 32
  unfold runOp
  rw [show Gas.baseCost .Osaka .MLOAD = 3 from rfl]
  dsimp only
  by_cases base : 3 ≤ s.gasAvailable
  · rw [dite_eq_left (show 3 ≤ lo.gasAvailable from base)]
    change DecompilerBase.Formal.finish lo (stepF.stackMemFlow lo (lo.consumeGas 3 base) .MLOAD) = _
    simp only [stepF.stackMemFlow,show lo.stack = off::rest from rfl,chargeMem]
    by_cases expand : (lo.consumeGas 3 base).canExpandMemory off.toNat 32
    · have enough : 3 + delta ≤ s.gasAvailable := by
        change delta ≤ s.gasAvailable-3 at expand
        omega
      rw [dite_eq_left expand,ite_eq_left enough]
      simp only [DecompilerBase.Formal.finish,MachineState.mload,State.consumeMemExp,State.consumeGas,
        raw,lo,paidRead,MachineState.memExpansionDelta,Nat.sub_sub]
      rfl
    · have short : ¬ 3 + delta ≤ s.gasAvailable := by
        change ¬ delta ≤ s.gasAvailable-3 at expand
        omega
      rw [dite_eq_right expand,ite_eq_right short]; rfl
  · rw [dite_eq_right (show ¬ 3 ≤ lo.gasAvailable from base),ite_eq_right (by omega)]
    rfl

theorem sourceHash (s : State) (pc off count : UInt256) (rest : List UInt256) :
    let lo := raw s pc (off::count::rest)
    let cost := 30 + MachineState.memExpansionDelta s.activeWords.toNat off.toNat count.toNat +
      Gas.keccakWordCost count
    let words := MachineState.activeWordsAfter s.activeWords.toNat off.toNat count.toNat
    runOp .KECCAK256 lo none =
      if cost ≤ s.gasAvailable then
        raw (paidRead s cost words) (pc+1)
          (keccak256 (MachineState.readPadded s.memory off.toNat count.toNat)::rest)
      else fault lo := by
  let lo := raw s pc (off::count::rest)
  let delta := MachineState.memExpansionDelta s.activeWords.toNat off.toNat count.toNat
  let extra := Gas.keccakWordCost count
  unfold runOp
  rw [show Gas.baseCost .Osaka .KECCAK256 = 30 from rfl]
  dsimp only
  by_cases base : 30 ≤ s.gasAvailable
  · rw [dite_eq_left (show 30 ≤ lo.gasAvailable from base)]
    change DecompilerBase.Formal.finish lo (stepF.keccak lo (lo.consumeGas 30 base) .KECCAK256) = _
    simp only [stepF.keccak,show lo.stack = off::count::rest from rfl,chargeMem]
    by_cases expand : (lo.consumeGas 30 base).canExpandMemory off.toNat count.toNat
    · rw [dite_eq_left expand]
      dsimp only
      let expanded := (lo.consumeGas 30 base).consumeMemExp off.toNat count.toNat expand
      have covered : delta ≤ s.gasAvailable-30 := expand
      by_cases hashFee : extra ≤ expanded.gasAvailable
      · have enough : 30 + delta + extra ≤ s.gasAvailable := by
          change extra ≤ s.gasAvailable-30-delta at hashFee
          omega
        rw [dite_eq_left hashFee,ite_eq_left enough]
        simp only [DecompilerBase.Formal.finish,State.consumeMemExp,State.consumeGas,raw,lo,paidRead,
          MachineState.memExpansionDelta,Nat.sub_sub]
        rfl
      · have short : ¬ 30 + delta + extra ≤ s.gasAvailable := by
          change ¬ extra ≤ s.gasAvailable-30-delta at hashFee
          omega
        rw [dite_eq_right hashFee,ite_eq_right short]; rfl
    · have short : ¬ 30 + delta + extra ≤ s.gasAvailable := by
        change ¬ delta ≤ s.gasAvailable-30 at expand
        omega
      rw [dite_eq_right expand,ite_eq_right short]; rfl
  · rw [dite_eq_right (show ¬ 30 ≤ lo.gasAvailable from base),ite_eq_right (by omega)]
    rfl

/-- The meter runs before evaluating the slice. A failed payment observes
    the original gas and world and never allocates the requested data.
    Paid expansion updates the word count while preserving the buffer. -/
theorem bindReadFramed {src pc port id rest op result cells}
    (tail : Framed src (pc+1) (result::rest) port cells)
    (fresh : Fresh id rest) (safe : floor port ≤ id) {d s env ks vs remaining e fee cost words value}
    (r : Ready src s) (facts : HoldsCells cells s.memory) (site : Dispatcher.Valid src pc op none)
    (quiet : ∀ a b, operationEvents op a b = []) (kept : arguments env rest = some remaining)
    (price : Fee.quote env s.activeWords.toNat fee = some (cost,words))
    (source : Osaka.next (raw s pc vs) =
      if cost ≤ s.gasAvailable then raw (paidRead s cost words) (pc+1) (value::remaining)
      else fault (raw s pc vs))
    (read : Eval d (paidRead s cost words) env e (.uint value))
    (assigned : result.word ((id,.uint value)::env) = some value)
    (sc : Scope src port d) (inside : sc.valid env ks) :
    Open d sc.cut (raw s pc vs)
      (machine s env ks (.eval (.bind false [some id] (.meter [fee] e) tail.body))) := by
  let k := Kont.bind [some id] tail.body
  let t := paidRead s cost words
  have ready : Ready src t := paidReady r cost words
  have enter : d.step (machine s env ks (.eval (.bind false [some id] (.meter [fee] e) tail.body))) =
      some (machine s env (k::ks) (.eval (.meter [fee] e)),[]) := liveStep r rfl
  have meter := charged (d := d) (ks := k::ks) (e := e) r price
  have low := lowStep r source
  rw [instructionEvents r site,quiet,List.nil_append] at low
  by_cases enough : cost ≤ s.gasAvailable
  · have payOk : pay s cost words = t := by rw [pay,ite_eq_left enough]; rfl
    rw [ite_eq_left enough,observeLive (ready.raw _ _)] at low
    rw [payOk,observeLive ready] at meter
    have bind : d.step (machine t env (k::ks) (.values [.uint value])) =
        some (machine t ((id,.uint value)::env) (.pop 1::ks) (.eval tail.body),[]) := liveStep ready rfl
    exact Open.join ⟨0,Steps.one low⟩
      (scopes enter (scopes meter (scopes (afterFee ready) ((read _).finish ⟨0,Steps.one bind⟩))))
      (tail.closes d t _ (.pop 1::ks) _ ready
        (by rw [arguments_cons,assigned,arguments_extend fresh,kept]; rfl) facts sc
        (sc.push (.uint value) inside safe))
  · have unpaid : pay s cost words = fault s := by rw [pay,ite_eq_right enough]; rfl
    rw [ite_eq_right enough] at low
    rw [unpaid] at meter
    exact Open.join ⟨0,Steps.one low⟩ (scopes enter ⟨0,Steps.one meter⟩)
      (Open.done (r.raw pc vs).faultDone r.faultDone)

theorem bindRead {src pc port id rest op result} (tail : Region src (pc+1) (result::rest) port)
    (fresh : Fresh id rest) (safe : floor port ≤ id) {d s env ks vs remaining e fee cost words value}
    (r : Ready src s) (site : Dispatcher.Valid src pc op none)
    (quiet : ∀ a b, operationEvents op a b = []) (kept : arguments env rest = some remaining)
    (price : Fee.quote env s.activeWords.toNat fee = some (cost,words))
    (source : Osaka.next (raw s pc vs) =
      if cost ≤ s.gasAvailable then raw (paidRead s cost words) (pc+1) (value::remaining)
      else fault (raw s pc vs))
    (read : Eval d (paidRead s cost words) env e (.uint value))
    (assigned : result.word ((id,.uint value)::env) = some value)
    (sc : Scope src port d) (inside : sc.valid env ks) :
    Open d sc.cut (raw s pc vs)
      (machine s env ks (.eval (.bind false [some id] (.meter [fee] e) tail.body))) :=
  bindReadFramed (tail.frame []) fresh safe r (emptyCells _) site quiet kept price source read assigned sc inside

/-- Read a single big-endian word from the current bytes value. -/
def readWord {src pc port} (p : Arg) (rest : List Arg) (site : Dispatcher.Valid src pc .MLOAD none)
    (cap : rest.length+1 ≤ 1024) (id : Nat) (fresh : Fresh id rest) (safe : floor port ≤ id)
    (tail : Region src (pc+1) (.local id::rest) port) : Region src pc (p::rest) port where
  body := .bind false [some id] (.meter [.memory 3 (operand p) (.const 32) 0]
    (unpackWord (slice .buffer p (.literal 32)))) tail.body
  closes := by
    intro d s env ks vs r vals sc inside
    have fits : vs.length+Operation.MLOAD.pushArity ≤ 1024+Operation.MLOAD.popArity := by
      rw [argLength vals]; exact Nat.add_le_add_right cap 1
    rw [arguments_cons] at vals
    cases pos : p.word env <;> simp [pos] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i off remaining
    subst vs
    have source := (instruction r site fits).trans (sourceLoad s pc off remaining)
    exact bindRead tail fresh safe r site (fun _ _ => rfl) kept
      (quoteRead s 3 0 pos (show Arg.word env (.literal 32) = some 32 from rfl))
      source (load_eval (paidReady r _ _) pos) (by simp [Arg.word,List.lookup]) sc inside

/-- Hash exactly the requested bytes, including zero padding beyond the
    materialized buffer. Even a slice overlapping protected words only reads them. -/
def hashFramed {src pc port cells} (p n : Arg) (rest : List Arg) (site : Dispatcher.Valid src pc .KECCAK256 none)
    (cap : rest.length+2 ≤ 1024) (id : Nat) (fresh : Fresh id rest) (safe : floor port ≤ id)
    (tail : Framed src (pc+1) (.local id::rest) port cells) (layout : List Field := []) :
    Framed src pc (p::n::rest) port cells where
  body := .bind false [some id] (.meter [.memory 30 (operand p) (operand n) 6] (hashWord p n layout)) tail.body
  closes := by
    intro d s env ks vs r vals facts sc inside
    have fits : vs.length+Operation.KECCAK256.pushArity ≤ 1024+Operation.KECCAK256.popArity := by
      rw [argLength vals]; exact Nat.le.step (Nat.add_le_add_right cap 1)
    rw [arguments_cons,arguments_cons] at vals
    cases pos : p.word env <;> simp [pos] at vals
    cases len : n.word env <;> simp [len] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i off count remaining
    subst vs
    have source := (instruction r site fits).trans (sourceHash s pc off count remaining)
    exact bindReadFramed tail fresh safe r facts site (fun _ _ => rfl) kept (quoteRead s 30 6 pos len)
      source (hash_eval (paidReady r _ _) pos len layout) (by simp [Arg.word,List.lookup]) sc inside

def hash {src pc port} (p n : Arg) (rest : List Arg) (site : Dispatcher.Valid src pc .KECCAK256 none)
    (cap : rest.length+2 ≤ 1024) (id : Nat) (fresh : Fresh id rest) (safe : floor port ≤ id)
    (tail : Region src (pc+1) (.local id::rest) port) (layout : List Field := []) :
    Region src pc (p::n::rest) port :=
  (hashFramed p n rest site cap id fresh safe (tail.frame []) layout).region

end Decompiler.High.Flow.Bytes
