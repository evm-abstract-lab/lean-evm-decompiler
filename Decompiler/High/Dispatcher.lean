import DecompilerBase.Formal.Structured
import DecompilerBase.Formal.Derive

/-!
An ordinary-frame Solidity-style length guard. Recognition certifies only
the prefix. Publication requires a proof for both successors. The second
part of this module discharges that obligation for closed straight-line arms.

The source checks the Osaka decoder at each instruction and validates the
taken destination, including the no-jump-inside-a-PUSH rule. The initializer,
length threshold and branch destination come from the actual bytecode. PUSH
widths at the initializer and destination range from 1 through 32.
-/
namespace Decompiler.High.Dispatcher

open DecompilerBase.Structured DecompilerBase.Formal EvmSemantics EVM EvmLang.High

/-- A nonzero PUSH width encoded as width minus one. -/
structure Push where
  index : Fin 32
  value : UInt256
  deriving Repr, DecidableEq

def Push.width (p : Push) := p.index.val + 1
def Push.op (p : Push) : Operation.PushOp := ⟨⟨p.width,Nat.succ_lt_succ p.index.isLt⟩⟩
def Push.imm (p : Push) : Imm := some (p.value,p.width)
def Push.after (p : Push) (pc : UInt256) := pc + UInt256.ofNat (p.width+1)

structure Guard where
  free : Push
  limit : UInt256
  dest : Push
  deriving Repr, DecidableEq

private def offset : Push := ⟨0,64⟩
private def threshold (q : Guard) : Push := ⟨0,q.limit⟩
private def pc1 (q : Guard) := q.free.after 0
private def pc2 (q : Guard) := offset.after (pc1 q)
private def pc3 (q : Guard) := pc2 q + 1
private def pc4 (q : Guard) := (threshold q).after (pc3 q)
private def pc5 (q : Guard) := pc4 q + 1
private def pc6 (q : Guard) := pc5 q + 1
private def pc7 (q : Guard) := q.dest.after (pc6 q)

def Guard.fallthrough (q : Guard) := pc7 q + 1

def Valid (src : ByteArray) (pc : UInt256) (op : Operation) (imm : Imm) : Prop :=
  let b := src[pc.toNat]?.getD 0
  src[pc.toNat]? = some b ∧ pushWidth b ≤ src.size - (pc.toNat+1) ∧
    DecompilerBase.Formal.decode src pc.toNat = some (op,imm)

instance (s p o x) : Decidable (Valid s p o x) := by unfold Valid; infer_instance

/-- These checks are independent of calldata, gas and external state. -/
def Matches (s : ByteArray) (q : Guard) : Prop :=
  Valid s 0 (.Push q.free.op) q.free.imm ∧
  Valid s (pc1 q) (.Push offset.op) offset.imm ∧
  Valid s (pc2 q) .MSTORE none ∧
  Valid s (pc3 q) (.Push (threshold q).op) (threshold q).imm ∧
  Valid s (pc4 q) .CALLDATASIZE none ∧
  Valid s (pc5 q) .LT none ∧
  Valid s (pc6 q) (.Push q.dest.op) q.dest.imm ∧
  Valid s (pc7 q) .JUMPI none ∧
  Decode.isValidJumpDest s q.dest.value.toNat = true

instance (s q) : Decidable (Matches s q) := by unfold Matches; infer_instance

def readPush (s : ByteArray) (pc : UInt256) : Option Push := do
  let some (.Push _,some (v,n+1)) := DecompilerBase.Formal.decode s pc.toNat | none
  if h : n < 32 then some ⟨⟨n,h⟩,v⟩ else none

private def candidate (s : ByteArray) : Option Guard := do
  let first ← readPush s 0
  let slot := offset.after (first.after 0)
  let size ← readPush s (slot+1)
  let dest ← readPush s (size.after (slot+1) + 1 + 1)
  return ⟨first,size.value,dest⟩

def recognize (s : ByteArray) : Option Guard := (candidate s).filter fun q => decide (Matches s q)

theorem recognize_valid {s q} (accepted : recognize s = some q) : Matches s q := by
  unfold recognize at accepted
  simp only [Option.filter_eq_some_iff,decide_eq_true_eq] at accepted
  exact accepted.2

/-- Exact materialized frame after a successful guard. Opening the short
    arm does not skip the JUMPDEST or its subsequent charge. -/
def initialMemory (q : Guard) :=
  MachineState.writeBytes ByteArray.empty (Data.Bytes.natToBytesPadded q.free.value.toNat 32) 64

def sizeOfInput (i : Invocation) := UInt256.ofNat i.environment.calldata.size

def Guard.short (q : Guard) (i : Invocation) : Bool := decide (sizeOfInput i < q.limit)

def Guard.successor (q : Guard) (i : Invocation) :=
  if q.short i then q.dest.value else q.fallthrough

def boundary (q : Guard) (i : Invocation) : Local :=
  {pc := q.successor i, stack := [], memory := initialMemory q, words := 3}

/-- Each payment has its own failure outcome. In particular, the 12-gas
    MSTORE is atomic rather than two separately observable deductions. -/
def schedule : List Nat := [3,3,12,3,2,3,3,10]

def failed (i : Invocation) (gas : Nat) : List Event :=
  [.exit (.Exception .OutOfGas) gas .empty ⟨i.accounts,i.substate⟩]

/-- All cuts shown here are silent until an exceptional exit. -/
def Pays {α : Type} (sys : System α) (i : Invocation)
    (a b : Nat → α) (cost : Nat) : Prop :=
  ∀ g, (cost ≤ g → Segment sys (a g) [] (b (g-cost))) ∧
       (¬ cost ≤ g → ∃ z, Segment sys (a g) (failed i g) z ∧ sys.done z = true)

private theorem silentSite {s k} (site : Site s k) (i : Invocation) (reg : ordinary i)
    (g : Nat) (t : State) : observe (k.frame s i g) t = observeExit t := by
  have rd : (k.frame s i g).decoded = some (site.op.operation,site.imm) := site.instruction
  have inactive : precompileActive (k.frame s i g) = false := reg
  simp only [observe,show (k.frame s i g).isRunning = true from rfl, if_true, inactive,
    Bool.false_eq_true, if_false, State.decodedOp,rd, Option.map_some]
  cases site.op <;> rfl

theorem localPays {s : ByteArray} {a b : Local} {i : Invocation}
    (reg : ordinary i) (op : Op) (arg : Imm) (cost : Nat)
    (ok : Valid s a.pc op.operation arg)
    (cap : a.stack.length + op.operation.pushArity ≤ 1024 + op.operation.popArity)
    (eff : effect? a arg op = some ⟨cost,.more b⟩) :
    Pays reference i (a.frame s i) (b.frame s i) cost := by
  let site : Site s a := ⟨op,arg,s[a.pc.toNat]?.getD 0,ok.1,ok.2.1,ok.2.2,cap⟩
  intro g
  have quiet := silentSite site i reg g
  have step := (site.step i g reg).trans (effect_correct a s i g op arg _ eff)
  constructor
  · intro paid
    refine ⟨0,Steps.one ?_⟩
    change some (Osaka.next (a.frame s i g),observe (a.frame s i g) _) = _
    simp only [Effect.apply, if_pos paid] at step
    rw [step,quiet]
    rfl
  · intro low
    refine ⟨{a.frame s i g with halt := .Exception .OutOfGas},⟨0,Steps.one ?_⟩,rfl⟩
    change some (Osaka.next (a.frame s i g),observe (a.frame s i g) _) = _
    simp only [Effect.apply, if_neg low] at step
    rw [step,quiet]
    rfl

inductive Extra where
  | size | jump | go | load

def Extra.op : Extra → Operation
  | .load => .CALLDATALOAD
  | .size => .CALLDATASIZE
  | .jump => .JUMPI
  | .go => .JUMP

def Extra.run (s t : State) : Extra → Except ExecutionException State
  | .load => stepF.env s t .CALLDATALOAD
  | .size => stepF.env s t .CALLDATASIZE
  | .jump => stepF.stackMemFlow s t .JUMPI
  | .go => stepF.stackMemFlow s t .JUMP

theorem extraPays {s : ByteArray} {a b : Local} {i : Invocation}
    (reg : ordinary i) (op : Extra)
    (ok : Valid s a.pc op.op none)
    (cap : a.stack.length + op.op.pushArity ≤ 1024 + op.op.popArity)
    (run : ∀ (g : Nat) (h : Gas.baseCost .Osaka op.op ≤ g), let t := a.frame s i g
      op.run t (t.consumeGas (Gas.baseCost .Osaka op.op) h) =
      .ok (b.frame s i (g - Gas.baseCost .Osaka op.op))) :
    Pays reference i (a.frame s i) (b.frame s i) (Gas.baseCost .Osaka op.op) := by
  intro g
  let t := a.frame s i g
  have rd : t.decoded = some (op.op,none) := ok.2.2
  have no : precompileActive t = false := reg
  have quiet : ∀ x, observe t x = observeExit x := by
    intro x
    simp only [observe,show t.isRunning = true from rfl,if_true,no,Bool.false_eq_true,
      if_false,State.decodedOp,rd,Option.map_some]
    cases op <;> rfl
  have step : Osaka.next t = finish t (if h : Gas.baseCost .Osaka op.op ≤ g
      then op.run t (t.consumeGas (Gas.baseCost .Osaka op.op) h) else .error .OutOfGas) := by
    let c := s[a.pc.toNat]?.getD 0
    have full : pushWidth c - (t.executionEnv.code.size - (t.pc.toNat+1)) = 0 :=
      Nat.sub_eq_zero_of_le ok.2.1
    have byte : t.executionEnv.code[t.pc.toNat]? = some c := ok.1
    unfold Osaka.next Osaka.padFinalPush
    simp only [byte,full,beq_self_eq_true,Bool.true_or,if_true]
    change finish t (stepFE t) = _
    congr 1
    unfold stepFE
    simp only [Id.run,show t.halt = .Running from rfl]
    split
    · rename_i bad
      change precompileActive t = true at bad
      simp [no] at bad
    · have fits : t.stack.length + op.op.pushArity ≤ 1024 + op.op.popArity := cap
      simp only [rd, if_neg (Nat.not_lt.mpr fits)]
      cases op <;> rfl
  constructor
  · intro paid
    refine ⟨0,Steps.one ?_⟩
    change some (Osaka.next t,observe t _) = _
    rw [step, dif_pos paid, run g paid, quiet]
    rfl
  · intro low
    refine ⟨{t with halt := .Exception .OutOfGas},⟨0,Steps.one ?_⟩,rfl⟩
    change some (Osaka.next t,observe t _) = _
    rw [step,dif_neg low,quiet]
    rfl

def start : Local := {}
private def initPush (q : Guard) : Local := {pc := pc1 q,stack := [q.free.value]}
private def addressPush (q : Guard) : Local := {pc := pc2 q,stack := [64,q.free.value]}
private def stored (q : Guard) : Local :=
  {pc := pc3 q, memory := initialMemory q, words := 3}
private def limitPush (q : Guard) : Local :=
  {stored q with pc := pc4 q,stack := [q.limit]}
private def sizeRead (q : Guard) (i : Invocation) : Local :=
  {stored q with pc := pc5 q,stack := [sizeOfInput i,q.limit]}
private def compared (q : Guard) (i : Invocation) : Local :=
  {stored q with pc := pc6 q,stack := [UInt256.lt (sizeOfInput i) q.limit]}
private def branchPush (q : Guard) (i : Invocation) : Local :=
  {stored q with pc := pc7 q,stack := [q.dest.value, UInt256.lt (sizeOfInput i) q.limit]}

private theorem jumpOutcome (s : ByteArray) (q : Guard) (i : Invocation) (g : Nat)
    (h : Gas.baseCost .Osaka Extra.jump.op ≤ g)
    (valid : Decode.isValidJumpDest s q.dest.value.toNat = true) :
    let t := (branchPush q i).frame s i g
    Extra.jump.run t (t.consumeGas _ h) = .ok ((boundary q i).frame s i (g-10)) := by
  dsimp only [Extra.run,stepF.stackMemFlow]
  change (if (UInt256.lt (sizeOfInput i) q.limit).toNat = 0 then _ else
    if Decode.isValidJumpDest s q.dest.value.toNat then _ else _) = _
  rw [if_pos valid]
  simp only [UInt256.lt, boundary,Guard.successor,Guard.short,decide_eq_true_eq]
  by_cases lt : (sizeOfInput i).toNat < q.limit.toNat
  · have yes : sizeOfInput i < q.limit := lt
    simp only [if_pos lt,if_pos yes]
    rfl
  · have no : ¬ sizeOfInput i < q.limit := lt
    simp only [if_neg lt,if_neg no]
    rfl

/-- Complete charge schedule, with independent prefix failure at every checkpoint. -/
def Path {α : Type} (sys : System α) (i : Invocation)
    (a b : Nat → α) : List Nat → Prop
  | [] => a = b
  | c::cs => ∃ mid, Pays sys i a mid c ∧ Path sys i mid b cs

set_option maxHeartbeats 900000 in
theorem source_path {s q} (ok : Matches s q) (i : Invocation) (reg : ordinary i) :
    Path reference i (start.frame s i) ((boundary q i).frame s i) schedule := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,valid⟩ := ok
  refine ⟨(initPush q).frame s i, localPays reg (.push q.free.op) _ 3 p0 (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨(addressPush q).frame s i, localPays reg (.push offset.op) _ 3 p1 (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨(stored q).frame s i, localPays reg .store _ 12 p2 (by exact of_decide_eq_true rfl) ?_,?_⟩
  · simp only [effect?,addressPush,stored,storeEffect,Local.advance,Local.expand,initialMemory]
    simp only [show (64:UInt256).toNat = 64 from rfl, Bool.false_eq_true,if_false, if_pos (by decide : 64+32 ≤ 4096), expansion]
    congr 3
  refine ⟨(limitPush q).frame s i, localPays reg (.push (threshold q).op) _ 3 p3 (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨(sizeRead q i).frame s i, extraPays reg .size p4 (by exact of_decide_eq_true rfl) (fun _ _ => rfl),?_⟩
  refine ⟨(compared q i).frame s i, localPays reg (.bits .LT) _ 3 p5 (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨(branchPush q i).frame s i, localPays reg (.push q.dest.op) _ 3 p6 (by exact of_decide_eq_true rfl) rfl,?_⟩
  exact ⟨_,extraPays reg .jump p7 (by exact of_decide_eq_true rfl) (fun g h => jumpOutcome s q i g h valid),rfl⟩

private def store (q : Guard) : Expr :=
  .apply "evm.mstore" [] [.literal (.uint 64),.literal (.uint q.free.value)]

private def readSize : Expr := .apply "evm.calldatasize" [] []

private def condExpr (q : Guard) : Expr :=
  -- The right operand is visited only after the native size read. LT,
  -- PUSH and JUMPI are silent and charge before choosing either arm.
  .apply "<" [] [readSize,.meter [.fixed 3,.fixed 3,.fixed 10] (.literal (.uint q.limit))]

private def condition (q : Guard) (yes no : Expr) : Expr :=
  .meter [.fixed 3] (.branch (condExpr q) yes no)

/-- No synthetic jumps, embedded source bytes or invented arm semantics.
    A caller supplies both complete bodies and proves the continuations. -/
def document (q : Guard) (yes no : Expr) : Document :=
  ⟨[],.seq (.meter [.fixed 3,.fixed 3] (store q)) (condition q yes no),[]⟩

private def mk (i : Invocation) (k : Local) (c : Control) (ks : List Kont) (g : Nat) : Machine :=
  ⟨k.frame .empty i g,c,[],ks⟩

private theorem before {d : Document} {i : Invocation} {a b : Nat → Machine} {cost : Nat}
    (mid : Nat → Machine)
    (step : ∀ g, d.step (a g) = some (mid g,[]))
    (tail : Pays (language d) i mid b cost) :
    Pays (language d) i a b cost := by
  intro g
  constructor
  · intro paid
    obtain ⟨n,seg⟩ := (tail g).1 paid
    exact ⟨n+1, Steps.cons (step g) seg⟩
  · intro low
    obtain ⟨z,⟨n,seg⟩,done⟩ := (tail g).2 low
    exact ⟨z,⟨n+1, Steps.cons (step g) seg⟩,done⟩

private theorem meter (d : Document) (i : Invocation) (k : Local)
    (cost : Nat) (fs : List Fee) (body : Expr) (ks : List Kont) :
    Pays (language d) i (mk i k (.eval (.meter (.fixed cost :: fs) body)) ks)
      (mk i k (.eval (.meter fs body)) ks) cost := by
  intro g
  let s := k.frame .empty i g
  let t := pay s cost k.words.toNat
  let next := Control.eval (.meter fs body)
  have step : d.step (mk i k (.eval (.meter (.fixed cost :: fs) body)) ks g) =
      some (⟨t,next,[],ks⟩,observeExit t) := rfl
  have gas : s.gasAvailable = g := rfl
  constructor
  · intro paid
    refine ⟨0,Steps.one ?_⟩
    change d.step (mk i k (.eval (.meter (.fixed cost :: fs) body)) ks g) = _
    rw [step]
    simp only [t,pay,gas,if_pos paid]
    have same : UInt256.ofNat k.words.toNat = k.words := by
      unfold UInt256.ofNat UInt256.toNat
      simp
    rw [same]
    rfl
  · intro low
    refine ⟨⟨{s with halt := .Exception .OutOfGas},next,[],ks⟩,⟨0,Steps.one ?_⟩,rfl⟩
    change d.step (mk i k (.eval (.meter (.fixed cost :: fs) body)) ks g) = _
    rw [step]
    simp only [t,pay,gas,if_neg low]
    rfl

private def storedHigh (q : Guard) : Local := {stored q with pc := 1}
private def readHigh (q : Guard) : Local := {stored q with pc := 2}
private def scratch (q : Guard) : Local := {stack := [64,q.free.value]}

private theorem writeCost (q : Guard) (i : Invocation) (g : Nat) :
    applyOperation .MSTORE ((scratch q).frame .empty i g) =
      if 12 ≤ g then (storedHigh q).frame .empty i (g-12)
      else {(scratch q).frame .empty i g with halt := .Exception .OutOfGas} := by
  have eff : effect? (scratch q) none .store = some ⟨12,.more (storedHigh q)⟩ := by
    simp only [effect?,scratch,storedHigh,stored,storeEffect,Local.advance,Local.expand,initialMemory]
    simp only [show (64:UInt256).toNat = 64 from rfl, Bool.false_eq_true,if_false, if_pos (by decide : 64+32 ≤ 4096), expansion]
    congr 3
  have eq := effect_correct _ .empty i g _ _ _ eff
  have mid (t : State) :
      applyOperation .MSTORE t = finish t (if h : Gas.baseCost t.fork .MSTORE ≤ t.gasAvailable
        then stepF.stackMemFlow t (t.consumeGas _ h) .MSTORE else .error .OutOfGas) := by
    unfold applyOperation
    dsimp only
    split <;> rfl
  exact (mid _).trans eq

private def writer (q : Guard) : Control :=
  .args (.prim "evm.mstore" []) [.uint q.free.value,.uint 64] []

set_option maxHeartbeats 1800000 in
private theorem storePays (d : Document) (q : Guard) (i : Invocation) (ks : List Kont) :
    Pays (language d) i (mk i start (.eval (.meter [] (store q))) ks)
      (mk i (storedHigh q) (.values [.unit]) ks) 12 := by
  let t := Target.prim "evm.mstore" []
  let a := EvmLang.Scalar.uint 64
  let b := EvmLang.Scalar.uint q.free.value
  apply before (mk i start (.eval (store q)) ks) (fun _ => rfl)
  apply before (mk i start (.args t [] [.literal a,.literal b]) ks) (fun _ => rfl)
  apply before (mk i start (.eval (.literal a)) (.collect t [] [.literal b] :: ks)) (fun _ => rfl)
  apply before (mk i start (.values [a]) (.collect t [] [.literal b] :: ks)) (fun _ => rfl)
  apply before (mk i start (.args t [a] [.literal b]) ks) (fun _ => rfl)
  apply before (mk i start (.eval (.literal b)) (.collect t [a] [] :: ks)) (fun _ => rfl)
  apply before (mk i start (.values [b]) (.collect t [a] [] :: ks)) (fun _ => rfl)
  apply before (mk i start (writer q) ks) (fun _ => rfl)
  intro g
  let s := (scratch q).frame .empty i g
  let u := mk i start (writer q) ks g
  have step : d.step u = afterNative u "evm.mstore"
      (collect .MSTORE (applyOperation .MSTORE s) (observeExit (applyOperation .MSTORE s))) := by
    change afterNative u "evm.mstore" (native "evm.mstore" [a,b] _) = _
    rfl
  dsimp only [s] at step
  rw [writeCost] at step
  constructor
  · intro ok
    rw [if_pos ok] at step
    exact ⟨0,Steps.one step⟩
  · intro low
    rw [if_neg low] at step
    exact ⟨⟨{s with halt := .Exception .OutOfGas},.values [],[],ks⟩,
      ⟨0,Steps.one step⟩,rfl⟩

private def right (q : Guard) : Expr :=
  .meter [.fixed 3,.fixed 3,.fixed 10] (.literal (.uint q.limit))

private def cmpTarget := Target.prim "<" []

private def waitSize (q : Guard) (yes no : Expr) :=
  [Kont.collect cmpTarget [] [right q], .choose yes no]

private theorem sizeCost (q : Guard) (i : Invocation) (g : Nat) :
    let s := (storedHigh q).frame .empty i g
    applyOperation .CALLDATASIZE s =
      if 2 ≤ g then { (readHigh q).frame .empty i (g-2) with stack := [sizeOfInput i] }
      else {s with halt := .Exception .OutOfGas} := by
  dsimp only
  unfold applyOperation
  dsimp only
  split
  · rename_i paid
    rw [if_pos (show 2 ≤ g from paid)]
    rfl
  · rename_i low
    rw [if_neg (show ¬2 ≤ g from low)]

set_option maxHeartbeats 1200000 in
private theorem sizePays (d : Document) (q : Guard) (i : Invocation) (yes no : Expr) :
    Pays (language d) i
      (mk i (storedHigh q) (.eval (.meter [] (.branch (condExpr q) yes no))) [])
      (mk i (readHigh q) (.values [.uint (sizeOfInput i)]) (waitSize q yes no)) 2 := by
  let k := storedHigh q
  let ks := [Kont.choose yes no]
  let waiting := waitSize q yes no
  let args := Control.args (.prim "evm.calldatasize" []) [] []
  apply before (mk i k (.eval (.branch (condExpr q) yes no)) []) (fun _ => rfl)
  apply before (mk i k (.eval (condExpr q)) ks) (fun _ => rfl)
  apply before (mk i k (.args cmpTarget [] [readSize,right q]) ks) (fun _ => rfl)
  apply before (mk i k (.eval readSize) waiting) (fun _ => rfl)
  apply before (mk i k args waiting) (fun _ => rfl)
  intro g
  let s := k.frame .empty i g
  let u := mk i k args waiting g
  have step : d.step u = afterNative u "evm.calldatasize"
      (collect .CALLDATASIZE (applyOperation .CALLDATASIZE s)
        (observeExit (applyOperation .CALLDATASIZE s))) := rfl
  dsimp only [s,k] at step
  rw [sizeCost] at step
  constructor
  · intro ok
    rw [if_pos ok] at step
    exact ⟨0,Steps.one step⟩
  · intro low
    rw [if_neg low] at step
    exact ⟨⟨{s with halt := .Exception .OutOfGas},.values [],[],waiting⟩,
      ⟨0,Steps.one step⟩,rfl⟩

private theorem afterStep {d : Document} {i : Invocation} {a b : Nat → Machine} {cost : Nat}
    (mid : Nat → Machine)
    (step : ∀ g, d.step (mid g) = some (b g,[]))
    (head : Pays (language d) i a mid cost) :
    Pays (language d) i a b cost := by
  intro g
  refine ⟨fun ok => ?_, (head g).2⟩
  obtain ⟨n,h⟩ := (head g).1 ok
  suffices ∀ {x z m es}, Steps (language d) m x es z →
      (language d).step z = some (b (g-cost),[]) →
      Steps (language d) (m+1) x es (b (g-cost)) from ⟨n+1, this h (step _)⟩
  intro x z m es path
  induction path with
  | nil => exact fun edge => Steps.one edge
  | cons edge _ ih => exact fun last => Steps.cons edge (ih last)

/-- The language reaches the chosen arm with no residual operands or locals.
    The interpreter's administrative PC counts native operations only. -/
def resumeAt (q : Guard) (i : Invocation) (yes no : Expr) :=
  mk i (readHigh q) (.eval (if q.short i then yes else no)) []

/-- A public normal form for proving the next block, without unfolding
    any private evaluator lemmas or retaining guard-local bindings. -/
theorem resumeAt_eq (q : Guard) (i : Invocation) (yes no : Expr) (g : Nat) :
    resumeAt q i yes no g =
      ⟨({boundary q i with pc := 2} : Local).frame .empty i g,
        .eval (if q.short i then yes else no),[],[]⟩ := rfl

private def waitLimit (i : Invocation) (yes no : Expr) :=
  [Kont.collect cmpTarget [.uint (sizeOfInput i)] [], .choose yes no]

set_option maxHeartbeats 1800000 in
private theorem choosePays (d : Document) (q : Guard) (i : Invocation) (yes no : Expr) :
    Pays (language d) i
      (mk i (readHigh q) (.eval (.meter [.fixed 10] (.literal (.uint q.limit)))) (waitLimit i yes no))
      (resumeAt q i yes no) 10 := by
  let a := EvmLang.Scalar.uint (sizeOfInput i)
  let b := EvmLang.Scalar.uint q.limit
  let ks := [Kont.choose yes no]
  let k := readHigh q
  let waiting := waitLimit i yes no
  apply afterStep (mk i k (.values [.boolean (q.short i)]) ks) (fun _ => rfl)
  apply afterStep (mk i k (.args cmpTarget [b,a] []) ks) (fun _ => rfl)
  apply afterStep (mk i k (.values [b]) waiting) (fun _ => rfl)
  apply afterStep (mk i k (.eval (.literal b)) waiting) (fun _ => rfl)
  apply afterStep (mk i k (.eval (.meter [] (.literal b))) waiting) (fun _ => rfl)
  exact meter d i _ _ _ _ _

set_option maxHeartbeats 1500000 in
theorem high_path (q : Guard) (yes no : Expr) (i : Invocation) (reg : ordinary i) :
    let d := document q yes no
    Path (language d) i (fun g => d.start (input {i with gas := g}))
      (resumeAt q i yes no) schedule := by
  let d := document q yes no
  let ks := [Kont.next (condition q yes no)]
  let k := readHigh q
  let v := EvmLang.Scalar.uint q.limit
  let waiting := waitLimit i yes no
  refine ⟨mk i start (.eval (.meter [.fixed 3] (store q))) ks,?_,?_⟩
  · apply before (mk i start (.eval d.body) []) ?_
    · apply before (mk i start (.eval (.meter [.fixed 3,.fixed 3] (store q))) ks) (fun _ => rfl)
      exact meter d i _ _ _ _ _
    · intro g
      let s := start.frame .empty i g
      have off : precompileActive s = false := reg
      change transition d ⟨s,.start d.body,[],[]⟩ = _
      simp only [transition,off,Bool.false_eq_true,if_false]
      rfl
  refine ⟨_,meter d i _ _ _ _ _,?_⟩
  refine ⟨_,storePays d q i ks,?_⟩
  refine ⟨mk i (storedHigh q) (.eval (.meter [] (.branch (condExpr q) yes no))) [],?_,?_⟩
  · apply before (mk i (storedHigh q) (.eval (condition q yes no)) []) (fun _ => rfl)
    exact meter d i _ _ _ _ _
  refine ⟨_,sizePays d q i yes no,?_⟩
  refine ⟨mk i k (.eval (.meter [.fixed 3,.fixed 10] (.literal v))) waiting,?_,?_⟩
  · apply before (mk i k (.args cmpTarget [.uint (sizeOfInput i)] [right q]) [.choose yes no])
      (fun _ => rfl)
    apply before (mk i k (.eval (right q)) waiting) (fun _ => rfl)
    exact meter d i _ _ _ _ _
  refine ⟨_,meter d i _ _ _ _ _,?_⟩
  exact ⟨_,choosePays d q i yes no,rfl⟩

private theorem concat {α : Type} {sys : System α} {a b z : α} {es}
    (left : Segment sys a [] b) (right : Segment sys b es z) : Segment sys a es z := by
  obtain ⟨n,h⟩ := left
  obtain ⟨m,k⟩ := right
  exact ⟨m+1+n,h.append k⟩

/-- Remaining frame gas at the first unaffordable operation. This is the
    raw Osaka frame value, not a refund or a transaction settlement. -/
def residual : List Nat → Nat → Nat
  | [],g => g
  | c::cs,g => if c ≤ g then residual cs (g-c) else g

theorem Path.paid {α : Type} {sys : System α} {i : Invocation} {a b : Nat → α}
    {cs : List Nat} (path : Path sys i a b cs) (nonempty : cs ≠ []) {g} (enough : cs.sum ≤ g) :
    Segment sys (a g) [] (b (g-cs.sum)) := by
  induction cs generalizing a g with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨mid,pay,next⟩ := path
    rw [List.sum_cons] at enough ⊢
    have step := (pay g).1 (by omega)
    by_cases empty : cs = []
    · subst cs
      change mid = b at next
      simpa only [next,List.sum_nil,Nat.add_zero] using step
    · rw [← Nat.sub_sub]
      exact concat step (ih next empty (by omega))

theorem Path.exhausted {α : Type} {sys : System α} {i : Invocation} {a b : Nat → α}
    {cs : List Nat} (path : Path sys i a b cs) {g} (low : g < cs.sum) :
    ∃ z, Segment sys (a g) (failed i (residual cs g)) z ∧ sys.done z = true := by
  induction cs generalizing a g with
  | nil => simp at low
  | cons c cs ih =>
    obtain ⟨mid,pay,next⟩ := path
    rw [List.sum_cons] at low
    rw [residual]
    split
    · rename_i paid
      obtain ⟨z,p,done⟩ := ih next (show g-c < cs.sum by omega)
      exact ⟨z,concat ((pay g).1 paid) p,done⟩
    · rename_i no
      exact (pay g).2 no

/-- Either the chosen successor with the exact memory image, empty stack
    and remaining gas, or the matching failure event at the first unpaid
    checkpoint. A precompile invocation bypasses the dispatcher entirely. -/
theorem sound {s q} (accepted : recognize s = some q)
    (yes no : Expr) (i : Invocation) (reg : ordinary i) :
    let d := document q yes no
    if 39 ≤ i.gas then
      Segment reference (i.start s) [] ((boundary q i).frame s i (i.gas-39)) ∧
      Segment (language d) (d.start (input i)) [] (resumeAt q i yes no (i.gas-39))
    else
      ∃ x y, Segment reference (i.start s) (failed i (residual schedule i.gas)) x ∧
        Segment (language d) (d.start (input i)) (failed i (residual schedule i.gas)) y ∧
        x.isDone = true ∧ y.done = true := by
  have left := source_path (recognize_valid accepted) i reg
  have right := high_path q yes no i reg
  dsimp only
  split
  · rename_i ok
    have enough : schedule.sum ≤ i.gas := ok
    exact ⟨left.paid (by decide) enough,right.paid (by decide) enough⟩
  · rename_i low
    have fail : i.gas < schedule.sum := Nat.lt_of_not_ge low
    obtain ⟨x,a,ha⟩ := left.exhausted fail
    obtain ⟨y,b,hb⟩ := right.exhausted fail
    exact ⟨x,y,a,b,ha,hb⟩

/-- The caller of this rule must supply a simulation for *all* reachable
    successor pairs, including all input lengths and all gas left after
    the guard. These are ordinary states at cuts, not new message entries.
    The relation may also contain cycles, reentry and nested calls. -/
structure Continuations (s : ByteArray) (q : Guard) (yes no : Expr) where
  rel : State → Machine → Prop
  valid : Aligned reference (language (document q yes no)) rel
  accepts : ∀ i : Invocation, ordinary i → 39 ≤ i.gas →
    rel ((boundary q i).frame s i (i.gas-39)) (resumeAt q i yes no (i.gas-39))

/-- The fixed language and source semantics agree at a precompile entry
    regardless of the source bytes. Such an entry never runs the guard. -/
theorem precompileEntry (s : ByteArray) (d : Document)
    (i : Invocation) (active : precompileActive (i.start s) = true) :
    ∃ es x y, Segment reference (i.start s) es x ∧
      Segment (language d) (d.start (input i)) es y ∧ x.isDone = true ∧ y.done = true := by
  let x := i.start s
  let y := (input i).start d.code
  have yesActive : precompileActive y = true := active
  let result := Precompile.runWithConfig i.environment.precompileConfig .Osaka
    i.environment.codeAddr i.environment.calldata i.gas active
  let post := fun t : State => match result with
    | .success data used =>
      {t with gasAvailable := i.gas-used, hReturn := data, halt := .Returned}
    | .outOfGas =>
      {t with gasAvailable := 0, hReturn := .empty, halt := .Exception .OutOfGas}
  have eq : (post x,observeExit (post x)) = (EVM.stepF x,observe x (EVM.stepF x)) := by
    apply Option.some.inj
    have dispatch := dispatchPrecompile_eq x rfl active
    rw [dispatchPrecompile,dif_pos active] at dispatch
    exact dispatch
  have next : Osaka.next x = EVM.stepF x := by
    have isPre : Precompile.isPrecompileWithConfig x.executionEnv.precompileConfig x.fork
        x.executionEnv.codeAddr = true := active
    unfold Osaka.next Osaka.padFinalPush
    cases h : x.executionEnv.code[x.pc.toNat]? <;> simp [h,isPre]
  have same : observeExit (post x) = observeExit (post y) ∧
      (post x).isDone = true ∧ (post y).isDone = true := by
    dsimp only [post]
    cases result <;> exact ⟨rfl,rfl,rfl⟩
  refine ⟨observeExit (post y),post x,⟨post y,.values [],[],[]⟩,⟨0,Steps.one ?_⟩,
    ⟨0,Steps.one ?_⟩,same.2⟩
  · change some (Osaka.next x,observe x (Osaka.next x)) = _
    rw [next,← same.1,eq]
  · change transition d ⟨y,.start d.body,[],[]⟩ = _
    simp only [transition,yesActive,if_true]
    rw [dispatchPrecompile,dif_pos yesActive]
    rfl

/-- A prefix by itself never suffices for publication. Supplying the two
    continuation obligations closes the full entry domain of the fixed reference contract,
    including precompile dispatch and every possible initial gas budget. -/
def certificate {s q yes no} (accepted : recognize s = some q)
    (tail : Continuations s q yes no) : Certificate s (document q yes no) where
  rel x y := tail.rel x y ∨ (x.isDone = true ∧ y.done = true) ∨
    ∃ i : Invocation, x = i.start s ∧ y = (document q yes no).start (input i)
  starts i := .inr (.inr ⟨i,rfl,rfl⟩)
  aligned := by
    rintro x y (linked | done | ⟨i,rfl,rfl⟩)
    · rcases tail.valid x y linked with halt | ⟨es,u,v,l,r,related⟩
      · exact .inl halt
      · exact .inr ⟨es,u,v,l,r,.inl related⟩
    · exact .inl done
    · cases active : precompileActive (i.start s) with
      | true =>
        obtain ⟨es,u,v,l,r,halt⟩ := precompileEntry s (document q yes no) i active
        exact .inr ⟨es,u,v,l,r,.inr (.inl halt)⟩
      | false =>
        have path := sound accepted yes no i active
        dsimp only at path
        split at path
        · rename_i enough
          exact .inr ⟨[],_,_,path.1,path.2,.inl (tail.accepts i active enough)⟩
        · obtain ⟨u,v,l,r,halt⟩ := path
          exact .inr ⟨_,u,v,l,r,.inr (.inl halt)⟩

/-- Check the actual text and its projections using the fixed publisher. -/
def publishGuard {s q yes no} (accepted : recognize s = some q)
    (tail : Continuations s q yes no) : Except Diagnostic Output :=
  publish s ⟨s,document q yes no,certificate accepted tail⟩

theorem publishGuard_sound {s q yes no out} {accepted : recognize s = some q}
    {tail : Continuations s q yes no} (ok : publishGuard accepted tail = .ok out) :
    Correct s out := (publish_sound ok).2

/-! ## Bounded recovery of complete, closed arms

Each branch starts in the actual post-guard memory image. A branch may
finish anywhere in the source. The byte after a terminal is not assumed
to be executable, and branch targets need not be adjacent. Every accepted
instruction still has a physical site in the original byte array.
-/

private def atArm (q : Guard) (pc : UInt256) : Local :=
  {pc, memory := initialMemory q, words := 3}

private def exitExpr : Outcome → Expr
  | .stop => .apply "stop" [] []
  | .returned data => .apply "return" [] [.literal (.bytes data)]
  | .reverted data => .apply "revert" [] [.literal (.bytes data)]

private def exitEvents (i : Invocation) (g : Nat) (out : Outcome) : List Event :=
  [.exit (out.mark g).halt g (out.mark g).data ⟨i.accounts,i.substate⟩]

/-- The already-metered exit incurs no second charge. The certificate
    checks the actual high-language argument evaluation and native exit. -/
private theorem highExit (entry : Local) (d : Document) (i : Invocation) (g : Nat) (o : Outcome) :
    ∃ y, Segment (language d) (mk i entry (.eval (.meter [] (exitExpr o))) [] g)
      (exitEvents i g o) y ∧ y.done = true := by
  let k := entry
  let evm := k.frame .empty i g
  let endAt := fun (o : Outcome) =>
    Machine.mk {evm with halt := (o.mark g).halt, hReturn := (o.mark g).data} (.values []) [] []
  let setup := fun c ks => mk i k c ks g
  have payEnd : Segment (language d) (setup (.eval (.meter [] (exitExpr o))) []) []
      (setup (.eval (exitExpr o)) []) := ⟨0,Steps.one rfl⟩
  refine ⟨endAt o,concat payEnd ?_,by cases o <;> rfl⟩
  cases o with
  | stop =>
    exact ⟨1,Steps.cons (a := []) (y := setup (.args (.prim "stop" []) [] []) []) rfl
      (Steps.one rfl)⟩
  | returned data =>
    let t := Target.prim "return" []
    let v := EvmLang.Scalar.bytes data
    exact ⟨4,Steps.cons (a := []) (y := setup (.args t [] [.literal v]) []) rfl
      (Steps.cons (a := []) (y := setup (.eval (.literal v)) [.collect t [] []]) rfl
      (Steps.cons (a := []) (y := setup (.values [v]) [.collect t [] []]) rfl
      (Steps.cons (a := []) (y := setup (.args t [v] []) []) rfl (Steps.one rfl))))⟩
  | reverted data =>
    let t := Target.prim "revert" []
    let v := EvmLang.Scalar.bytes data
    exact ⟨4,Steps.cons (a := []) (y := setup (.args t [] [.literal v]) []) rfl
      (Steps.cons (a := []) (y := setup (.eval (.literal v)) [.collect t [] []]) rfl
      (Steps.cons (a := []) (y := setup (.values [v]) [.collect t [] []]) rfl
      (Steps.cons (a := []) (y := setup (.args t [v] []) []) rfl (Steps.one rfl))))⟩

private structure Arm (s : ByteArray) (entry k : Local) where
  rows : List Row
  out : Outcome
  physical : ∀ row ∈ rows, row.Physical s
  closes : ∀ (i : Invocation), ordinary i → ∀ (g : Nat) (d : Document),
    ∃ es x y, Segment reference (k.frame s i g) es x ∧ Segment (language d)
      (mk i entry (.eval (.meter (rows.map fun r => .fixed r.cost) (exitExpr out))) [] g)
      es y ∧ x.isDone = true ∧ y.done = true

private def Arm.body {s entry k} (a : Arm s entry k) : Expr :=
  .meter (a.rows.map fun r => .fixed r.cost) (exitExpr a.out)

private def Arm.prepend {src entry k next} (tail : Arm src entry next) (row : Row)
    (physical : row.Physical src)
    (source : ∀ i : Invocation, ordinary i →
      Pays reference i (k.frame src i) (next.frame src i) row.cost) : Arm src entry k :=
  ⟨row::tail.rows,tail.out,by
    intro r mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact physical
    · exact tail.physical r later,
   fun i normal g d => by
    have low := source i normal g
    have high := meter d i entry row.cost (tail.rows.map fun r => .fixed r.cost)
      (exitExpr tail.out) [] g
    by_cases enough : row.cost ≤ g
    · obtain ⟨es,x,y,left,right,done⟩ := tail.closes i normal (g-row.cost) d
      exact ⟨es,x,y,concat (low.1 enough) left,concat (high.1 enough) right,done⟩
    · obtain ⟨x,left,hx⟩ := low.2 enough
      obtain ⟨y,right,hy⟩ := high.2 enough
      exact ⟨_,x,y,left,right,hx,hy⟩⟩

private structure Transfer (src : ByteArray) (k : Local) where
  next : Local
  row : Row
  physical : row.Physical src
  pays : ∀ i : Invocation, ordinary i → Pays reference i (k.frame src i) (next.frame src i) row.cost

private def jumpOp (conditional : Bool) : Extra := if conditional then .jump else .go

private def nextJump (src : ByteArray) (k : Local) (conditional : Bool) : Option Local := do
  let dest::xs := k.stack | none
  let (taken,rest) ← if conditional then
    match xs with
    | cond::rest => some (decide (cond.toNat ≠ 0),rest)
    | [] => none
    else some (true,xs)
  if taken then
    if Decode.isValidJumpDest src dest.toNat then return {k with pc := dest,stack := rest}
    else none
  return k.advance 1 rest

private theorem nextJump_run {src k conditional next} (accepted : nextJump src k conditional = some next)
    (i : Invocation) (g : Nat) (paid : Gas.baseCost .Osaka (jumpOp conditional).op ≤ g) :
    let t := k.frame src i g
    (jumpOp conditional).run t (t.consumeGas _ paid) =
      .ok (next.frame src i (g-Gas.baseCost .Osaka (jumpOp conditional).op)) := by
  cases st : k.stack with
  | nil => simp [nextJump,st] at accepted
  | cons dest xs =>
    cases conditional with
    | false =>
      by_cases valid : Decode.isValidJumpDest src dest.toNat = true <;>
        simp [nextJump,st,valid] at accepted
      subst next
      simp only [jumpOp,Bool.false_eq_true,if_false,Extra.run,stepF.stackMemFlow,
        show (k.frame src i g).stack = k.stack from rfl,st,
        show (k.frame src i g).executionEnv.code = src from rfl,valid,if_true]
      rfl
    | true =>
      cases xs with
      | nil => simp [nextJump,st] at accepted
      | cons cond rest =>
        by_cases zero : cond.toNat = 0 <;> by_cases valid : Decode.isValidJumpDest src dest.toNat = true <;>
          simp [nextJump,st,zero,valid] at accepted <;> subst next <;>
          simp only [jumpOp,if_true,Extra.run,stepF.stackMemFlow,
            show (k.frame src i g).stack = k.stack from rfl,st,
            show (k.frame src i g).executionEnv.code = src from rfl,zero,valid,if_false] <;> rfl

private def transfer? (src : ByteArray) (k : Local) : Option (Transfer src k) := do
  let some byte := src[k.pc.toNat]? | none
  guard (byte == 0x56 || byte == 0x57)
  let conditional := byte == 0x57
  let op := jumpOp conditional
  let cost := Gas.baseCost .Osaka op.op
  if valid : Valid src k.pc op.op none then
    if cap : k.stack.length+op.op.pushArity ≤ 1024+op.op.popArity then
      match found : nextJump src k conditional with
      | none => none
      | some next =>
        let b := src[k.pc.toNat]?.getD 0
        let row : Row := ⟨k.pc.toNat,1+pushWidth b,b.toNat,cost⟩
        return ⟨next,row,by
          refine ⟨b,valid.1,rfl,rfl,?_⟩
          obtain ⟨inside,_⟩ := getElem?_eq_some_iff.mp valid.1
          have fits := valid.2.1
          change k.pc.toNat + (1+pushWidth b) ≤ src.size
          change pushWidth b ≤ src.size - (k.pc.toNat+1) at fits
          omega,fun i reg => extraPays reg op valid cap (nextJump_run found i)⟩
    else none
  else none

/-- A fee for every decoded instruction, in order. All intermediate
    arithmetic and memory effects are evaluated by the checked site rules.
    The exit can return any statically known byte string in their domain. -/
private def arm? (s : ByteArray) (entry k : Local) : Nat → Option (Arm s entry k)
  | 0 => none
  | fuel+1 => do
    if let some j := transfer? s k then
      let tail ← arm? s entry j.next fuel
      return tail.prepend j.row j.physical j.pays
    let site ← site? s k
    match found : effect? k site.imm site.op with
    | none => none
    | some ⟨cost,change⟩ =>
      let row := site.row cost
      match form : change with
      | .more next =>
        let tail ← arm? s entry next fuel
        have valid : Valid s k.pc site.op.operation site.imm := by
          unfold Valid
          simp only [site.physical,Option.getD_some]
          exact ⟨True.intro,site.complete,site.instruction⟩
        return tail.prepend row (site.row_physical _) (fun _ reg =>
          localPays reg site.op _ cost valid site.capacity (form ▸ found))
      | .exit next out =>
        return ⟨[row],out,by
          intro r mem
          cases List.mem_singleton.mp mem
          exact site.row_physical _,
          fun i reg g d => by
            have step := (site.step i g reg).trans (effect_correct k s i g _ _ _ found)
            have dst := meter d i entry cost [] (exitExpr out) [] g
            by_cases ok : cost ≤ g
            · simp only [Effect.apply, if_pos ok,form] at step
              obtain ⟨y,right,done⟩ := highExit entry d i (g-cost) out
              let mark := out.mark (g-cost)
              refine ⟨_,{next.frame s i (g-cost) with halt := mark.halt, hReturn := mark.data},
                y,⟨0,Steps.one ?_⟩,concat (dst.1 ok) right,by cases out <;> rfl,done⟩
              change some (Osaka.next (k.frame s i g),observe (k.frame s i g) _) = _
              rw [step,silentSite site i reg]
              cases out <;> rfl
            · simp only [Effect.apply,if_neg ok] at step
              obtain ⟨y,right,done⟩ := dst.2 ok
              refine ⟨_,{k.frame s i g with halt := .Exception .OutOfGas},y,
                ⟨0,Steps.one ?_⟩,right,rfl,done⟩
              change some (Osaka.next (k.frame s i g),observe (k.frame s i g) _) = _
              rw [step,silentSite site i reg]
              rfl⟩

/-- A closed path may terminate before compiler metadata or an immutable-data
    suffix. Its physical rows cover the path that actually executes. -/
private def entryPath? (src : ByteArray) := arm? src {} {} (min (src.size+1) 4096)

def entryRows? (src : ByteArray) : Option (List Row) :=
  (entryPath? src).map (·.rows)

def entryEvidence? (src : ByteArray) : Option Evidence := do
  let a ← entryPath? src
  let d : Document := ⟨[],a.body,[]⟩
  return ⟨src,d,ofFinite (by
    intro i
    cases active : precompileActive (i.start src) with
    | true => exact precompileEntry src d i active
    | false =>
      have inactive : precompileActive ((input i).start []) = false := active
      have start : d.step (d.start (input i)) = some (mk i {} (.eval a.body) [] i.gas,[]) := by
        rw [Document.step,if_neg (Bool.eq_false_iff.mp (show (d.start (input i)).done = false from rfl))]
        change transition d ⟨(input i).start [],.start d.body,[],[]⟩ = _
        simp only [transition,inactive,Bool.false_eq_true,if_false]
        rfl
      obtain ⟨es,x,y,left,right,halt⟩ := a.closes i active i.gas d
      exact ⟨es,x,y,left,concat ⟨0,Steps.one start⟩ right,halt⟩)⟩

/-- Closing both arms makes the dispatcher a complete program. The short
    arm starts at the JUMPDEST itself. This is significant with exactly
    39 units of gas, when reaching the guard is possible but paying for a
    taken destination is not. -/
private def closeArms {s q}
    (yes : Arm s (readHigh q) (atArm q q.dest.value)) (no : Arm s (readHigh q) (atArm q q.fallthrough)) :
    Continuations s q yes.body no.body where
  rel x y := (x.isDone = true ∧ y.done = true) ∨ ∃ i : Invocation, ordinary i ∧
    ∃ g, x = (boundary q i).frame s i g ∧ y = resumeAt q i yes.body no.body g
  accepts i reg _ := .inr ⟨i,reg,_,rfl,rfl⟩
  valid := by
    rintro x y (halt | ⟨i,reg,g,rfl,rfl⟩)
    · exact .inl halt
    let d := document q yes.body no.body
    cases h : q.short i with
    | false =>
      obtain ⟨es,u,v,left,right,done⟩ := no.closes i reg g d
      simp only [boundary,Guard.successor,resumeAt,h,Bool.false_eq_true,if_false]
      exact .inr ⟨es,u,v,left,right,.inl done⟩
    | true =>
      obtain ⟨es,u,v,left,right,done⟩ := yes.closes i reg g d
      simp only [boundary,Guard.successor,resumeAt,h,if_true]
      exact .inr ⟨es,u,v,left,right,.inl done⟩

private structure Plan (s : ByteArray) where
  guard : Guard
  matched : recognize s = some guard
  yes : Arm s (readHigh guard) (atArm guard guard.dest.value)
  no : Arm s (readHigh guard) (atArm guard guard.fallthrough)

/-- Fuel limits the compiler, never the gas budget or invocation domain.
    An unsupported or unterminated arm makes the entire plan unavailable. -/
private def plan? (s : ByteArray) : Option (Plan s) := do
  match matched : recognize s with
  | none => none
  | some q =>
    let yes ← arm? s (readHigh q) (atArm q q.dest.value) 128
    let no ← arm? s (readHigh q) (atArm q q.fallthrough) 128
    return ⟨q,matched,yes,no⟩

/-- Source sites for the two branches, in short-input / long-input order.
    A shared tail may legitimately occur in both lists. -/
def rows? (s : ByteArray) : Option (List Row × List Row) := do
  let p ← plan? s
  return (p.yes.rows,p.no.rows)

theorem rows_physical {s yes no} (ok : rows? s = some (yes,no)) :
    (∀ r ∈ yes, r.Physical s) ∧ (∀ r ∈ no, r.Physical s) := by
  unfold rows? at ok
  cases h : plan? s with
  | none => simp [h] at ok
  | some p =>
    simp [h] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨p.yes.physical,p.no.physical⟩

def evidence? (s : ByteArray) : Option Evidence := do
  let p ← plan? s
  return ⟨s,document p.guard p.yes.body p.no.body,
    certificate p.matched (closeArms p.yes p.no)⟩

def produce : Producer := fun s =>
  match evidence? s with
  | some e => .ok e
  | none => .error ⟨none,none,"expected a length guard with two certified terminating arms"⟩

theorem produce_sound {s out} (ok : decompile produce s = .ok out) :
    Correct s out := actual_output_sound produce _ (fun _ => rfl) ok

end Decompiler.High.Dispatcher
