import Decompiler.High.Flow.Exit
import Decompiler.High.Flow.StoreBytes
import Decompiler.High.Flow.ReadBytes
import Decompiler.High.Flow.Transfers
import Decompiler.High.Flow.Arithmetic
import Decompiler.High.Flow.Stack
import Decompiler.High.Flow.WordPart

/-!
An immutable value for the bytes reaching a straight-line message exit.
The target never updates the shared buffer in this suffix. Its pending
writes are expressions in the live names. Each source instruction still
pays at its own site. The first load can bind an entire image once, so
the load and the final slice account for aliases without recomputation.
-/
namespace Decompiler.High.Flow.Immutable
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

inductive Image where
  | initial
  | saved (id : Nat)
  | arithmetic (prev : Image) (op : IR.Binary) (a b v : Arg)
  | read (prev : Image) (p value : Arg)
  | store (prev : Image) (p value : Arg)
  | copy (prev : Image) (p offset size : Arg)

def Image.live : Image → List Arg
  | .initial => []
  | .saved id => [.local id]
  | .arithmetic i _ a b v => a::b::v::i.live
  | .store a p v | .read a p v => p::v::a.live
  | .copy a p offset size => p::offset::size::a.live

open Bytes (pack)

def Image.expr : Image → Expr
  | .initial => .buffer
  | .saved id => .var id
  | .read a _ _ | .arithmetic a _ _ _ _ => a.expr
  | .store a p v => .apply "overlay" [] [a.expr,p.expr,pack v]
  | .copy a p pos len => .apply "overlay" [] [a.expr,p.expr,Bytes.slice (.apply "evm.code" [] []) pos len]

/-- The source memory equals the byte value represented in the current
    target environment. The physical buffer may still hold the initial value. -/
inductive Holds (src base : ByteArray) (env : Locals) : Image → ByteArray → Prop where
  | initial : Holds src base env .initial base
  | saved {id data} (lookup : env.lookup id = some (Bytes.snapshot data)) :
      Holds src base env (.saved id) data
  | arithmetic {i mem op a b v x y} (before : Holds src base env i mem)
      (first : Arg.word env a = some x) (second : Arg.word env b = some y)
      (result : Arg.word env v = some (IR.Binary.apply op x y)) :
      Holds src base env (.arithmetic i op a b v) mem
  | read {a mem p v off} (before : Holds src base env a mem)
      (pos : Arg.word env p = some off)
      (value : Arg.word env v = some (MachineState.readWord mem off.toNat)) :
      Holds src base env (.read a p v) mem
  | store {a mem p v off val} (before : Holds src base env a mem)
      (pos : Arg.word env p = some off) (value : Arg.word env v = some val) :
      Holds src base env (.store a p v) (MachineState.writeBytes mem (IR.be32 val) off.toNat)
  | copy {a mem p pos len dst off size} (before : Holds src base env a mem)
      (place : Arg.word env p = some dst) (start : Arg.word env pos = some off)
      (count : Arg.word env len = some size) :
      Holds src base env (.copy a p pos len)
        (MachineState.writeBytes mem (MachineState.readPadded src off.toNat size.toNat) dst.toNat)

private theorem extendWord {n env a v} (x : Scalar) (notBound : Arg.binding a ≠ some n)
    (read : Arg.word env a = some v) : Arg.word ((n,x)::env) a = some v := by
  have free : Fresh n [a] := by simp [Fresh,Ne.symm notBound]
  have initial : arguments env [a] = some [v] := by rw [arguments_cons,read]; rfl
  have next := (arguments_extend (env := env) (value := x) free).trans initial
  rw [arguments_cons] at next
  cases h : a.word ((n,x)::env) <;> simp [h,arguments] at next
  exact congrArg some next

theorem Holds.extend {src base env i mem n} (h : Holds src base env i mem)
    (free : Fresh n i.live) (x : Scalar) : Holds src base ((n,x)::env) i mem := by
  induction h with
  | initial => exact .initial
  | saved lookup =>
    simp [Fresh,Image.live,Arg.binding] at free
    apply saved
    simp [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm free),lookup]
  | arithmetic _ first second value ih =>
    simp only [Fresh,Image.live,List.map_cons,List.mem_cons,not_or] at free
    exact .arithmetic (ih free.2.2.2) (extendWord x (Ne.symm free.1) first)
      (extendWord x (Ne.symm free.2.1) second) (extendWord x (Ne.symm free.2.2.1) value)
  | read prev pos value ih =>
    simp only [Fresh,Image.live,List.map_cons,List.mem_cons,not_or] at free
    exact .read (ih free.2.2) (extendWord x (Ne.symm free.1) pos) (extendWord x (Ne.symm free.2.1) value)
  | store prev pos value ih =>
    simp only [Fresh,Image.live,List.map_cons,List.mem_cons,not_or] at free
    exact .store (ih free.2.2) (extendWord x (Ne.symm free.1) pos) (extendWord x (Ne.symm free.2.1) value)
  | copy prev place start count ih =>
    simp only [Fresh,Image.live,List.map_cons,List.mem_cons,not_or] at free
    exact .copy (ih free.2.2.2) (extendWord x (Ne.symm free.1) place)
      (extendWord x (Ne.symm free.2.1) start) (extendWord x (Ne.symm free.2.2.1) count)

private theorem overlay {src d s env base e p offset data bytes} (r : Ready src s)
    (get : Bytes.Eval d s env e (Bytes.snapshot base)) (pos : Arg.word env p = some offset)
    (content : Bytes.Eval d s env data (Bytes.snapshot bytes)) :
    Bytes.Eval d s env (.apply "overlay" [] [e,p.expr,data])
      (Bytes.snapshot (MachineState.writeBytes base bytes offset.toNat)) := by
  intro ks
  apply Bytes.applyThree r r r get (Bytes.word r pos) content
  change some [Bytes.snapshot (MachineState.writeBytes ⟨base.data.toList.toArray⟩
    ⟨bytes.data.toList.toArray⟩ offset.toNat)] = _
  simp

theorem Holds.eval {src d s env i mem} (r : Ready src s) (h : Holds src s.memory env i mem) :
    Bytes.Eval d s env i.expr (Bytes.snapshot mem) := by
  induction h with
  | initial => exact Bytes.buffer r
  | @saved id data lookup =>
    intro ks
    apply Silent.one
    apply liveStep r
    change (do let v ← env.lookup id; some (machine s env ks (.values [v]),[])) = _
    rw [lookup]; rfl
  | read _ _ _ ih | arithmetic _ _ _ _ ih => exact ih
  | store prev pos value ih =>
    exact overlay r ih pos (Bytes.unary r (SmallConstants.compactArg_eval r value) (Bytes.packValue false _))
  | copy prev place start count ih =>
    have code : Bytes.Eval d s env (.apply "evm.code" [] []) (Bytes.snapshot src) := by
      simpa only [r.code] using (Bytes.code (d := d) (env := env) r)
    exact overlay r ih place (Bytes.slice_eval r code start count)

/-- A terminal suffix need not return to any enclosing continuation.
    A staged prefix must retain a valid scope up to its commit point. -/
inductive Boundary where
  | terminal
  | resume (port : Option Port)

def Boundary.accepts {src port d} (b : Boundary) (sc : Scope src port d)
    (env : Locals) (ks : List Kont) : Prop :=
  match b with
  | .terminal => True
  | .resume q => port = q ∧ sc.valid env ks

def Boundary.floor : Boundary → Nat
  | .terminal => 0
  | .resume p => Flow.floor p

theorem Boundary.push {src port d b env ks n} {sc : Scope src port d}
    (h : Boundary.accepts b sc env ks) (v : Scalar) (safe : b.floor ≤ n) :
    Boundary.accepts b sc ((n,v)::env) (.pop 1::ks) := by
  cases b with
  | terminal => trivial
  | resume q => exact ⟨h.1,sc.push v h.2 (by rw [h.1]; exact safe)⟩

/-- On entry the source owns the latest image. The target has only the
    live words and the original buffer. A resumable prefix must commit
    the exact pending image before handing off to the ordinary region. -/
structure Suffix (src : ByteArray) (pc : UInt256) (args : List Arg) (i : Image)
    (boundary : Boundary := .terminal) where
  body : Expr
  closes : ∀ {port} (d : Document) (s : State) (env : Locals) (ks : List Kont) (vs : List UInt256) (mem : ByteArray),
    Ready src s → arguments env args = some vs → Holds src s.memory env i mem →
    ∀ sc : Scope src port d, boundary.accepts sc env ks →
      Open d sc.cut (raw {s with memory := mem} pc vs) (machine s env ks (.eval body))

def Suffix.region {src pc args port} (a : Suffix src pc args .initial) : Region src pc args port where
  body := a.body
  closes := fun d s env ks vs r vals sc _ => a.closes d s env ks vs s.memory r vals .initial sc True.intro

private theorem readyLow {src s} (r : Ready src s) (mem : ByteArray) :
    Ready src {s with memory := mem} := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

def wire {src pc slots next after op imm i b}
    (site : Valid src pc op imm)
    (cap : slots.length+op.pushArity ≤ 1024+op.popArity)
    (quiet : ∀ x y, operationEvents op x y = [])
    (execute : ∀ s env vs, Ready src s → arguments env slots = some vs →
      ∀ h : Gas.baseCost .Osaka op ≤ s.gasAvailable, ∃ ws,
        arguments env after = some ws ∧
        callOperation op (raw s pc vs) ((raw s pc vs).consumeGas _ h) imm =
          .ok (raw (deduct s (Gas.baseCost .Osaka op)) next ws))
    (tail : Suffix src next after i b) : Suffix src pc slots i b where
  body := meterFirst (.fixed (Gas.baseCost .Osaka op)) tail.body
  closes := fun d _ env ks _ mem r vals h sc inside =>
    enterWiring site cap quiet execute mem r vals sc tail.body (fun ws eq =>
      tail.closes d _ env ks ws mem (r.deduct _) eq h sc inside)

private theorem advance {src s d env ks pc vs mem port op fee cost words out stack body}
    (r : Ready src s) (site : Valid src pc op none)
    (quiet : ∀ x y, operationEvents op x y = [])
    (q : Fee.quote env s.activeWords.toNat fee = some (cost,words))
    (low : let lo := raw {s with memory := mem} pc vs
           Osaka.next lo = if cost ≤ s.gasAvailable then
             raw {Bytes.paidRead s cost words with memory := out} (pc+1) stack else fault lo)
    (sc : Scope src port d)
    (tail : Open d sc.cut (raw {Bytes.paidRead s cost words with memory := out} (pc+1) stack)
      (machine (Bytes.paidRead s cost words) env ks (.eval body))) :
    Open d sc.cut (raw {s with memory := mem} pc vs) (machine s env ks (.eval (meterFirst fee body))) := by
  let t := Bytes.paidRead s cost words
  have live := Bytes.paidReady r cost words
  have rd := readyLow r mem
  have enter := enterFee (d := d) (env := env) (ks := ks) r fee body
  have high := firstStep r (Bytes.charged (d := d) (ks := feeStack body ks) (e := feeOperand body) r q)
  have step := lowStep rd low
  rw [instructionEvents rd site,quiet,List.nil_append] at step
  by_cases enough : cost ≤ s.gasAvailable
  · rw [if_pos enough,observeLive ((readyLow live out).raw _ _)] at step
    have paid : pay s cost words = t := by rw [pay,if_pos enough]; rfl
    rw [paid,observeLive live] at high
    exact Open.join ⟨0,Steps.one step⟩ (enter.finish ⟨0,Steps.one high⟩)
      (resumeFee live sc ((readyLow live out).raw _ _).live body tail)
  · rw [if_neg enough] at step
    rw [show pay s cost words = fault s from if_neg enough] at high
    exact Open.join ⟨0,Steps.one step⟩ (enter.finish ⟨0,Steps.one high⟩)
      (Open.done (rd.raw pc _).faultDone r.faultDone)

private theorem bind {src s d env ks pc vs mem port n expr v body}
    (r : Ready src s) (get : Bytes.Eval d s env expr v) (sc : Scope src port d)
    (tail : Open d sc.cut (raw {s with memory := mem} pc vs)
      (machine s ((n,v)::env) (.pop 1::ks) (.eval body))) :
    Open d sc.cut (raw {s with memory := mem} pc vs)
      (machine s env ks (.eval (.bind false [some n] expr body))) := by
  let k := Kont.bind [some n] body
  have enter : d.step (machine s env ks (.eval (.bind false [some n] expr body))) =
      some (machine s env (k::ks) (.eval expr),[]) := liveStep r rfl
  have save : d.step (machine s env (k::ks) (.values [v])) =
      some (machine s ((n,v)::env) (.pop 1::ks) (.eval body),[]) := by cases v <;> exact liveStep r rfl
  have live := ((readyLow r mem).raw pc vs).live
  apply Open.before live enter
  have finish := Open.before live save tail
  rcases Open.aligned _ _ finish with (⟨n,z,st,arrived⟩|done)|⟨es,l,h,lo,hi,rest⟩
  · obtain ⟨m,t⟩ := (get (k::ks)).then (show Silent d _ _ from ⟨n,st⟩)
    exact Open.boundary ⟨m,z,t,arrived⟩
  · exact (Bool.false_ne_true (live.symm.trans done.1)).elim
  · exact Open.join lo ((get (k::ks)).finish hi) rest

def save {src pc args i} (n : Nat) (free : Fresh n args) (tail : Suffix src pc args (.saved n)) :
    Suffix src pc args i where
  body := .bind false [some n] i.expr tail.body
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    exact bind r (h.eval r) sc (tail.closes d s _ _ vs mem r
      ((arguments_extend free).trans vals) (.saved (by simp [List.lookup])) sc inside)

def store {src pc i b} (p v : Arg) (args : List Arg) (site : Valid src pc .MSTORE none)
    (cap : (p::v::args).length+Operation.MSTORE.pushArity ≤ 1024+Operation.MSTORE.popArity)
    (tail : Suffix src (pc+1) args (.store i p v) b) : Suffix src pc (p::v::args) i b where
  body := meterFirst (.memory 3 (Bytes.operand p) (.const 32) 0) tail.body
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    have fits := argLength vals ▸ cap
    rw [arguments_cons,arguments_cons] at vals
    cases pos : p.word env <;> simp [pos] at vals
    cases val : v.word env <;> simp [val] at vals
    cases kept : arguments env args <;> simp [kept] at vals
    rename_i off x ws
    subst vs
    have low := (instruction (readyLow r mem) site fits).trans
      (Bytes.sourceStore false {s with memory := mem} pc off x ws)
    exact advance r site (fun _ _ => rfl)
      (Bytes.quoteRead s 3 0 pos (show Arg.word env (.literal 32) = some 32 from rfl)) low sc
      (tail.closes d _ env ks ws _ (Bytes.paidReady r _ _) kept (.store h pos val) sc inside)

def codeCopy {src pc i} (p pos len : Arg) (args : List Arg) (site : Valid src pc .CODECOPY none)
    (cap : (p::pos::len::args).length+Operation.CODECOPY.pushArity ≤ 1024+Operation.CODECOPY.popArity)
    (tail : Suffix src (pc+1) args (.copy i p pos len)) : Suffix src pc (p::pos::len::args) i where
  body := meterFirst (.memory 3 (Bytes.operand p) (Bytes.operand len) 3) tail.body
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    have fits := argLength vals ▸ cap
    rw [arguments_cons,arguments_cons,arguments_cons] at vals
    cases place : p.word env <;> simp [place] at vals
    cases start : pos.word env <;> simp [start] at vals
    cases count : len.word env <;> simp [count] at vals
    cases kept : arguments env args <;> simp [kept] at vals
    rename_i dst off size ws
    subst vs
    have low := (instruction (readyLow r mem) site fits).trans
      (Transfers.codeStep (readyLow r mem) pc dst off size ws)
    exact advance r site (fun _ _ => rfl) (Bytes.quoteRead s 3 3 place count) low sc
      (tail.closes d _ env ks ws _ (Bytes.paidReady r _ _) kept (.copy h place start count) sc inside)

/-- A byte expression proven equal to every requested slice of the
    pending image. A hint may choose a different representation only by
    supplying this law for arbitrary incoming memory and live operands. -/
structure Projection (src : ByteArray) (i : Image) where
  expr : Arg → Arg → Expr
  exactBytes : ∀ {d s env mem p n off count},
    Ready src s → Holds src s.memory env i mem →
    Arg.word env p = some off → Arg.word env n = some count →
    Bytes.Eval d s env (expr p n) (Bytes.snapshot (MachineState.readPadded mem off.toNat count.toNat))

def Projection.raw (src : ByteArray) (i : Image) : Projection src i :=
  ⟨Bytes.slice i.expr, fun r h pos len => Bytes.slice_eval r (h.eval r) pos len⟩

def loadIn {src pc i b} (p : Arg) (args : List Arg) (site : Valid src pc .MLOAD none)
    (cap : (p::args).length+Operation.MLOAD.pushArity ≤ 1024+Operation.MLOAD.popArity)
    (n : Nat) (free : Fresh n (p::args)) (keeps : Fresh n i.live)
    (scope : Boundary.floor b ≤ n) (tail : Suffix src (pc+1) (.local n::args) (.read i p (.local n)) b)
    (view : Projection src i := .raw src i) : Suffix src pc (p::args) i b where
  body := meterFirst (.memory 3 (Bytes.operand p) (.const 32) 0)
    (.bind false [some n] (Bytes.unpackWord (view.expr p (.literal 32))) tail.body)
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    have fits := argLength vals ▸ cap
    rw [arguments_cons] at vals
    cases pos : p.word env <;> simp [pos] at vals
    cases kept : arguments env args <;> simp [kept] at vals
    rename_i off ws
    subst vs
    have low := (instruction (readyLow r mem) site fits).trans
      (Bytes.sourceLoad {s with memory := mem} pc off ws)
    have len : Arg.word env (.literal 32) = some 32 := rfl
    apply advance r site (fun _ _ => rfl) (Bytes.quoteRead s 3 0 pos len) low sc
    apply bind (Bytes.paidReady r _ _) (Bytes.unary (Bytes.paidReady r _ _)
      (view.exactBytes (Bytes.paidReady r _ _) h pos len)
      (Bytes.unpackWord_value _ (Proof.Memory.read_size _ _ 32))) sc
    simp only [Fresh,List.map_cons,List.mem_cons,not_or] at free
    exact tail.closes d _ _ _ _ _ (Bytes.paidReady r _ _) (pushLocal free.2 kept)
      (.read (h.extend keeps _) (extendWord _ (Ne.symm free.1) pos) (by simp [Arg.word,List.lookup])) sc
      (Boundary.push inside _ scope)

def load {src pc i} (p : Arg) (args : List Arg) (site : Valid src pc .MLOAD none)
    (cap : (p::args).length+Operation.MLOAD.pushArity ≤ 1024+Operation.MLOAD.popArity)
    (n : Nat) (free : Fresh n (p::args)) (keeps : Fresh n i.live)
    (tail : Suffix src (pc+1) (.local n::args) (.read i p (.local n)))
    (view : Projection src i := .raw src i) : Suffix src pc (p::args) i :=
  loadIn p args site cap n free keeps (Nat.zero_le _) tail view

private def scalarWith {src pc i j b} (o : Operator) (site : Valid src pc o.op none) (args rest : List Arg)
    (arity : args.length = o.op.popArity)
    (cap : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity)
    (n : Nat) (free : Fresh n rest) (safe : b.floor ≤ n)
    (expr : Expr)
    (eval : ∀ {d s env mem input}, Ready src s → Holds src s.memory env i mem → arguments env args = some input →
      Bytes.Eval d s env expr (.uint (o.value input)))
    (result : ∀ {env base mem input}, Holds src base env i mem → arguments env args = some input →
      Holds src base ((n,.uint (o.value input))::env) j mem)
    (tail : Suffix src (pc+1) (.local n::rest) j b) : Suffix src pc (args++rest) i b where
  body := meterFirst (.fixed (Gas.baseCost .Osaka o.op)) (.bind false [some n] expr tail.body)
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    have fits := argLength vals ▸ cap
    rw [arguments_append] at vals
    cases inh : arguments env args <;> simp [inh] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i input remaining
    subst vs
    have len := (argLength inh).trans arity
    have low := (instruction (readyLow r mem) site fits).trans
      (o.metered.source _ pc input remaining (readyLow r mem) len)
    let cost := Gas.baseCost .Osaka o.op
    have paid : Bytes.paidRead s cost s.activeWords.toNat = deduct s cost := by
      have eq : UInt256.ofNat s.activeWords.toNat = s.activeWords := by unfold UInt256.ofNat UInt256.toNat; simp
      simp only [Bytes.paidRead,eq,deduct]
    have q : Fee.quote env s.activeWords.toNat (.fixed cost) = some (cost,s.activeWords.toNat) := rfl
    apply advance (out := mem) (stack := o.value input::remaining) r site o.quiet q _ sc
    · rw [paid]
      apply bind (r.deduct cost) (eval (r.deduct cost) h inh) sc
      exact tail.closes d _ _ _ _ _ (r.deduct cost) (pushLocal free kept) (result h inh) sc
        (Boundary.push inside (.uint (o.value input)) safe)
    · dsimp only; rw [paid]; exact low

def scalar {src pc i b} (o : Operator) (site : Valid src pc o.op none) (args rest : List Arg)
    (arity : args.length = o.op.popArity)
    (cap : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity)
    (n : Nat) (free : Fresh n rest) (keeps : Fresh n i.live) (safe : b.floor ≤ n)
    (tail : Suffix src (pc+1) (.local n::rest) i b) : Suffix src pc (args++rest) i b :=
  scalarWith o site args rest arity cap n free safe (o.expr args)
    (fun r _ read k => o.high _ _ _ k _ _ r read ((argLength read).trans arity))
    (fun h _ => h.extend keeps _) tail

/-- Use an equivalent pair of operands in an expression. This checks
    the value against the current image and lexical scope. The source
    operation continues to use its original operands and checkpoint. -/
structure Inputs (src : ByteArray) (i : Image) (op : IR.Binary) (a b : Arg) where
  left : Arg
  right : Arg
  equiv : ∀ {base env mem x y}, Holds src base env i mem → a.word env = some x → b.word env = some y →
    ∃ u v, left.word env = some u ∧ right.word env = some v ∧ op.apply u v = op.apply x y

def Inputs.direct (src i op a b) : Inputs src i op a b :=
  ⟨a,b,fun _ av bv => ⟨_,_,av,bv,rfl⟩⟩

/-- Keep the actual scalar equation for a later independent byte proof.
    Both inputs must still denote their original words after binding. -/
def remember {src pc i boundary} (op : IR.Binary) (site : Valid src pc (binaryRule op).op none)
    (a b : Arg) (rest : List Arg)
    (cap : (a::b::rest).length+(binaryRule op).op.pushArity ≤ 1024+(binaryRule op).op.popArity)
    (n : Nat) (free : Fresh n (a::b::rest)) (keeps : Fresh n i.live) (safe : boundary.floor ≤ n)
    (tail : Suffix src (pc+1) (.local n::rest) (.arithmetic i op a b (.local n)) boundary)
    (use : Inputs src i op a b := .direct src i op a b) :
    Suffix src pc (a::b::rest) i boundary := by
  have arity : [a,b].length = (binaryRule op).op.popArity := by cases op <;> rfl
  simp only [Fresh,List.map_cons,List.mem_cons,not_or] at free
  refine scalarWith (binaryRule op) site [a,b] rest arity cap n free.2.2 safe
    ((binaryRule op).expr [use.left,use.right]) ?_ ?_ tail
  · intro d s env mem input ready h read
    rw [arguments_cons,arguments_cons] at read
    cases va : a.word env <;> simp [va] at read
    cases vb : b.word env <;> simp [vb,arguments] at read
    rename_i x y
    subst input
    obtain ⟨u,v,left,right,eq⟩ := use.equiv h va vb
    have args : arguments env [use.left,use.right] = some [u,v] := by
      rw [arguments_cons,arguments_cons,left,right]; rfl
    change Bytes.Eval _ _ _ _ (.uint (op.apply x y))
    rw [← eq]
    exact fun k => (binaryRule op).high _ _ _ k _ _ ready args arity
  intro env base mem input h read
  rw [arguments_cons,arguments_cons] at read
  cases va : a.word env <;> simp [va] at read
  cases vb : b.word env <;> simp [vb,arguments] at read
  subst input
  exact .arithmetic (h.extend keeps _) (extendWord _ (Ne.symm free.1) va)
    (extendWord _ (Ne.symm free.2.1) vb) (by simp [Arg.word,List.lookup]; rfl)

/-- Replace only the computed stack word, using a fact proved in the
    current lexical environment. The original gas check still runs here. -/
def reuseBinary {src pc i boundary} (op : IR.Binary) (site : Valid src pc (binaryRule op).op none)
    (a b : Arg) (rest : List Arg)
    (cap : (a::b::rest).length+(binaryRule op).op.pushArity ≤ 1024+(binaryRule op).op.popArity)
    (value : Arg)
    (known : ∀ {base env mem x y}, Holds src base env i mem → Arg.word env a = some x →
      Arg.word env b = some y → Arg.word env value = some (op.apply x y))
    (tail : Suffix src (pc+1) (value::rest) i boundary) : Suffix src pc (a::b::rest) i boundary where
  body := meterFirst (.fixed (Gas.baseCost .Osaka (binaryRule op).op)) tail.body
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    have fits := argLength vals ▸ cap
    rw [arguments_cons,arguments_cons] at vals
    cases left : a.word env <;> simp [left] at vals
    cases right : b.word env <;> simp [right] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i x y ws
    subst vs
    let o := binaryRule op
    let cost := Gas.baseCost .Osaka o.op
    have arity : [x,y].length = o.op.popArity := by cases op <;> rfl
    have low := (instruction (readyLow r mem) site fits).trans
      (o.metered.source _ pc [x,y] ws (readyLow r mem) arity)
    have paid : Bytes.paidRead s cost s.activeWords.toNat = deduct s cost := by
      have eq : UInt256.ofNat s.activeWords.toNat = s.activeWords := by unfold UInt256.ofNat UInt256.toNat; simp
      simp only [Bytes.paidRead,eq,deduct]
    have q : Fee.quote env s.activeWords.toNat (.fixed cost) = some (cost,s.activeWords.toNat) := rfl
    apply advance (out := mem) (stack := op.apply x y :: ws) r site o.quiet q _ sc
    · rw [paid]
      apply tail.closes d _ env ks _ mem (r.deduct cost) _ h sc inside
      rw [arguments_cons,kept,known h left right]; rfl
    · dsimp only; rw [paid]; exact low

/-- An equation proved from the current image can remove a word
    binding. The stack gets the proved literal at the original price. -/
def constantBinary {src pc i} (op : IR.Binary) (site : Valid src pc (binaryRule op).op none)
    (a b : Arg) (rest : List Arg)
    (cap : (a::b::rest).length+(binaryRule op).op.pushArity ≤ 1024+(binaryRule op).op.popArity)
    (value : UInt256)
    (known : ∀ {base env mem x y}, Holds src base env i mem → Arg.word env a = some x →
      Arg.word env b = some y → value = op.apply x y)
    (tail : Suffix src (pc+1) (.literal value::rest) i) : Suffix src pc (a::b::rest) i :=
  reuseBinary op site a b rest cap (.literal value)
    (fun h left right => congrArg some (known h left right)) tail

/-- A pending sum inhabits one source stack name, never a target local.
    Only stack permutations and a load at a literal address may separate
    this definition from the subtraction that consumes it. -/
structure PendingSum (src : ByteArray) (pc : UInt256) (slots : List Arg) (i : Image)
    (name : Nat) (a b : Arg) where
  body : Expr
  closes : ∀ {port} (d : Document) (s : State) (env : Locals) (ks : List Kont)
    (vs : List UInt256) (mem : ByteArray) (x y : UInt256),
    Ready src s → a.word env = some x → b.word env = some y →
    arguments ((name,.uint (x+y))::env) slots = some vs → Holds src s.memory env i mem →
    ∀ sc : Scope src port d, Open d sc.cut (raw {s with memory := mem} pc vs)
      (machine s env ks (.eval body))

namespace PendingSum

def wire {src pc slots next after op imm i name a b}
    (site : Valid src pc op imm)
    (cap : slots.length+op.pushArity ≤ 1024+op.popArity)
    (quiet : ∀ x y, operationEvents op x y = [])
    (execute : ∀ s env vs, Ready src s → arguments env slots = some vs →
      ∀ h : Gas.baseCost .Osaka op ≤ s.gasAvailable, ∃ ws,
        arguments env after = some ws ∧
        callOperation op (raw s pc vs) ((raw s pc vs).consumeGas _ h) imm =
          .ok (raw (deduct s (Gas.baseCost .Osaka op)) next ws))
    (tail : PendingSum src next after i name a b) : PendingSum src pc slots i name a b where
  body := meterFirst (.fixed (Gas.baseCost .Osaka op)) tail.body
  closes := fun d _ env ks _ mem x y r av bv vals h sc =>
    enterWiring site cap quiet execute mem r vals sc tail.body (fun ws eq =>
      tail.closes d _ env ks ws mem x y (r.deduct _) av bv eq h sc)

private theorem swapped {n m : Nat} {x y : Scalar} {env : Locals} {args}
    (ne : n ≠ m) : arguments ((n,x)::(m,y)::env) args = arguments ((m,y)::(n,x)::env) args := by
  have same (k : Nat) : List.lookup k ((n,x)::(m,y)::env) = List.lookup k ((m,y)::(n,x)::env) := by
    by_cases a : k = n
    · subst k; simp [List.lookup,beq_eq_false_iff_ne.mpr ne]
    · simp [List.lookup,beq_eq_false_iff_ne.mpr a]
  have eq : Arg.word ((n,x)::(m,y)::env) = Arg.word ((m,y)::(n,x)::env) := by
    funext arg
    cases arg <;> simp [Arg.word,same]
  unfold arguments
  rw [eq]

def load {src pc args i name a b} (slot : UInt256) (site : Valid src pc .MLOAD none)
    (cap : (Arg.literal slot::args).length+Operation.MLOAD.pushArity ≤ 1024+Operation.MLOAD.popArity)
    (n : Nat) (free : Fresh n (a::b::args)) (ne : name ≠ n) (keeps : Fresh n i.live)
    (view : Projection src i) (tail : PendingSum src (pc+1) (.local n::args) i name a b) :
    PendingSum src pc (.literal slot::args) i name a b where
  body := meterFirst (.memory 3 (.const slot.toNat) (.const 32) 0)
    (.bind false [some n] (Bytes.unpackWord (view.expr (.literal slot) (.literal 32))) tail.body)
  closes := by
    intro port d s env ks vs mem x y r av bv vals h sc
    have fits := argLength vals ▸ cap
    rw [arguments_cons] at vals
    cases kept : arguments ((name,.uint (x+y))::env) args <;> simp [Arg.word,kept] at vals
    rename_i ws
    subst vs
    have low := (instruction (readyLow r mem) site fits).trans
      (Bytes.sourceLoad {s with memory := mem} pc slot ws)
    have pos : Arg.word env (.literal slot) = some slot := rfl
    have len : Arg.word env (.literal 32) = some 32 := rfl
    apply advance r site (fun _ _ => rfl) (Bytes.quoteRead s 3 0 pos len) low sc
    apply bind (Bytes.paidReady r _ _) (Bytes.unary (Bytes.paidReady r _ _)
      (view.exactBytes (Bytes.paidReady r _ _) h pos len)
      (Bytes.unpackWord_value _ (Proof.Memory.read_size _ _ 32))) sc
    simp only [Fresh,List.map_cons,List.mem_cons,not_or] at free
    apply tail.closes d _ _ _ _ mem x y (Bytes.paidReady r _ _) (extendWord _ (Ne.symm free.1) av)
      (extendWord _ (Ne.symm free.2.1) bv) _ (h.extend keeps _) sc
    rw [swapped ne]
    exact pushLocal free.2.2 kept

private def difference (a b q : Arg) : Expr := .apply "-" [] [.apply "+" [] [a.expr,b.expr],q.expr]

private theorem evaluate {src d s env a b q x y z} (r : Ready src s)
    (av : Arg.word env a = some x) (bv : Arg.word env b = some y) (qv : Arg.word env q = some z) :
    Bytes.Eval d s env (difference a b q) (.uint ((x+y)-z)) := by
  have add : Bytes.Eval d s env (.apply "+" [] [a.expr,b.expr]) (.uint (x+y)) :=
    Bytes.binary r (Bytes.word r av) (Bytes.word r bv) rfl
  intro ks
  have start : d.step (machine s env ks (.eval (difference a b q))) =
      some (machine s env ks (.args (.prim "-" []) [] [.apply "+" [] [a.expr,b.expr],q.expr]),[]) :=
    liveStep r rfl
  apply (Silent.one start).then
  apply (evalArg r r add).then
  apply (evalArg r r (Bytes.word r qv)).then
  exact Silent.one (liveStep r rfl)

private theorem paidThree (s : State) :
    Bytes.paidRead s 3 s.activeWords.toNat = deduct s 3 := by
  have eq : UInt256.ofNat s.activeWords.toNat = s.activeWords := by unfold UInt256.ofNat UInt256.toNat; simp
  simp only [Bytes.paidRead,eq,deduct]

private def finishSub {src pc args i name a b} (q : Arg) (site : Valid src pc .SUB none)
    (cap : (Arg.local name::q::args).length+Operation.SUB.pushArity ≤ 1024+Operation.SUB.popArity)
    (free : Fresh name (q::args)) (body : Expr)
    (resume : ∀ {port d s env ks mem ws x y z},
      Ready src s → Arg.word env a = some x → Arg.word env b = some y → Arg.word env q = some z →
      arguments env args = some ws → Holds src s.memory env i mem → ∀ sc : Scope src port d,
      Open d sc.cut (raw {s with memory := mem} (pc+1) (((x+y)-z)::ws)) (machine s env ks (.eval body))) :
    PendingSum src pc (.local name::q::args) i name a b where
  body := meterFirst (.fixed 3) body
  closes := by
    intro port d s env ks vs mem x y r av bv vals h sc
    have fits := argLength vals ▸ cap
    rw [arguments_cons,arguments_extend free,arguments_cons] at vals
    have ghost : Arg.word ((name,.uint (x+y))::env) (.local name) = some (x+y) := by simp [Arg.word,List.lookup]
    cases qv : q.word env <;> simp [qv,ghost] at vals
    cases kept : arguments env args <;> simp [kept] at vals
    rename_i z ws
    subst vs
    have low := (instruction (readyLow r mem) site fits).trans
      ((binaryRule .sub).metered.source _ pc [x+y,z] ws (readyLow r mem) rfl)
    have price : Fee.quote env s.activeWords.toNat (.fixed 3) = some (3,s.activeWords.toNat) := rfl
    apply advance (out := mem) (stack := ((x+y)-z)::ws) r site (fun _ _ => rfl) price _ sc
    · rw [paidThree]
      exact resume (r.deduct 3) av bv qv kept h sc
    · dsimp only; rw [paidThree]; exact low

def consume {src pc args i name a b} (q : Arg) (site : Valid src pc .SUB none)
    (cap : (Arg.local name::q::args).length+Operation.SUB.pushArity ≤ 1024+Operation.SUB.popArity)
    (free : Fresh name (q::args)) (keeps : Fresh name i.live)
    (tail : Suffix src (pc+1) (.local name::args) i) :
    PendingSum src pc (.local name::q::args) i name a b :=
  finishSub q site cap free (.bind false [some name] (difference a b q) tail.body) (by
    intro port d s env ks mem ws x y z r av bv qv kept h sc
    apply bind r (evaluate r av bv qv) sc
    have keep : Fresh name args := fun h => free (List.mem_cons_of_mem _ h)
    exact tail.closes d _ _ _ _ mem r (pushLocal keep kept) (h.extend keeps _) sc True.intro)

/-- Canonical word-built errors use two names for the cursor delta and
    the resulting length. Reassociate the paid subtraction modulo 2^256.
    The reload can differ from the original pointer even on this path. -/
def consumeWidth {src pc args i name b} (width : UInt256) (q : Arg) (site : Valid src pc .SUB none)
    (assoc : ∀ y z : UInt256, width+(y-z) = (width+y)-z)
    (cap : (Arg.local name::q::args).length+Operation.SUB.pushArity ≤ 1024+Operation.SUB.popArity)
    (free : Fresh name (q::args)) (keeps : Fresh name i.live)
    (free' : Fresh (name+1) args) (keeps' : Fresh (name+1) i.live)
    (tail : Suffix src (pc+1) (.local (name+1)::args) i) :
    PendingSum src pc (.local name::q::args) i name (.literal width) b :=
  finishSub q site cap free
    (.bind false [some name] ((binaryRule .sub).expr [b,q])
      (.bind false [some (name+1)] ((binaryRule .add).expr [.literal width,.local name]) tail.body)) (by
    intro port d s env ks mem ws x y z r av bv qv kept h sc
    have eq : width = x := Option.some.inj av
    subst x
    have inputs : arguments env [b,q] = some [y,z] := by rw [arguments_cons,arguments_cons,bv,qv]; rfl
    have delta : Bytes.Eval d s env ((binaryRule .sub).expr [b,q]) (.uint (y-z)) :=
      fun k => (binaryRule .sub).high d s env k _ _ r inputs rfl
    let env' := (name,Scalar.uint (y-z))::env
    have sum : arguments env' [.literal width,.local name] = some [width,y-z] := by
      simp [arguments,Arg.word,List.lookup,env']
    have size : Bytes.Eval d s env' ((binaryRule .add).expr [.literal width,.local name])
        (.uint ((width+y)-z)) := by
      rw [show (width+y)-z = width+(y-z) from (assoc y z).symm]
      exact fun k => (binaryRule .add).high d s env' k _ _ r sum rfl
    apply bind r delta sc
    apply bind r size sc
    have keep : Fresh name args := fun h => free (List.mem_cons_of_mem _ h)
    have same : arguments env' args = some ws := (arguments_extend keep).trans kept
    exact tail.closes d _ _ _ _ mem r (pushLocal free' same)
      ((h.extend keeps _).extend keeps' _) sc True.intro)

def start {src pc args i name a b} (site : Valid src pc .ADD none)
    (cap : (a::b::args).length+Operation.ADD.pushArity ≤ 1024+Operation.ADD.popArity)
    (free : Fresh name args) (use : Inputs src i .add a b)
    (tail : PendingSum src (pc+1) (.local name::args) i name use.left use.right) :
    Suffix src pc (a::b::args) i where
  body := meterFirst (.fixed 3) tail.body
  closes := by
    intro port d s env ks vs mem r vals h sc _
    have fits := argLength vals ▸ cap
    rw [arguments_cons,arguments_cons] at vals
    cases av : a.word env <;> simp [av] at vals
    cases bv : b.word env <;> simp [bv] at vals
    cases kept : arguments env args <;> simp [kept] at vals
    rename_i x y ws
    subst vs
    have low := (instruction (readyLow r mem) site fits).trans
      ((binaryRule .add).metered.source _ pc [x,y] ws (readyLow r mem) rfl)
    have price : Fee.quote env s.activeWords.toNat (.fixed 3) = some (3,s.activeWords.toNat) := rfl
    apply advance (out := mem) (stack := (x+y)::ws) r site (fun _ _ => rfl) price _ sc
    · rw [paidThree]
      obtain ⟨u,v,left,right,eq⟩ := use.equiv h av bv
      change u+v = x+y at eq
      rw [← eq]
      exact tail.closes d _ env ks _ mem u v (r.deduct 3) left right (pushLocal free kept) h sc
    · dsimp only; rw [paidThree]; exact low

end PendingSum

/-- The name resolves to the complete big-endian word, not just the
    bytes written most recently. A possible alias ends the search. -/
structure Forward (i : Image) (p : Arg) where
  value : Arg
  read : ∀ {src base env mem off}, Holds src base env i mem → Arg.word env p = some off →
    value.word env = some (MachineState.readWord mem off.toNat)

def forward? (p : Arg) : (i : Image) → Option (Forward i p)
  | .arithmetic prev .. => do
    let old ← forward? p prev
    return ⟨old.value,by
      intro src base env mem addr h pos
      cases h with | arithmetic prior _ _ _ => exact old.read prior pos⟩
  | .read prev q v => do
    if eq : q = p then
      return ⟨v,by
        subst q
        intro src base env mem off h pos
        cases h with
        | read _ place value => cases place.symm.trans pos; exact value⟩
    else
      let old ← forward? p prev
      return ⟨old.value,by
        intro src base env mem off h pos
        cases h with
        | read before _ _ => exact old.read before pos⟩
  | .store prev q v => do
    if eq : q = p then
      return ⟨v,by
        subst q
        intro src base env mem off h pos
        cases h with
        | store _ place value =>
          cases place.symm.trans pos
          rw [MachineState.readWord,Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _)
            (by simp),Nat.sub_self,Bytes.wholeWord,Proof.Memory.decode_be32]
          exact value⟩
    else
      match hq : q,hp : p with
      | .literal dst,.literal off =>
        if away : off.toNat+32 ≤ dst.toNat ∨ dst.toNat+32 ≤ off.toNat then
          let old ← forward? p prev
          return ⟨old.value,by
            intro src base env mem addr h pos
            cases h with
            | store before place _ =>
              have prior := old.read before pos
              subst p; subst q
              cases place; cases pos
              rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (by rw [Proof.Memory.be32_size]; omega)]
              exact prior⟩
        else none
      | _,_ => none
  | _ => none

def forwardLoad {src pc i b} (p : Arg) (args : List Arg) (site : Valid src pc .MLOAD none)
    (cap : (p::args).length+Operation.MLOAD.pushArity ≤ 1024+Operation.MLOAD.popArity)
    (known : Forward i p) (tail : Suffix src (pc+1) (known.value::args) i b) :
    Suffix src pc (p::args) i b where
  body := meterFirst (.memory 3 (Bytes.operand p) (.const 32) 0) tail.body
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    have fits := argLength vals ▸ cap
    rw [arguments_cons] at vals
    cases pos : p.word env <;> simp [pos] at vals
    cases kept : arguments env args <;> simp [kept] at vals
    rename_i off ws
    subst vs
    have low := (instruction (readyLow r mem) site fits).trans
      (Bytes.sourceLoad {s with memory := mem} pc off ws)
    have len : Arg.word env (.literal 32) = some 32 := rfl
    apply advance r site (fun _ _ => rfl) (Bytes.quoteRead s 3 0 pos len) low sc
    apply tail.closes d _ env ks _ mem (Bytes.paidReady r _ _) _ h sc inside
    rw [arguments_cons,known.read h pos,kept]; rfl

private theorem joinBytes {src s d env a b left right} (r : Ready src s)
    (x : Bytes.Eval d s env a (Bytes.snapshot left))
    (y : Bytes.Eval d s env b (Bytes.snapshot right)) :
    Bytes.Eval d s env (.apply "++" [] [a,b]) (Bytes.snapshot (left ++ right)) := by
  intro ks
  let t := Target.prim "++" []
  have enter : d.step (machine s env ks (.eval (.apply "++" [] [a,b]))) =
      some (machine s env ks (.args t [] [a,b]),[]) := liveStep r rfl
  apply (Silent.one enter).then
  apply (evalArg r r x).then
  apply (evalArg r r y).then
  apply Bytes.compute r
  change some [Scalar.bytes (left.data.toList ++ right.data.toList)] = _
  simp [Bytes.snapshot,ByteArray.data_append]

/-- A range fully supplied by known writes needs no input buffer.
    Coordinates use natural numbers including the end of a write. -/
private structure Piece (i : Image) (p n : Nat) where
  body : Expr
  read : ∀ {src d s env mem}, Ready src s → Holds src s.memory env i mem →
    Bytes.Eval d s env body (Bytes.snapshot (MachineState.readPadded mem p n))

private def piece? : (i : Image) → (p n : Nat) → Option (Piece i p n)
  | .store prev (.literal off) v,p,n => do
    let a := off.toNat
    if disjoint : p+n ≤ a ∨ a+32 ≤ p then
      let old ← piece? prev p n
      return ⟨old.body,by
        intro src d s env mem r h
        cases h with
        | store before pos val =>
          cases pos
          rw [Proof.Memory.outside_slice _ _ _ _ _ (by rw [Proof.Memory.be32_size]; omega)]
          exact old.read r before⟩
    else if stop : p+n ≤ a+32 then
      if starts : a ≤ p then
        return ⟨Bytes.wordPart v (p-a) n,by
          intro src d s env mem r h
          cases h with
          | store before pos val =>
            cases pos
            rw [Proof.Memory.inside_slice _ _ _ _ _ starts (by rw [Proof.Memory.be32_size]; exact stop)]
            exact Bytes.wordPart_eval r val _ _ (by omega)⟩
      else
        let old ← piece? prev p (a-p)
        return ⟨.apply "++" [] [old.body,Bytes.wordPart v 0 (p+n-a)],by
          intro src d s env mem r h
          cases h with
          | store before pos val =>
            cases pos
            rename_i prior word
            have split := Proof.Memory.split_slice (MachineState.writeBytes prior (IR.be32 word) off.toNat) p (a-p) (p+n-a)
            rw [show (a-p)+(p+n-a) = n by omega,show p+(a-p) = a by omega] at split
            rw [split,Proof.Memory.outside_slice _ _ _ _ _ (Or.inl (by omega)),
              Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (by rw [Proof.Memory.be32_size]; omega),
              Nat.sub_self]
            exact joinBytes r (old.read r before) (Bytes.wordPart_eval r val _ _ (by omega))⟩
    else
      let last ← piece? prev (a+32) (p+n-(a+32))
      if starts : a ≤ p then
        return ⟨.apply "++" [] [Bytes.wordPart v (p-a) (a+32-p),last.body],by
          intro src d s env mem r h
          cases h with
          | store before pos val =>
            cases pos
            rename_i prior word
            have split := Proof.Memory.split_slice (MachineState.writeBytes prior (IR.be32 word) off.toNat)
              p (a+32-p) (p+n-(a+32))
            rw [show (a+32-p)+(p+n-(a+32)) = n by omega,show p+(a+32-p) = a+32 by omega] at split
            rw [split,Proof.Memory.inside_slice _ _ _ _ _ starts (by rw [Proof.Memory.be32_size]; omega),
              Proof.Memory.outside_slice _ _ _ _ _ (by rw [Proof.Memory.be32_size]; omega)]
            exact joinBytes r (Bytes.wordPart_eval r val _ _ (by omega)) (last.read r before)⟩
      else
        let first ← piece? prev p (a-p)
        return ⟨.apply "++" [] [.apply "++" [] [first.body,pack v],last.body],by
          intro src d s env mem r h
          cases h with
          | store before pos val =>
            cases pos
            rename_i prior word
            let b := MachineState.writeBytes prior (IR.be32 word) off.toNat
            have split := Proof.Memory.split_slice b p ((a-p)+32) (p+n-(a+32))
            rw [show ((a-p)+32)+(p+n-(a+32)) = n by omega,show p+((a-p)+32) = a+32 by omega] at split
            rw [split,Proof.Memory.split_slice b p (a-p),show p+(a-p) = a by omega]
            unfold b
            rw [Proof.Memory.outside_slice _ _ _ _ _ (Or.inl (by omega)),
              Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (by simp),Nat.sub_self,Bytes.wholeWord,
              Proof.Memory.outside_slice _ _ _ _ _ (by rw [Proof.Memory.be32_size]; omega)]
            exact joinBytes r (joinBytes r (first.read r before)
              (Bytes.unary r (SmallConstants.compactArg_eval r val) (Bytes.packValue false _))) (last.read r before)⟩
  | _,_,_ => none

/-- The chosen presentation of a digest must read precisely the bytes
    of the current image. The proof does not depend on any property of
    the hash beyond equality of its inputs. -/
structure Digest (src : ByteArray) (i : Image) (p n : UInt256) where
  expr : Expr
  eval : ∀ {d s env mem}, Ready src s → Holds src s.memory env i mem →
    Bytes.Eval d s env expr (.uint (keccak256 (MachineState.readPadded mem p.toNat n.toNat)))

def hashWith {src pc i b} (p n : UInt256) (args : List Arg) (site : Valid src pc .KECCAK256 none)
    (cap : (Arg.literal p::.literal n::args).length+Operation.KECCAK256.pushArity ≤ 1024+Operation.KECCAK256.popArity)
    (id : Nat) (free : Fresh id args) (keeps : Fresh id i.live) (safe : b.floor ≤ id)
    (display : Digest src i p n) (tail : Suffix src (pc+1) (.local id::args) i b) :
    Suffix src pc (.literal p::.literal n::args) i b where
  body := meterFirst (.memory 30 (.const p.toNat) (.const n.toNat) 6) (.bind false [some id] display.expr tail.body)
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    have fits := argLength vals ▸ cap
    have pos : Arg.word env (.literal p) = some p := rfl
    have len : Arg.word env (.literal n) = some n := rfl
    rw [arguments_cons,arguments_cons,pos,len] at vals
    cases kept : arguments env args <;> simp [kept] at vals
    rename_i ws
    subst vs
    have low := (instruction (readyLow r mem) site fits).trans
      (Bytes.sourceHash {s with memory := mem} pc p n ws)
    apply advance r site (fun _ _ => rfl) (Bytes.quoteRead s 30 6 pos len) low sc
    apply bind (Bytes.paidReady r _ _) (display.eval (Bytes.paidReady r _ _) h) sc
    exact tail.closes d _ _ _ _ _ (Bytes.paidReady r _ _) (pushLocal free kept) (h.extend keeps _) sc
      (Boundary.push inside _ safe)

/-- Hash only a statically covered window. The hash uses its byte
    expression directly, and the digest is bound once. The memory fee
    retains the original address, length and per-word component. -/
def hash? {src pc i} (p n : UInt256) (args : List Arg) (site : Valid src pc .KECCAK256 none)
    (cap : (Arg.literal p::.literal n::args).length+Operation.KECCAK256.pushArity ≤ 1024+Operation.KECCAK256.popArity)
    (id : Nat) (free : Fresh id args) (keeps : Fresh id i.live)
    (tail : Suffix src (pc+1) (.local id::args) i) :
    Option (Suffix src pc (.literal p::.literal n::args) i) := do
  let data ← piece? i p.toNat n.toNat
  let display : Digest src i p n :=
    ⟨Bytes.unpackWord (.apply "evm.keccak256" [] [data.body]),
      fun ready h => Bytes.digest_eval ready (data.read ready h)⟩
  return hashWith p n args site cap id free keeps (Nat.zero_le _) display tail

private def sliced (i : Image) (p n : Arg) : Expr :=
  match p,n with
  | .literal start,.literal len =>
    match piece? i start.toNat len.toNat with
    | some b => b.body
    | none => Bytes.slice i.expr p n
  | _,_ => Bytes.slice i.expr p n

private theorem sliced_eval {src d s env i mem p n off count}
    (r : Ready src s) (h : Holds src s.memory env i mem)
    (pos : Arg.word env p = some off) (len : Arg.word env n = some count) :
    Bytes.Eval d s env (sliced i p n) (Bytes.snapshot (MachineState.readPadded mem off.toNat count.toNat)) := by
  have conservative := Bytes.slice_eval (d := d) r (h.eval r) pos len
  unfold sliced
  split
  · cases pos; cases len
    split
    · exact Piece.read _ r h
    · exact conservative
  · exact conservative

private def bytes (i : Image) (p n : Arg) : Expr :=
  if n = .literal 0 then .literal (.bytes [])
  else match i with
    | .store _ dst v => if p = dst ∧ n = .literal 32 then pack v else sliced i p n
    | .copy _ dst off len =>
      if p = dst ∧ n = len then Bytes.slice (.apply "evm.code" [] []) off len else sliced i p n
    | _ => sliced i p n

private theorem bytes_eval {src d s env i mem p n off count}
    (r : Ready src s) (h : Holds src s.memory env i mem)
    (pos : Arg.word env p = some off) (len : Arg.word env n = some count) :
    Bytes.Eval d s env (bytes i p n) (Bytes.snapshot (MachineState.readPadded mem off.toNat count.toNat)) := by
  unfold bytes
  split
  · subst n; cases len
    rw [show (0 : UInt256).toNat = 0 from rfl,Proof.Memory.read_empty]
    exact fun _ => Silent.one (liveStep r rfl)
  split
  · split
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      cases len
      cases h with
      | store _ place value =>
        cases place.symm.trans pos
        rw [show (32 : UInt256).toNat = 32 from rfl,
          Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (by simp),Nat.sub_self,Bytes.wholeWord]
        exact Bytes.unary r (SmallConstants.compactArg_eval r value) (Bytes.packValue false _)
    · exact sliced_eval r h pos len
  · split
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      cases h with
      | copy _ place start size =>
        cases place.symm.trans pos
        cases size.symm.trans len
        rw [Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (by simp),Nat.sub_self]
        have exactRead (a : ByteArray) (p n : Nat) :
            MachineState.readPadded (MachineState.readPadded a p n) 0 n = MachineState.readPadded a p n := by
          apply Proof.Memory.bytes_ext (by simp)
          intro j limit
          rw [Proof.Memory.read_size] at limit
          rw [Proof.Memory.read_byte _ _ _ _ limit,Nat.zero_add]
        rw [exactRead,← r.code]
        exact Bytes.slice_eval r (Bytes.code r) start size
    · exact sliced_eval r h pos len
  · exact sliced_eval r h pos len

def Projection.result (src : ByteArray) (i : Image) : Projection src i :=
  ⟨bytes i,fun r h pos len => bytes_eval r h pos len⟩

/-- Finish with the exact bytes in the low frame. The projection is
    checked after charging the final memory expansion. It may use either
    a buffered image or the still-current return data. -/
theorem finish {src pc port d s env ks mem vs} (a : Exit) (p n : Arg) (rest : List Arg)
    (site : Valid src pc a.op none)
    (cap : (p::n::rest).length+a.op.pushArity ≤ 1024+a.op.popArity)
    (r : Ready src s) (contents : arguments env (p::n::rest) = some vs)
    (sc : Scope src port d) (expr : Expr)
    (project : ∀ t addr count, Ready src t → t.memory = s.memory → t.returnData = s.returnData →
      p.word env = some addr → n.word env = some count →
      Bytes.Eval d t env expr (Bytes.snapshot (MachineState.readPadded mem addr.toNat count.toNat))) :
    Open d sc.cut (raw {s with memory := mem} pc vs)
      (machine s env ks (.eval (.meter [.memory 0 (Bytes.operand p) (Bytes.operand n) 0]
        (.apply a.bytesName [] [expr])))) := by
  let source := {s with memory := mem}
  have rd := readyLow r mem
  have all := contents
  rw [arguments_cons,arguments_cons] at contents
  cases wp : p.word env <;> simp [wp] at contents
  cases wn : n.word env <;> simp [wn] at contents
  cases tail : arguments env rest <;> simp [tail] at contents
  rename_i addr count rem
  subst vs
  let lo := raw source pc (addr::count::rem)
  let cost := MachineState.memExpansionDelta s.activeWords.toNat addr.toNat count.toNat
  let words := MachineState.activeWordsAfter s.activeWords.toNat addr.toNat count.toNat
  let fee := Fee.memory 0 (Bytes.operand p) (Bytes.operand n) 0
  let expr := Expr.apply a.bytesName [] [expr]
  have fits := Bytes.bound s.activeWords.toNat addr count s.activeWords.val.isLt
  have q : fee.quote env s.activeWords.toNat = some (cost,words) := by
    simp [fee,Fee.quote,Bytes.resolve wp,Bytes.resolve wn,fits,guard,words,cost]
  have high := Bytes.charged (d := d) (ks := ks) (e := expr) r q
  have low := (instruction rd site (argLength all ▸ cap)).trans (a.windowStep source pc addr count rem)
  have quiet : ∀ x y, operationEvents a.op x y = [] := by cases a <;> exact fun _ _ => rfl
  by_cases enough : cost ≤ s.gasAvailable
  · let next := pay s cost words
    have live : Ready src next := by
      simp only [next,pay,if_pos enough]
      exact ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
    let data := MachineState.readPadded mem addr.toNat count.toNat
    have advance : Osaka.next lo = a.finish (raw {next with memory := mem} pc rem) data := by
      apply low.trans
      unfold Exit.complete
      rw [dif_pos (show lo.canExpandMemory addr.toNat count.toNat from enough)]
      dsimp only [next,data,pay]
      rw [if_pos enough]; rfl
    have step := lowStep rd advance
    rw [instructionEvents rd site,quiet,List.nil_append] at step
    have same : observeExit (a.finish (raw {next with memory := mem} pc rem) data) = observeExit (a.finish next data) := rfl
    rw [same] at step
    have blank : observeExit (pay s cost words) = [] := observeLive live
    rw [blank] at high
    have sameMem : next.memory = s.memory := by unfold next pay; split <;> rfl
    have sameReply : next.returnData = s.returnData := by unfold next pay; split <;> rfl
    have deliver := a.deliver (d := d) (ks := ks) live (project next addr count live sameMem sameReply wp wn)
    exact Open.join ⟨0,Steps.one step⟩ (scopes high (scopes (afterFee live) deliver))
      (Open.done (a.done ((readyLow live mem).raw pc rem) data) (a.done live data))
  · have advance : Osaka.next lo = fault lo := by
      apply low.trans
      unfold Exit.complete
      rw [dif_neg (show ¬lo.canExpandMemory addr.toNat count.toNat from enough)]
    have step := lowStep rd advance
    rw [instructionEvents rd site,quiet,List.nil_append] at step
    have same : observeExit (fault lo) = observeExit (fault s) := rfl
    rw [same] at step
    rw [show pay s cost words = fault s from if_neg enough] at high
    exact Open.join ⟨0,Steps.one step⟩ ⟨0,Steps.one high⟩ (Open.done (rd.raw pc (addr::count::rem)).faultDone r.faultDone)

def window {src pc i} (a : Exit) (p n : Arg) (rest : List Arg) (site : Valid src pc a.op none)
    (cap : (p::n::rest).length+a.op.pushArity ≤ 1024+a.op.popArity)
    (view : Projection src i := .result src i) : Suffix src pc (p::n::rest) i where
  body := .meter [.memory 0 (Bytes.operand p) (Bytes.operand n) 0]
    (.apply a.bytesName [] [view.expr p n])
  closes := by
    intro port d s env ks vs mem r contents h sc _
    apply finish a p n rest site cap r contents sc (view.expr p n)
    intro t addr count live same _ wp wn
    have snapshot : Holds src t.memory env i mem := same.symm ▸ h
    exact view.exactBytes live snapshot wp wn

end Decompiler.High.Flow.Immutable
