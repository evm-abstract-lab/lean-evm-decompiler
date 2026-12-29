import Decompiler.High.Dispatcher

/-!
Local simulation cuts for stack-to-expression translation. The source stack
is an interpretation of named operands in the target's live lexical scope.
PC and the operand stack are internal to the source machine. The two machines
share the entire world, memory, gas, code as data and message environment.
-/
namespace Decompiler.High.Flow

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Imm)
open Decompiler.High.Dispatcher (Valid)

structure Ready (src : ByteArray) (s : State) : Prop where
  running : s.halt = .Running
  top : s.callStack = []
  code : s.executionEnv.code = src
  osaka : s.executionEnv.fork = .Osaka
  inactive : precompileActive s = false

def raw (s : State) (pc : UInt256) (vs : List UInt256) : State := {s with pc,stack := vs}

theorem Ready.live {src s} (h : Ready src s) : s.isDone = false := by
  simp [State.isDone,State.isHalted,State.isRunning,h.running]

theorem Ready.raw {src s} (h : Ready src s) (pc vs) : Ready src (raw s pc vs) :=
  ⟨h.running,h.top,h.code,h.osaka,h.inactive⟩

def callOperation (op : Operation) (s paid : State) (imm : Imm) : Except ExecutionException State :=
  match op with
  | .StopArith op => stepF.stopArith s paid op
  | .CompBit op => stepF.compBit s paid op
  | .Keccak op => stepF.keccak s paid op
  | .Env op => stepF.env s paid op
  | .Block op => stepF.block s paid op
  | .StackMemFlow op => stepF.stackMemFlow s paid op
  | .Push op => stepF.push s paid op imm
  | .Dup op => stepF.dup s paid op
  | .Swap op => stepF.swap s paid op
  | .DupN op => stepF.dupN s paid op
  | .SwapN op => stepF.swapN s paid op
  | .Exchange op => stepF.exchange s paid op
  | .Log op => stepF.log s paid op
  | .System op => stepF.system s paid op

def runOp (op : Operation) (s : State) (imm : Imm) : State :=
  let cost := Gas.baseCost .Osaka op
  DecompilerBase.Formal.finish s (if p : cost ≤ s.gasAvailable then
    callOperation op s (s.consumeGas _ p) imm else .error .OutOfGas)

theorem instruction {src s pc vs op imm} (ready : Ready src s) (site : Valid src pc op imm)
    (cap : vs.length + op.pushArity ≤ 1024 + op.popArity) :
    Osaka.next (raw s pc vs) = runOp op (raw s pc vs) imm := by
  let r := raw s pc vs
  have byte : r.executionEnv.code[r.pc.toNat]? = some (src[pc.toNat]?.getD 0) := by
    change s.executionEnv.code[pc.toNat]? = _; rw [ready.code]; exact site.1
  have full : pushWidth (src[pc.toNat]?.getD 0) - (r.executionEnv.code.size-(r.pc.toNat+1)) = 0 := by
    change _ - (s.executionEnv.code.size-(pc.toNat+1)) = 0
    rw [ready.code]; exact Nat.sub_eq_zero_of_le site.2.1
  have decoded : r.decoded = some (op,imm) := by
    unfold State.decoded
    change (do let (o,j) ← Decode.decodeAt s.executionEnv.code pc.toNat
               if o.availableInFork s.executionEnv.fork then some (o,j) else none) = _
    rw [ready.code,ready.osaka]
    exact site.2.2
  change Osaka.padFinalPush r (stepF r) = _
  unfold Osaka.padFinalPush
  simp only [byte,full,beq_self_eq_true,Bool.true_or,ite_true]
  change DecompilerBase.Formal.finish r (stepFE r) = _
  unfold runOp
  congr 1
  unfold stepFE
  simp only [Id.run,show r.halt = .Running from ready.running]
  split
  · rename_i active
    change precompileActive s = true at active
    simp [ready.inactive] at active
  · have fits : r.stack.length+op.pushArity ≤ 1024+op.popArity := cap
    simp only [decoded,ite_eq_right (Nat.not_lt.mpr fits)]
    have fork : r.fork = .Osaka := ready.osaka
    rw [fork]
    cases op <;> rfl

theorem instructionEvents {src s pc vs op imm} (ready : Ready src s) (site : Valid src pc op imm)
    (t : State) : observe (raw s pc vs) t = operationEvents op (raw s pc vs) t ++ observeExit t := by
  have rd : (raw s pc vs).decoded = some (op,imm) := by
    unfold State.decoded
    change (do let (o,j) ← Decode.decodeAt s.executionEnv.code pc.toNat
               if o.availableInFork s.executionEnv.fork then some (o,j) else none) = _
    rw [ready.code,ready.osaka]
    exact site.2.2
  have live : (raw s pc vs).isRunning = true := by simp [State.isRunning,raw,ready.running]
  simp [observe,live,show precompileActive (raw s pc vs) = false from ready.inactive,State.decodedOp,rd]

inductive Arg where
  | literal (v : UInt256)
  | local (id : Nat)
  /-- A checked range on a live word. A negative word excludes the signed
      minimum, for which modular negation does not change the sign. -/
  | signed (id : Nat) (negative : Bool)
  /-- A half-open interval on the unsigned representation. Facts live on
      the operand, so an unrelated binding with the same ID cannot use them. -/
  | bounded (id lo hi : Nat)
  /-- Only the low bits of a loaded word have a known producer. The
      high bytes may still come from an earlier write to the buffer. -/
  | fragment (id bits low : Nat)
  /-- A finite set of original return words. At a shared region both
      the producing edge and the consuming transfer check membership. -/
  | choices (id : Nat) (labels : List Nat)
  deriving Repr, DecidableEq

def Arg.expr : Arg → Expr
  | .literal v => .literal (.uint v)
  | .local n | .signed n _ | .bounded n .. | .fragment n .. | .choices n _ => .var n

def Arg.binding : Arg → Option Nat
  | .local n | .signed n _ | .bounded n .. | .fragment n .. | .choices n _ => some n
  | .literal _ => none

def Arg.inRange (negative : Bool) (v : UInt256) : Bool :=
  if negative then decide (UInt256.size/2 < v.toNat)
  else decide (v.toNat < UInt256.size/2)

def Arg.word (env : Locals) : Arg → Option UInt256
  | .literal v => some v
  | .local n => do
    let .uint v ← env.lookup n | none
    return v
  | .signed n neg => do
    let .uint v ← env.lookup n | none
    if inRange neg v then some v else none
  | .bounded n lo hi => do
    let .uint v ← env.lookup n | none
    if lo ≤ v.toNat ∧ v.toNat < hi then some v else none
  | .fragment n bits low => do
    let .uint v ← env.lookup n | none
    if v.toNat % 2^bits = low then some v else none
  | .choices n labels => do
    let .uint v ← env.lookup n | none
    if labels.contains v.toNat then some v else none

theorem Arg.choices_word {env : Locals} {n labels v} :
    word env (.choices n labels) = some v ↔
      env.lookup n = some (.uint v) ∧ v.toNat ∈ labels := by
  cases found : env.lookup n with
  | none => simp [word,found]
  | some value =>
    cases value <;> simp [word,found]
    grind

theorem Arg.fragment_word {env : Locals} {n bits low v} :
    word env (.fragment n bits low) = some v ↔
      env.lookup n = some (.uint v) ∧ v.toNat % 2^bits = low := by
  cases found : env.lookup n with
  | none => simp [word,found]
  | some val =>
    cases val <;> simp [word,found]
    grind

theorem Arg.bounded_word {env : Locals} {n lo hi v} :
    word env (.bounded n lo hi) = some v ↔
      env.lookup n = some (.uint v) ∧ lo ≤ v.toNat ∧ v.toNat < hi := by
  cases found : env.lookup n with
  | none => simp [word,found]
  | some val =>
    cases val <;> simp [word,found]
    grind

theorem Arg.signed_word {env : Locals} {n neg v} :
    word env (.signed n neg) = some v ↔ env.lookup n = some (.uint v) ∧ inRange neg v = true := by
  cases found : env.lookup n with
  | none => simp [word,found]
  | some val =>
    cases val <;> simp [word,found]
    grind

def arguments (env : Locals) (xs : List Arg) : Option (List UInt256) := xs.mapM (Arg.word env)

/-- The union of the independently sound local simulations. It includes
    cyclic executions and open-world child messages with arbitrarily many
    transitions. No gas or termination assumption is needed to compose cuts. -/
def Linked (d : Document) (x : State) (y : Machine) : Prop :=
  ∃ r, Aligned reference (language d) r ∧ r x y

theorem Linked.aligned (d : Document) : Aligned reference (language d) (Linked d) := by
  rintro x y ⟨r,h,cut⟩
  rcases h x y cut with done|⟨es,u,v,l,t,rest⟩
  · exact .inl done
  · exact .inr ⟨es,u,v,l,t,r,h,rest⟩

theorem Linked.done {d : Document} {x : State} {y : Machine} (lo : x.isDone = true) (hi : y.done = true) : Linked d x y :=
  ⟨fun s m => s.isDone = true ∧ m.done = true,fun _ _ ended => .inl ended,lo,hi⟩

theorem Linked.join {d x y u v es} (low : Segment reference x es u) (high : Segment (language d) y es v)
    (rest : Linked d u v) : Linked d x y := by
  refine ⟨fun a b => (a = x ∧ b = y) ∨ Linked d a b,?_,.inl ⟨rfl,rfl⟩⟩
  rintro a b (⟨rfl,rfl⟩|old)
  · exact .inr ⟨es,u,v,low,high,.inr rest⟩
  · rcases aligned d a b old with ended|⟨xs,k,m,l,t,next⟩
    · exact .inl ended
    · exact .inr ⟨xs,k,m,l,t,.inr next⟩

theorem Linked.before {d : Document} {x : State} {y z : Machine} (live : x.isDone = false) (step : d.step y = some (z,[]))
    (tail : Linked d x z) : Linked d x y := by
  rcases aligned d x z tail with ended|⟨es,a,b,l,⟨n,t⟩,next⟩
  · have halt : x.isDone = true := ended.1
    simp_all
  · exact join l ⟨n+1,Steps.cons step t⟩ next

/-- A structured region may return explicit loop-carried words. At an open
    cut only a finite sequence of silent lexical transfers can remain. The
    final certificate discharges every such cut with a positive source and
    language transition or a common message exit. -/
def Frontier (d : Document) (cut : State → Machine → Prop) (x : State) (y : Machine) : Prop :=
  ∃ n z, Steps (language d) n y [] z ∧ cut x z

def OpenAligned (d : Document) (cut rel : State → Machine → Prop) : Prop :=
  ∀ x y, rel x y →
    (Frontier d cut x y ∨ (x.isDone = true ∧ y.done = true)) ∨
    ∃ es x' y', Segment reference x es x' ∧ Segment (language d) y es y' ∧ rel x' y'

def Open (d : Document) (cut : State → Machine → Prop) (x : State) (y : Machine) : Prop :=
  ∃ rel, OpenAligned d cut rel ∧ rel x y

theorem Open.aligned {d cut} : OpenAligned d cut (Open d cut) := by
  rintro x y ⟨rel,step,h⟩
  rcases step x y h with endAt|⟨es,u,v,l,r,next⟩
  · exact .inl endAt
  · exact .inr ⟨es,u,v,l,r,rel,step,next⟩

theorem Open.ofClosed {d cut x y} (h : Linked d x y) : Open d cut x y := by
  obtain ⟨rel,step,root⟩ := h
  refine ⟨rel,?_,root⟩
  intro a b related
  rcases step a b related with exit|advance
  · exact .inl (.inr exit)
  · exact .inr advance

theorem Open.done {d cut} {x : State} {y : Machine} (l : x.isDone = true) (r : y.done = true) :
    Open d cut x y := ⟨fun a b => a.isDone = true ∧ b.done = true,fun _ _ h => .inl (.inr h),l,r⟩

theorem Open.boundary {d cut x y} (endAt : Frontier d cut x y) : Open d cut x y :=
  ⟨Frontier d cut,fun _ _ h => .inl (.inl h),endAt⟩

theorem Open.join {d cut x y u v es} (low : Segment reference x es u) (high : Segment (language d) y es v)
    (tail : Open d cut u v) : Open d cut x y := by
  refine ⟨fun a b => (a = x ∧ b = y) ∨ Open d cut a b,?_,.inl ⟨rfl,rfl⟩⟩
  rintro a b (⟨rfl,rfl⟩|old)
  · exact .inr ⟨es,u,v,low,high,.inr tail⟩
  · rcases aligned a b old with halted|⟨xs,k,m,l,r,linked⟩
    · exact .inl halted
    · exact .inr ⟨xs,k,m,l,r,.inr linked⟩

theorem Open.before {d : Document} {cut} {x : State} {y z : Machine}
    (live : x.isDone = false) (step : d.step y = some (z,[])) (tail : Open d cut x z) : Open d cut x y := by
  rcases aligned x z tail with (⟨n,last,t,port⟩|done)|⟨es,a,b,l,⟨n,t⟩,next⟩
  · exact boundary ⟨n+1,last,Steps.cons (a := []) step t,port⟩
  · simp_all
  · exact join l ⟨n+1,Steps.cons step t⟩ next

/-- Close an iteration without a bound on its execution count. Both sides
    make progress after returning to a header, including OOG at its JUMPDEST. -/
theorem Open.discharge {d cut} (back : ∀ x y, cut x y →
    ∃ es u v, Segment reference x es u ∧ Segment (language d) y es v ∧ Open d cut u v) :
    Aligned reference (language d) (Open d cut) := by
  intro x y pair
  rcases aligned x y pair with (⟨n,last,admin,arrived⟩|done)|more
  · obtain ⟨es,u,v,lo,⟨m,hi⟩,along⟩ := back x last arrived
    exact .inr ⟨es,u,v,lo,⟨m+n,by simpa only [List.nil_append,Nat.succ_add] using admin.append hi⟩,along⟩
  · exact .inl done
  · exact .inr more

theorem Open.weaken {d p q x y} (liftCut : ∀ a b, p a b → q a b) (h : Open d p x y) : Open d q x y := by
  refine ⟨Open d p,?_,h⟩
  intro a b inside
  rcases aligned a b inside with (⟨n,z,t,hit⟩|done)|more
  · exact .inl (.inl ⟨n,z,t,liftCut a z hit⟩)
  · exact .inl (.inr done)
  · exact .inr more

/-- Close only the recurrent edge. A loop may also return values across its
    lexical boundary to an enclosing structured continuation. -/
theorem Open.closeBack {d : Document} {recur outer : State → Machine → Prop} {x y}
    (start : Open d (fun a b => recur a b ∨ outer a b) x y)
    (back : ∀ a b, recur a b →
      ∃ es u v, Segment reference a es u ∧ Segment (language d) b es v ∧
        Open d (fun a b => recur a b ∨ outer a b) u v) : Open d outer x y := by
  refine ⟨Open d (fun a b => recur a b ∨ outer a b),?_,start⟩
  intro a b inside
  rcases aligned a b inside with (⟨n,z,t,reached|outside⟩|done)|more
  · obtain ⟨es,u,v,l,⟨m,r⟩,next⟩ := back a z reached
    exact .inr ⟨es,u,v,l,⟨m+n,by simpa only [Nat.succ_add,List.nil_append] using t.append r⟩,next⟩
  · exact .inl (.inl ⟨n,z,t,outside⟩)
  · exact .inl (.inr done)
  · exact .inr more

/-- The lexical suffix of a branch result. The region may only introduce
    names at or above the cutoff. This prevents a new binding in one arm
    from shadowing a value which is read after the join. -/
structure Saved where
  args : List Arg
  limit : Nat
  below : ∀ a ∈ args, ∀ n, a.binding = some n → n < limit
  deriving Repr, DecidableEq

def Saved.empty : Saved := ⟨[],0,by simp⟩

namespace Bounds

def interval : Arg → Nat × Nat
  | .literal v => (v.toNat,v.toNat+1)
  | .bounded _ lo hi => (lo,hi)
  | .signed _ false => (0,UInt256.size/2)
  | .signed _ true => (UInt256.size/2+1,UInt256.size)
  | .fragment _ _ low => (low,UInt256.size)
  | .choices .. => (0,UInt256.size)
  | .local _ => (0,UInt256.size)

theorem within {env a x} (read : Arg.word env a = some x) :
    (interval a).1 ≤ x.toNat ∧ x.toNat < (interval a).2 := by
  have fits : x.toNat < UInt256.size := x.val.isLt
  cases a with
  | literal v => cases read; exact ⟨Nat.le_refl _,Nat.lt_succ_self _⟩
  | bounded => exact (Arg.bounded_word.mp read).2
  | signed id neg =>
    have ok := (Arg.signed_word.mp read).2
    cases neg <;> simp [Arg.inRange,interval] at ok ⊢ <;> omega
  | fragment id bits low =>
    have known := (Arg.fragment_word.mp read).2
    exact ⟨known ▸ Nat.mod_le ..,fits⟩
  | «local» | choices => exact ⟨Nat.zero_le _,fits⟩

end Bounds

/-- Constraints on the actual words crossing a join. An interval is
    accepted only when every incoming word lies in the proposed range.
    A label remains an exact constant to resolve subsequent transfers. -/
inductive Parameter where
  | any
  | exactWord (word : UInt256)
  | bounded (lo hi : Nat)
  | choices (labels : List Nat)
  deriving Repr, DecidableEq

def Parameter.accepts (v : UInt256) : Parameter → Prop
  | .any => True
  | .exactWord x => v = x
  | .bounded lo hi => lo ≤ v.toNat ∧ v.toNat < hi
  | .choices labels => v.toNat ∈ labels

def Parameter.bind (n : Nat) : Parameter → Arg
  | .any => .local n
  | .exactWord x => .literal x
  | .bounded lo hi => .bounded n lo hi
  | .choices labels => .choices n labels

/-- A port passes a prefix of the source stack, preserving any fixed jump
    labels within it. The remaining words must equal the captured operands. -/
structure Outlet where
  pc : UInt256
  fixed : List Parameter
  saved : Saved := .empty
  deriving Repr, DecidableEq

/-- Absolute memory words required on arrival at a shared region. A
    requirement applies to the entire word in the actual EVM buffer. -/
abbrev Cells := List (UInt256 × UInt256)

def HoldsCells (cells : Cells) (mem : ByteArray) : Prop :=
  ∀ p v, (p,v) ∈ cells → MachineState.readWord mem p.toNat = v

theorem emptyCells (mem : ByteArray) : HoldsCells [] mem := by simp [HoldsCells]

/-- A named region of a multi-entry loop. Its tag only selects a
    syntactic arm. The actual incoming values still have to satisfy
    the parameter constraints at the physical destination. -/
structure Route where
  pc : UInt256
  tag : UInt256
  fixed : List Parameter
  padding : Nat
  cells : Cells := []
  deriving Repr, DecidableEq

namespace Route

/-- Constants are already part of the destination interface. Retain
    exactly the components for which the edge supplies a value. -/
def arity : List Parameter → Nat
  | [] => 0
  | .exactWord _::fs => arity fs
  | _::fs => arity fs + 1

def project {α : Type} : List Parameter → List α → List α
  | .exactWord _::fs,_::xs => project fs xs
  | _::fs,x::xs => x :: project fs xs
  | _,_ => []

/-- Number the nonconstant registers from the bottom. Growing or
    shrinking a caller's active operands leaves the preserved registers
    at exactly the same addresses. -/
def ordered {α : Type} (r : Route) (ws : List α) := (project r.fixed ws).reverse

def send (r : Route) (ws : List UInt256) (keep : Nat := 0) :=
  r.tag :: ((r.ordered ws).drop keep ++ List.replicate r.padding 0)

end Route

structure Port extends Outlet where
  exit : Option Outlet := none
  routes : List Route := []
  index : Std.HashMap Nat (List {r : Route // r ∈ routes}) := {}
  deriving Repr

instance : BEq Port where
  beq a b := a.toOutlet == b.toOutlet && a.exit == b.exit && a.routes == b.routes

/-- Every item in a lookup bucket carries membership in the actual
    destination list. An index miss can only suppress a candidate. -/
def Port.many (header : Outlet) (rs : List Route) : Port :=
  let index := rs.attach.foldr (fun r m =>
    m.alter r.val.pc.toNat (fun old => some (r::old.getD []))) ({} : Std.HashMap Nat (List {r : Route // r ∈ rs}))
  ⟨header,none,rs,index⟩

/-- Both continuations can refer to immutable locals of an enclosing
    scope. Every new binding must be fresh for both sets of captures. -/
def floor : Option Port → Nat
  | none => 0
  | some h => max h.saved.limit (h.exit.elim 0 (·.saved.limit))

theorem Port.own (h : Port) : h.saved.limit ≤ floor (some h) := Nat.le_max_left ..

theorem Port.outside {h : Port} {q} (found : h.exit = some q) : q.saved.limit ≤ floor (some h) := by
  simp only [floor,found,Option.elim]
  exact Nat.le_max_right ..

def Port.inLoop (header : Port) (after : Option Port) : Port :=
  {header with exit := (after.filter (·.routes.isEmpty)).map Port.toOutlet, routes := [], index := {}}

def Port.accepts : List Parameter → List UInt256 → Prop
  | [],[] => True
  | f::fs,x::xs => f.accepts x ∧ accepts fs xs
  | _,_ => False

def yieldExpr : List Arg → Expr
  | [] => .literal .unit
  | [arg] => arg.expr
  | args => .tuple (args.map Arg.expr)

def yielded (vs : List UInt256) : List Scalar :=
  match vs with | [] => [.unit] | _ => vs.map Scalar.uint

structure Scope (src : ByteArray) (port : Option Port) (d : Document) where
  cut : State → Machine → Prop
  values : ∀ x y, cut x y → ∃ vs, y.control = .values vs
  valid : Locals → List Kont → Prop
  extend : ∀ added env ks, valid env ks → (∀ n ∈ added.map Prod.fst, floor port ≤ n) →
    valid (added++env) (.pop added.length::ks)
  arrive : ∀ (p : Port), port = some p → p.routes = [] → ∀ s env ks xs kept,
    Ready src s → Port.accepts p.fixed xs → arguments env p.saved.args = some kept → valid env ks →
    Open d cut (raw s p.pc (xs++kept)) ⟨s,.values (yielded (Route.project p.fixed xs)),env,ks⟩
  forward : ∀ (p : Port), port = some p → ∀ r ∈ p.routes, ∀ s env ks xs,
    Ready src s → Port.accepts r.fixed xs → HoldsCells r.cells s.memory →
    arguments env p.saved.args = some ((r.ordered xs).take p.saved.args.length) →
    valid env ks →
    Open d cut (raw s r.pc xs) ⟨s,.values (yielded (r.send xs p.saved.args.length)),env,ks⟩
  leave : ∀ q, port.bind Port.exit = some q → ∀ s env ks xs kept,
    Ready src s → Port.accepts q.fixed xs → arguments env q.saved.args = some kept → valid env ks →
    Open d cut (raw s q.pc (xs++kept)) ⟨s,.transfer (some (yielded (Route.project q.fixed xs))),env,ks⟩

theorem Scope.push {src port d env ks n} (sc : Scope src port d) (v : Scalar)
    (inside : sc.valid env ks) (safe : floor port ≤ n) :
    sc.valid ((n,v)::env) (.pop 1::ks) :=
  sc.extend [(n,v)] env ks inside (by simpa using safe)

def rootScope (src : ByteArray) (d : Document) : Scope src none d where
  cut _ _ := False
  values _ _ impossible := impossible.elim
  valid _ _ := True
  extend _ _ _ _ _ := True.intro
  arrive _ impossible := by contradiction
  forward _ impossible := by contradiction
  leave _ impossible := by contradiction

/-- Every invocation of a suffix accounts for all of its actual events,
    including a gas failure inside the suffix. Lexical cleanup frames below a
    terminal expression are irrelevant to the message exit. -/
def Closes (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port) (body : Expr) : Prop :=
  ∀ (d : Document) (s : State) (env : Locals) (ks : List Kont) (vs : List UInt256),
    Ready src s → arguments env slots = some vs →
    ∀ scope : Scope src port d, scope.valid env ks → Open d scope.cut (raw s pc vs) ⟨s,.eval body,env,ks⟩

structure Region (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port := none) where
  body : Expr
  closes : Closes src pc slots port body

/-- A region conditional on word facts. Such a region is admissible
    only after each incoming transfer establishes the requested words. -/
structure Framed (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port)
    (cells : Cells) where
  body : Expr
  closes : ∀ d s env ks vs, Ready src s → arguments env slots = some vs → HoldsCells cells s.memory →
    ∀ sc : Scope src port d, sc.valid env ks →
      Open d sc.cut (raw s pc vs) ⟨s,.eval body,env,ks⟩

def Region.frame {src pc slots port} (r : Region src pc slots port) (cells : Cells) :
    Framed src pc slots port cells :=
  ⟨r.body,fun d s env ks vs ready vals _ => r.closes d s env ks vs ready vals⟩

def Framed.region {src pc slots port} (r : Framed src pc slots port []) :
    Region src pc slots port :=
  ⟨r.body,fun d s env ks vs ready vals => r.closes d s env ks vs ready vals (emptyCells _)⟩

theorem scopes {d : Document} {a b z : Machine} {es : List Event}
    (step : d.step a = some (b,[])) (tail : Segment (language d) b es z) :
    Segment (language d) a es z := by
  obtain ⟨n,rest⟩ := tail
  exact ⟨n+1,Steps.cons step rest⟩

def startRegion {src} (a : Region src 0 []) :
    let d : Document := ⟨[],a.body,src.data.toList,.evm64⟩
    Certificate src d := by
  let d : Document := ⟨[],a.body,src.data.toList,.evm64⟩
  let sc := rootScope src d
  refine ⟨Open d sc.cut,?_,Open.discharge (fun _ _ impossible => False.elim impossible)⟩
  intro i
  cases active : precompileActive (i.start src) with
  | true =>
    obtain ⟨_,_,_,l,h,lo,hi⟩ := Dispatcher.precompileEntry src d i active
    exact Open.join l h (Open.done lo hi)
  | false =>
    have init : (input i).start d.code = i.start src := by cases src; simp [d,input,Input.start,Invocation.start]
    let s := i.start src
    have r : Ready src s := ⟨rfl,rfl,rfl,rfl,active⟩
    have start : d.step (d.start (input i)) = some (⟨s,.eval a.body,[],[]⟩,[]) := by
      have enter : d.start (input i) = (⟨s,.start d.body,[],[]⟩ : Machine) := by
        unfold Document.start
        rw [init]
      rw [enter,Document.step,ite_eq_right (Bool.eq_false_iff.mp
        (show (Machine.mk s (.start d.body) [] []).done = false from rfl))]
      simp only [transition,show precompileActive s = false from active,Bool.false_eq_true,ite_false]
      rfl
    exact Open.before r.live start (a.closes d s [] [] [] r rfl sc True.intro)

end Decompiler.High.Flow
