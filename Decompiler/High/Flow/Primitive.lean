import Decompiler.High.Flow.Wiring
import Decompiler.High.Flow.Operands

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

theorem arguments_cons (env : Locals) (x : Arg) (xs : List Arg) :
    arguments env (x::xs) = (do let v ← x.word env; let vs ← arguments env xs; return v::vs) := by
  simp [arguments,List.mapM_cons]

theorem arguments_append (env : Locals) (xs ys : List Arg) :
    arguments env (xs++ys) = (do let a ← arguments env xs; let b ← arguments env ys; return a++b) := by
  induction xs with
  | nil => simp [arguments]
  | cons x xs ih =>
    rw [List.cons_append,arguments_cons,ih,arguments_cons]
    cases x.word env <;> cases arguments env xs <;> cases arguments env ys <;> rfl

private theorem literalWords (env : Locals) (xs : List UInt256) :
    arguments env (xs.map Arg.literal) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,arguments_cons,ih]; rfl

/-- A fused pure operation can leave a transient source word with no
    target binding. Specialize the wiring rule to the actual source
    stack, keeping the checkpoint on the next evaluated operand. -/
theorem enterValues {src pc op imm port d s env ks vs body}
    (r : Ready src s) (sc : Scope src port d) (site : Valid src pc op imm)
    (cap : vs.length+op.pushArity ≤ 1024+op.popArity)
    (quiet : ∀ x y, operationEvents op x y = [])
    (next : UInt256) (ws : List UInt256)
    (execute : ∀ (t : State) (h : Gas.baseCost .Osaka op ≤ t.gasAvailable),
      callOperation op (raw t pc vs) ((raw t pc vs).consumeGas _ h) imm =
        .ok (raw (deduct t (Gas.baseCost .Osaka op)) next ws))
    (tail : let t := deduct s (Gas.baseCost .Osaka op)
      Open d sc.cut (raw t next ws) (machine t env ks (.eval body))) :
    Open d sc.cut (raw s pc vs)
      (machine s env ks (.eval (meterFirst (.fixed (Gas.baseCost .Osaka op)) body))) := by
  refine enterWiring (after := ws.map Arg.literal) (next := next) site
    (by simpa using cap) quiet ?_ s.memory r (literalWords env vs) sc body ?_
  · intro t locals input _ vals paid
    rw [literalWords] at vals
    cases vals
    exact ⟨ws,literalWords locals ws,execute t paid⟩
  · intro out same
    rw [literalWords] at same
    cases same
    exact tail

def Fresh (n : Nat) (xs : List Arg) : Prop := some n ∉ xs.map Arg.binding

@[inline] private def avoids (n : Nat) : Arg → Bool
  | .literal _ => true
  | .local id | .signed id _ | .bounded id .. | .fragment id .. | .choices id _ => id != n

private def independent (n : Nat) : List Arg → Bool
  | [] => true
  | a::xs => avoids n a && independent n xs

private theorem independent_eq (n : Nat) (xs : List Arg) :
    independent n xs = xs.all (avoids n) := by
  induction xs <;> simp_all [independent]

/-- Avoid mapping the captured suffix or calling a boxed predicate
    for every slot of every candidate binding. -/
instance (n xs) : Decidable (Fresh n xs) :=
  decidable_of_iff (independent n xs = true) (by
    rw [independent_eq]
    have eq (a : Arg) : avoids n a = true ↔ a.binding ≠ some n := by
      cases a <;> simp [avoids,Arg.binding]
    simp [Fresh, List.mem_map,List.all_eq_true,eq])

theorem arguments_extend {env n value xs} (fresh : Fresh n xs) :
    arguments ((n,value)::env) xs = arguments env xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have free : Fresh n rest := fun h => fresh (List.mem_cons_of_mem _ h)
    have distinct : a.binding ≠ some n := fun eq => fresh (List.mem_map.mpr ⟨a,List.mem_cons_self ..,eq⟩)
    have av : a.word ((n,value)::env) = a.word env := by
      cases a with
      | literal => rfl
      | «local» k | signed k _ | bounded k _ _ | fragment k _ _ | choices k _ =>
        have ne : k ≠ n := by rintro rfl; exact distinct rfl
        simp [Arg.word,List.lookup,show (k == n) = false from beq_eq_false_iff_ne.mpr ne]
    rw [arguments_cons,arguments_cons,av,ih free]

theorem pushLocal {env n v xs ws} (fresh : Fresh n xs) (h : arguments env xs = some ws) :
    arguments ((n,.uint v)::env) (.local n::xs) = some (v::ws) := by
  rw [arguments_cons,arguments_extend fresh,h]
  simp [Arg.word,List.lookup]

/-- The language selects a named primitive and evaluates the explicit operands.
    Its result is related to the source handler, including all observed events. -/
def EntersPrimitive (name : String) : Prop :=
  ∀ d s env ks rev, transition d (machine s env ks (.args (.prim name []) rev [])) =
    afterNative (machine s env ks (.args (.prim name []) rev [])) name (native name rev.reverse s)

inductive Result where | word | unit

def Result.Value : Result → Type | .word => UInt256 | .unit => Unit

def Result.values : (r : Result) → r.Value → List Scalar
  | .word,v => [.uint v] | .unit,_ => [.unit]

def Result.stack : (r : Result) → r.Value → List UInt256 → List UInt256
  | .word,v,rest => v::rest | .unit,_,rest => rest

def Result.slots (r : Result) (id : Nat) (rest : List Arg) :=
  match r with | .word => Arg.local id::rest | .unit => rest

def Result.bind (r : Result) (id : Nat) (e body : Expr) :=
  match r with | .word => Expr.bind false [some id] e body | .unit => Expr.seq e body

def Result.kont (r : Result) (id : Nat) (body : Expr) :=
  match r with | .word => Kont.bind [some id] body | .unit => Kont.next body

def Result.saved (r : Result) (ks : List Kont) :=
  match r with | .word => Kont.pop 1::ks | .unit => ks

def Result.locals : (r : Result) → Nat → r.Value → Locals → Locals
  | .word,id,v,env => (id,.uint v)::env | .unit,_,_,env => env

structure Rule (shape : Result) where
  op : Operation
  name : String
  enters : EntersPrimitive name
  mirror : ∀ {src} (s : State) (pc : UInt256) (inputs rest : List UInt256),
    Ready src s → inputs.length = op.popArity →
    let lo := raw s pc (inputs++rest)
    let result := runOp op lo none
    ∃ hi values es, native name ((inputShape op).values inputs) s = some (hi,values,es) ∧ hi.callStack = [] ∧
      operationEvents op lo result ++ observeExit result = es ∧
      ((result.isDone = true ∧ hi.isDone = true) ∨ ∃ v, values = shape.values v ∧
        result = raw hi (pc+1) (shape.stack v rest) ∧ Ready src hi)

abbrev WordRule := Rule .word

theorem nativeStep {d : Document} {src s env ks name args hi vals es} (ready : Ready src s)
    (enters : EntersPrimitive name) (evaluation : native name args s = some (hi,vals,es))
    (top : hi.callStack = []) :
    d.step (machine s env ks (.args (.prim name []) args.reverse [])) =
      some (machine hi env ks (.values vals),es) := by
  apply liveStep ready
  rw [enters,List.reverse_reverse,evaluation]
  simp [afterNative,top,machine]

/-- A live word fact can cross a native action only when the effect of
    that exact action on the buffer has also been checked. -/
def applyFramed {src pc shape port cells} (op : Rule shape) (site : Valid src pc op.op none) (args rest : List Arg)
    (arity : args.length = op.op.popArity)
    (cap : (args++rest).length+op.op.pushArity ≤ 1024+op.op.popArity)
    (n : Nat) (free : Fresh n rest) (safe : floor port ≤ n)
    (preserved : ∀ (s : State) (vs : List UInt256), HoldsCells cells s.memory →
      HoldsCells cells (runOp op.op (raw s pc vs) none).memory)
    (tail : Framed src (pc+1) (shape.slots n rest) port cells) :
    Framed src pc (args++rest) port cells where
  body := shape.bind n (.apply op.name [] ((inputShape op.op).exprs args)) tail.body
  closes := by
    intro d s env ks vs r vals cellsOK sc inside
    have original := vals
    rw [arguments_append] at vals
    cases av : arguments env args with
    | none => simp [av] at vals
    | some inputs =>
      cases rv : arguments env rest with
      | none => simp [av,rv] at vals
      | some remainder =>
        have eq : inputs++remainder = vs := by simpa [av,rv] using vals
        subst vs
        obtain ⟨hi,values,es,call,top,events,endState⟩ := op.mirror s pc inputs remainder r ((argLength av).trans arity)
        let cut := shape.kont n tail.body
        have enter : d.step (machine s env ks (.eval (shape.bind n (.apply op.name [] ((inputShape op.op).exprs args)) tail.body))) =
            some (machine s env (cut::ks) (.eval (.apply op.name [] ((inputShape op.op).exprs args))),[]) := by
          apply liveStep r; cases shape <;> rfl
        have invoke := nativeStep (d := d) (env := env) (ks := cut::ks) r op.enters call top
        have start := ((inputShape op.op).prepare (d := d) (ks := cut::ks) r op.name av).finish
          (show Segment (language d) _ es _ from ⟨0,Steps.one invoke⟩)
        have low := lowStep r (instruction r site (argLength original ▸ cap))
        rw [instructionEvents r site,events] at low
        rcases endState with done | ⟨v,rfl,arrived,r'⟩
        · exact Open.join ⟨0,Steps.one low⟩ (scopes enter start) (Open.done done.1 done.2)
        · have bind : d.step (machine hi env (cut::ks) (.values (shape.values v))) =
              some (machine hi (shape.locals n v env) (shape.saved ks) (.eval tail.body),[]) := by
            apply liveStep r'; cases shape <;> rfl
          have keep : arguments (shape.locals n v env) (shape.slots n rest) = some (shape.stack v remainder) := by
            cases shape with
            | word => exact pushLocal free rv
            | unit => exact rv
          have extended : sc.valid (shape.locals n v env) (shape.saved ks) := by
            cases shape with
            | word => exact sc.push (.uint v) inside safe
            | unit => exact inside
          have retained := preserved s (inputs++remainder) cellsOK
          rw [arrived] at low retained
          exact Open.join ⟨0,Steps.one low⟩ (scopes enter start)
            (Open.before (r'.raw (pc+1) _).live bind (tail.closes d hi _ (shape.saved ks) _ r' keep retained sc extended))

def applyRule {src pc shape port} (op : Rule shape) (site : Valid src pc op.op none) (args rest : List Arg)
    (arity : args.length = op.op.popArity)
    (cap : (args++rest).length+op.op.pushArity ≤ 1024+op.op.popArity)
    (n : Nat) (free : Fresh n rest) (safe : floor port ≤ n) (tail : Region src (pc+1) (shape.slots n rest) port) :
    Region src pc (args++rest) port :=
  (applyFramed op site args rest arity cap n free safe (fun _ _ _ => emptyCells _) (tail.frame [])).region

end Decompiler.High.Flow
