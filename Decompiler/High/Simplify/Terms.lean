import Decompiler.High.Simplify.Simulation
import Decompiler.High.Flow.Steps

/-!
A pure expression may still be partial. The small-step characterization
below covers both a returned value and a stuck primitive, without a
totality assumption on `pureValues`. Only local reads, literals and
single-result *language* primitives can move. A buffer snapshot or an
environmental sample is never a replayable expression.
-/
namespace Decompiler.High.Simplify
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow

/-- Only the signature of the fixed language decides purity and arity. -/
def unaryOutput (op : String) (fs : List Field) : Bool :=
  ((pureTypes op fs).map (fun t => t.2.length)) == some 1

private theorem single_value {op fs vs result} (kind : unaryOutput op fs = true)
    (ok : pureValues op fs vs = some result) : ∃ v, result = [v] := by
  unfold unaryOutput pureTypes valueSignature at kind
  unfold pureValues valueEval at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨item,same,_,_,vals,_,_,out,final⟩ := ok
  rw [same] at kind
  simp [guard] at out
  cases final
  simp [out] at kind
  exact List.length_eq_one_iff.mp kind

mutual
/-- `limit` excludes any local which the continuation could shadow. -/
def simple (limit : Nat) : Expr → Bool
  | .literal _ => true
  | .var n => n < limit
  | .apply op fs es => unaryOutput op fs && simpleList limit es
  | _ => false
termination_by structural e => e

def simpleList (limit : Nat) : List Expr → Bool
  | [] => true
  | a::as => simple limit a && simpleList limit as
termination_by structural es => es
end

def oneValue (op : String) (fs : List Field) (vs : List Scalar) : Option Scalar := do
  let [v] ← pureValues op fs vs | none
  return v

mutual
def compute (env : Locals) : Expr → Option Scalar
  | .literal v => some v
  | .var n => env.lookup n
  | .apply op fs es => (computeList env es).bind (oneValue op fs)
  | _ => none
termination_by structural e => e

def computeList (env : Locals) : List Expr → Option (List Scalar)
  | [] => some []
  | a::as => do return (← compute env a)::(← computeList env as)
termination_by structural es => es
end


theorem step_live {d : Document} {s : State} {env ks c}
    (live : s.isDone = false) :
    d.step (machine s env ks c) = transition d (machine s env ks c) :=
  if_neg (Bool.eq_false_iff.mp live)

def Arrives (d : Document) (x : Machine) (outcome : Option Machine) : Prop :=
  match outcome with
  | none => ∃ y, Silent d x y ∧ y.done = false ∧ d.step y = none
  | some y => Silent d x y

private theorem Arrives.before {d : Document} {x y z} (one : d.step x = some (y,[]))
    (rest : Arrives d y z) : Arrives d x z := by
  cases z with
  | some => exact (Silent.one one).then rest
  | none =>
    obtain ⟨t,steps,live,stuck⟩ := rest
    exact ⟨t,(Silent.one one).then steps,live,stuck⟩

private theorem Arrives.chain {α : Type} {d : Document} {x z} {f : α → Machine} {value : Option α}
    (first : Arrives d x (value.map f))
    (second : ∀ v, value = some v → Arrives d (f v) z)
    (failed : value = none → z = none) : Arrives d x z := by
  cases value with
  | none => exact (failed rfl).symm ▸ first
  | some a =>
    have reached : Silent d x (f a) := first
    have next := second a rfl
    cases z with
    | some => exact reached.then next
    | none =>
      obtain ⟨t,steps,live,stuck⟩ := next
      exact ⟨t,reached.then steps,live,stuck⟩

private theorem calculate {op fs} {d : Document} {s env ks} (live : State.isDone s = false)
    (unary : unaryOutput op fs = true) (args : List Scalar) :
    Arrives d (machine s env ks (.args (.prim op fs) args.reverse []))
      ((oneValue op fs args).map fun v => machine s env ks (.values [v])) := by
  cases typed : pureTypes op fs with
  | none => simp [unaryOutput,typed] at unary
  | some shape =>
    have step : d.step (machine s env ks (.args (.prim op fs) args.reverse [])) = (do
        let vs ← pureValues op fs args
        some (machine s env ks (.values vs),[])) := by
      rw [step_live live]
      simp only [transition]
      rw [List.reverse_reverse]
      change (match pureTypes op fs with
        | some _ => _
        | none => _) = _
      rw [typed]; rfl
    cases value : pureValues op fs args with
    | none =>
      rw [value] at step
      rw [oneValue,value]
      exact ⟨_,⟨0,.nil _⟩,live,step⟩
    | some vs =>
      obtain ⟨v,rfl⟩ := single_value unary value
      rw [value] at step
      rw [oneValue,value]
      exact Silent.one step

mutual
theorem evaluate {limit : Nat} {d : Document} {s : State} (env : Locals) (ks : List Kont)
    (live : s.isDone = false) (e : Expr) (ok : simple limit e = true) :
    Arrives d (machine s env ks (.eval e)) ((compute env e).map fun v => machine s env ks (.values [v])) := by
  cases e <;> try contradiction
  case literal =>
    rw [compute]
    apply Silent.one; rw [step_live live]; rfl
  case var n =>
    rw [compute]
    have step : d.step (machine s env ks (.eval (.var n))) = (do
        let v ← env.lookup n
        some (machine s env ks (.values [v]),[])) := by rw [step_live live]; rfl
    cases found : env.lookup n with
    | none =>
      rw [found] at step
      exact ⟨_,⟨0,.nil _⟩,live,step⟩
    | some v =>
      rw [found] at step
      exact Silent.one step
  case apply op fs es =>
    obtain ⟨kind,args⟩ := Bool.and_eq_true _ _ |>.mp ok
    rw [compute]
    have init : d.step (machine s env ks (.eval (.apply op fs es))) =
        some (machine s env ks (.args (.prim op fs) [] es),[]) := by rw [step_live live]; rfl
    apply Arrives.before init
    apply Arrives.chain (evaluateList env ks live (.prim op fs) [] es args)
    · intro vs result
      rw [result,List.append_nil]
      exact calculate live kind vs
    · intro bad
      rw [bad]; rfl
termination_by structural e

theorem evaluateList {limit : Nat} {d : Document} {s : State} (env : Locals) (ks : List Kont)
    (live : s.isDone = false) (t : Target) (rev : List Scalar) (es : List Expr) (ok : simpleList limit es = true) :
    Arrives d (machine s env ks (.args t rev es))
      ((computeList env es).map fun vs => machine s env ks (.args t (vs.reverse ++ rev) [])) := by
  cases es with
  | nil => exact ⟨0,.nil _⟩
  | cons e es =>
    obtain ⟨x,xs⟩ := Bool.and_eq_true _ _ |>.mp ok
    let k := Kont.collect t rev es
    have begin : d.step (machine s env ks (.args t rev (e::es))) =
        some (machine s env (k::ks) (.eval e),[]) := by rw [step_live live]; rfl
    rw [computeList]
    apply Arrives.before begin
    apply Arrives.chain (evaluate env (k::ks) live e x)
    · intro v read
      have collect : d.step (machine s env (k::ks) (.values [v])) =
          some (machine s env ks (.args t (v::rev) es),[]) := by rw [step_live live]; rfl
      apply Arrives.before collect
      have tail := evaluateList (d := d) env ks live t (v::rev) es xs
      rw [read]
      cases gets : computeList env es <;> simpa [gets] using tail
    · intro bad; rw [bad]; rfl
termination_by structural es
end

theorem replay {limit : Nat} {d : Document} {s : State} {env e v}
    (live : s.isDone = false) (ok : simple limit e = true) (read : compute env e = some v)
    (ks : List Kont) : Segment (language d) (machine s env ks (.eval e)) []
      (machine s env ks (.values [v])) := by
  have path := evaluate (d := d) env ks live e ok
  rw [read] at path
  obtain ⟨n,steps⟩ := path
  cases n with
  | zero => cases steps
  | succ m => exact ⟨m,steps⟩

end Decompiler.High.Simplify
