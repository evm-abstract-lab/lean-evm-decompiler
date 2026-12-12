import Decompiler.High.Flow.Primitive

namespace Decompiler.High.Flow

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

/-- A scalar reads only named words and pays the original instruction fee.
    In particular, duplicating a stack alias does not duplicate its producer. -/
structure Operator where
  op : Operation
  expr : List Arg → Expr
  value : List UInt256 → UInt256
  quiet : ∀ s t, operationEvents op s t = []
  source : ∀ s pc xs rest, xs.length = op.popArity → ∀ fee (p : fee ≤ s.gasAvailable),
    let lo := raw s pc (xs++rest)
    callOperation op lo (lo.consumeGas _ p) none =
      .ok (raw (deduct s fee) (pc+1) (value xs :: rest))
  high : ∀ {src} d s env ks args xs, Ready src s → arguments env args = some xs →
    xs.length = op.popArity → Silent d (machine s env ks (.eval (expr args))) (machine s env ks (.values [.uint (value xs)]))

/-- Resource and expression laws for one source scalar. The primitive may
    quote a different fee for each invocation. -/
structure Metered where
  op : Operation
  expr : List Arg → Expr
  value : List UInt256 → UInt256
  fee : List Arg → Fee
  cost : List UInt256 → Nat
  quiet : ∀ s t, operationEvents op s t = []
  quote : ∀ env args xs words, arguments env args = some xs → xs.length = op.popArity →
    (fee args).quote env words = some (cost xs,words)
  source : ∀ {src} s pc xs rest, Ready src s → xs.length = op.popArity →
    let lo := raw s pc (xs++rest); runOp op lo none =
      if cost xs ≤ s.gasAvailable then raw (deduct s (cost xs)) (pc+1) (value xs::rest) else fault lo
  high : ∀ {src} d s env ks args xs, Ready src s → arguments env args = some xs →
    xs.length = op.popArity → Silent d (machine s env ks (.eval (expr args))) (machine s env ks (.values [.uint (value xs)]))

def Operator.metered (o : Operator) : Metered where
  op := o.op
  expr := o.expr
  value := o.value
  fee := fun _ => .fixed (Gas.baseCost .Osaka o.op)
  cost := fun _ => Gas.baseCost .Osaka o.op
  quiet := o.quiet
  quote := fun _ _ _ _ _ _ => rfl
  high := o.high
  source := by
    intro src s pc xs rest _ arity
    let lo := raw s pc (xs++rest)
    let fee := Gas.baseCost .Osaka o.op
    dsimp only
    by_cases paid : fee ≤ s.gasAvailable
    · simp only [runOp,dif_pos (show Gas.baseCost .Osaka o.op ≤ (raw s pc (xs++rest)).gasAvailable from paid),if_pos (show Gas.baseCost .Osaka o.op ≤ s.gasAvailable from paid)]
      rw [o.source s pc xs rest arity fee paid]; rfl
    · simp only [runOp,dif_neg (show ¬ Gas.baseCost .Osaka o.op ≤ (raw s pc (xs++rest)).gasAvailable from paid),if_neg (show ¬ Gas.baseCost .Osaka o.op ≤ s.gasAvailable from paid)]
      rfl

def calculationAs {src pc port} (o : Metered) (site : Valid src pc o.op none) (args rest : List Arg)
    (arity : args.length = o.op.popArity)
    (cap : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity)
    (n : Nat) (fresh : Fresh n rest) (result : Arg)
    (assign : ∀ env xs, arguments env args = some xs →
      result.word ((n,.uint (o.value xs))::env) = some (o.value xs))
    (tail : Region src (pc+1) (result::rest) port) : Region src pc (args++rest) port where
  body := .bind false [some n] (.meter [o.fee args] (o.expr args)) tail.body
  closes := by
    intro d s env ks vs r vals sc inside
    have original := vals
    rw [arguments_append] at vals
    cases inh : arguments env args <;> simp [inh] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i input remaining
    subst vs
    let fee := o.cost input
    let lo := raw s pc (input++remaining)
    let k := Kont.bind [some n] tail.body
    let charged := Expr.meter [o.fee args] (o.expr args)
    have enter : d.step (machine s env ks (.eval (.bind false [some n] charged tail.body))) =
        some (machine s env (k::ks) (.eval charged),[]) := liveStep r rfl
    have len := (argLength inh).trans arity
    have srcStep := (instruction r site (argLength original ▸ cap)).trans (o.source s pc input remaining r len)
    change Osaka.next lo = (if fee ≤ s.gasAvailable then raw (deduct s fee) (pc+1) (o.value input::remaining) else fault lo) at srcStep
    have high := resolvedFee (d := d) (env := env) (ks := k::ks) r (o.fee args) fee (o.expr args) (o.quote env args input _ inh len)
    dsimp only at high
    by_cases enough : fee ≤ s.gasAvailable
    · let s' := deduct s fee
      let v := o.value input
      have live : Ready src s' := r.deduct fee
      have low : Osaka.next lo = raw s' (pc+1) (v::remaining) := by
        simpa only [if_pos enough] using srcStep
      have first := lowStep r low
      rw [instructionEvents r site,o.quiet,observeLive (live.raw (pc+1) (v::remaining))] at first
      rw [if_pos enough,observeLive (r.deduct fee)] at high
      have computed := o.high d s' env (k::ks) args input live inh ((argLength inh).trans arity)
      have bind : d.step (machine s' env (k::ks) (.values [.uint v])) =
          some (machine s' ((n,.uint v)::env) (.pop 1::ks) (.eval tail.body),[]) := liveStep live rfl
      have bound : arguments ((n,.uint v)::env) (result::rest) = some (v::remaining) := by
        rw [arguments_cons,arguments_extend fresh,kept,assign env input inh]
        rfl
      exact Open.join ⟨0,Steps.one first⟩
        (scopes enter (scopes high (scopes (afterFee live) (computed.finish ⟨0,Steps.one bind⟩))))
        (tail.closes d s' _ (.pop 1::ks) _ live bound sc (sc.extend [(n,.uint v)] env ks inside))
    · have low : Osaka.next lo = fault lo := by
        simpa only [if_neg enough] using srcStep
      have first := lowStep r low
      rw [instructionEvents r site,o.quiet] at first
      rw [if_neg enough] at high
      exact Open.join ⟨0,Steps.one first⟩ (scopes enter ⟨0,Steps.one high⟩) (Open.done (r.raw pc _).faultDone r.faultDone)

def calculation {src pc port} (o : Metered) (site : Valid src pc o.op none) (args rest : List Arg)
    (arity : args.length = o.op.popArity)
    (cap : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity)
    (n : Nat) (fresh : Fresh n rest) (tail : Region src (pc+1) (.local n::rest) port) : Region src pc (args++rest) port :=
  calculationAs o site args rest arity cap n fresh (.local n) (by
    intro env xs _
    simp [Arg.word,List.lookup]) tail

def conditionWord (test : Expr) : Expr := .branch test (.literal (.uint 1)) (.literal (.uint 0))

theorem condition_evaluates {src d s env ks e b} (r : Ready src s)
    (get : ∀ stack, Silent d (machine s env stack (.eval e)) (machine s env stack (.values [.boolean b]))) :
    Silent d (machine s env ks (.eval (conditionWord e))) (machine s env ks (.values [.uint (if b then 1 else 0)])) := by
  let yes := Expr.literal (.uint 1); let no := Expr.literal (.uint 0)
  let choose := Kont.choose yes no
  have first : d.step (machine s env ks (.eval (conditionWord e))) =
      some (machine s env (choose::ks) (.eval e),[]) := liveStep r rfl
  have use : d.step (machine s env (choose::ks) (.values [.boolean b])) =
      some (machine s env ks (.eval (if b then yes else no)),[]) := liveStep r rfl
  have lit : d.step (machine s env ks (.eval (if b then yes else no))) =
      some (machine s env ks (.values [.uint (if b then 1 else 0)]),[]) := by
    cases b <;> exact liveStep r rfl
  exact (Silent.one first).then ((get (choose::ks)).then ((Silent.one use).then (Silent.one lit)))

def constants : List Arg → Option (List UInt256)
  | [] => some []
  | .literal v::xs => (constants xs).map (v :: ·)
  | .local _::_ | .signed ..::_ => none

theorem constants_read {xs vs} (static : constants xs = some vs) (env : Locals) : arguments env xs = some vs := by
  induction xs generalizing vs with
  | nil => exact static
  | cons x xs ih =>
    cases x with
    | «local» | signed => contradiction
    | literal n =>
      cases tail : constants xs with
      | none => simp [constants,tail] at static
      | some rest =>
        have eq : n::rest = vs := by simpa [constants,tail] using static
        rw [arguments_cons,ih tail,← eq]; rfl

def constantCalculation {src pc static port} (o : Operator) (site : Valid src pc o.op none)
    (args rest : List Arg) (fixed : constants args = some static)
    (arity : args.length = o.op.popArity)
    (cap : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity)
    (tail : Region src (pc+1) (.literal (o.value static)::rest) port) : Region src pc (args++rest) port :=
  wiring site cap o.quiet (fun s env vs r vals p => by
    have inputs := constants_read fixed env
    rw [arguments_append,inputs] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    subst vs
    refine ⟨_,?_,o.source s pc static _ ((argLength inputs).trans arity) _ p⟩
    rw [arguments_cons,kept]; rfl) tail

end Decompiler.High.Flow
