import Decompiler.High.Flow.Frame

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

abbrev machine (s : State) (env : Locals) (ks : List Kont) (c : Control) : Machine :=
  ⟨s,c,env,ks⟩

theorem liveStep {d src s e ks c r} (h : Ready src s)
    (next : transition d (machine s e ks c) = r) : d.step (machine s e ks c) = r := by
  unfold Document.step
  rw [ite_eq_right (Bool.eq_false_iff.mp (show (machine s e ks c).done = false from h.live))]
  exact next

abbrev Silent (d : Document) (a b : Machine) := ∃ n, Steps (language d) n a [] b

theorem Silent.one {d a b} (step : d.step a = some (b,[])) : Silent d a b := ⟨1,Steps.one step⟩

theorem Silent.then {d a b c} (left : Silent d a b) (right : Silent d b c) : Silent d a c := by
  obtain ⟨n,l⟩ := left; obtain ⟨m,r⟩ := right
  exact ⟨m+n,l.append r⟩

theorem Silent.finish {d a b c es} (left : Silent d a b) (right : Segment (language d) b es c) :
    Segment (language d) a es c := by
  obtain ⟨n,l⟩ := left; obtain ⟨m,r⟩ := right
  exact ⟨m+n,by simpa only [Nat.succ_add,List.nil_append] using l.append r⟩

theorem arg_eval {d : Document} {src s env arg w ks} (r : Ready src s) (word : Arg.word env arg = some w) :
    d.step (machine s env ks (.eval arg.expr)) = some (machine s env ks (.values [.uint w]),[]) := by
  apply liveStep r
  cases arg with
  | literal v =>
    have eq : v = w := Option.some.inj word
    subst w; rfl
  | signed id neg =>
    have found := (Arg.signed_word.mp word).1
    change (do let v ← env.lookup id; some (machine s env ks (.values [v]),[])) = _
    rw [found]; rfl
  | bounded id lo hi =>
    have found := (Arg.bounded_word.mp word).1
    change (do let v ← env.lookup id; some (machine s env ks (.values [v]),[])) = _
    rw [found]; rfl
  | choices id labels =>
    have found := (Arg.choices_word.mp word).1
    change (do let v ← env.lookup id; some (machine s env ks (.values [v]),[])) = _
    rw [found]; rfl
  | fragment id bits low =>
    have found := (Arg.fragment_word.mp word).1
    change (do let v ← env.lookup id; some (machine s env ks (.values [v]),[])) = _
    rw [found]; rfl
  | «local» id =>
    cases found : env.lookup id with
    | none => simp [Arg.word,found] at word
    | some value =>
      cases value <;> simp [Arg.word,found] at word
      subst w
      change (do let v ← env.lookup id; some (machine s env ks (.values [v]),[])) = _
      rw [found]; rfl

theorem args_eval {d src s env ks} (r : Ready src s) (t : Target) :
    ∀ (args : List Arg) (words : List UInt256) (rev : List Scalar), arguments env args = some words →
    Silent d (machine s env ks (.args t rev (args.map Arg.expr)))
      (machine s env ks (.args t ((words.map Scalar.uint).reverse ++ rev) [])) := by
  intro args
  induction args with
  | nil =>
    intro words rev check
    have eq : [] = words := Option.some.inj check
    subst words; exact ⟨0,.nil _⟩
  | cons a rest ih =>
    intro words rev check
    cases av : a.word env with
    | none => simp [arguments,List.mapM_cons,av] at check
    | some v =>
      cases xs : arguments env rest with
      | none => simp [arguments,List.mapM_cons,av,show rest.mapM (Arg.word env) = none from xs] at check
      | some tail =>
        have eq : v::tail = words := by
          simpa [arguments,List.mapM_cons,av,show rest.mapM (Arg.word env) = some tail from xs] using check
        subst words
        let k := Kont.collect t rev (rest.map Arg.expr)
        have push : d.step (machine s env ks (.args t rev ((a::rest).map Arg.expr))) =
            some (machine s env (k::ks) (.eval a.expr),[]) := liveStep r rfl
        have pop : d.step (machine s env (k::ks) (.values [.uint v])) =
            some (machine s env ks (.args t (.uint v::rev) (rest.map Arg.expr)),[]) := liveStep r rfl
        have after := ih tail (.uint v::rev) xs
        exact (Silent.one push).then ((Silent.one (arg_eval r av)).then ((Silent.one pop).then
          (by simpa [List.reverse_cons,List.append_assoc] using after)))

/-- Reach the single primitive invocation only after evaluating the explicit
    operands in order. A duplicated stack alias does not repeat a world read. -/
theorem primArgs {d src s env ks args vs} (r : Ready src s) (name : String)
    (valid : arguments env args = some vs) :
    Silent d (machine s env ks (.eval (.apply name [] (args.map Arg.expr))))
      (machine s env ks (.args (.prim name []) (List.reverse (vs.map Scalar.uint)) [])) := by
  have begin : d.step (machine s env ks (.eval (.apply name [] (args.map Arg.expr)))) =
      some (machine s env ks (.args (.prim name []) [] (args.map Arg.expr)),[]) := liveStep r rfl
  exact (Silent.one begin).then (by simpa using args_eval r (.prim name []) args vs [] valid)

def deduct (s : State) (cost : Nat) : State := {s with gasAvailable := s.gasAvailable-cost}
def fault (s : State) : State := {s with halt := .Exception .OutOfGas}

theorem Ready.deduct {src s} (r : Ready src s) (cost : Nat) : Ready src (deduct s cost) :=
  ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

theorem feeStep {d : Document} {src s env ks} (r : Ready src s) (cost : Nat) (body : Expr) :
    let t := if cost ≤ s.gasAvailable then deduct s cost else fault s
    d.step (machine s env ks (.eval (.meter [.fixed cost] body))) =
      some (machine t env ks (.eval (.meter [] body)),observeExit t) := by
  apply liveStep r
  change (do let v ← charge env s (.fixed cost)
             some (machine v env ks (.eval (.meter [] body)),observeExit v)) = _
  have words : UInt256.ofNat s.activeWords.toNat = s.activeWords := by
    unfold UInt256.ofNat UInt256.toNat; simp
  by_cases pays : cost ≤ s.gasAvailable <;> simp [charge,Fee.quote,pay,words,pays,deduct,fault]

theorem resolvedFee {d : Document} {src s env ks} (r : Ready src s) (f : Fee) (cost : Nat) (body : Expr)
    (valid : f.quote env s.activeWords.toNat = some (cost,s.activeWords.toNat)) :
    let t := if cost ≤ s.gasAvailable then deduct s cost else fault s
    d.step (machine s env ks (.eval (.meter [f] body))) =
      some (machine t env ks (.eval (.meter [] body)),observeExit t) := by
  apply liveStep r
  change (do let v ← charge env s f; some (machine v env ks (.eval (.meter [] body)),observeExit v)) = _
  have words : UInt256.ofNat s.activeWords.toNat = s.activeWords := by unfold UInt256.ofNat UInt256.toNat; simp
  by_cases paid : cost ≤ s.gasAvailable <;> simp [charge,valid,pay,words,paid,deduct,fault]

theorem afterFee {d : Document} {src s e ks body} (r : Ready src s) :
    d.step (machine s e ks (.eval (.meter [] body))) = some (machine s e ks (.eval body),[]) :=
  liveStep r rfl

end Decompiler.High.Flow
