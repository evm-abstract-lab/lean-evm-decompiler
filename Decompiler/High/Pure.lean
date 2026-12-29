import DecompilerBase.Formal.Witness

/-!
A closed expression is a candidate for presenting a proven terminal value.
This module checks it using the language's own pure primitives, and proves
that the actual continuation machine computes the value without any events
or changes to the world. No native opcode, gas checkpoint, implicit input
or user-defined function is trusted as a pure computation.
-/
namespace Decompiler.High

open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured

/-- Limit the allocations requested by a single recovered operation. This
    budget is only a refusal criterion for the checker, never EVM gas. -/
private def pureOp (name : String) (fs : List Field) (vs : List Scalar) : Option Scalar := do
  if byteDemand (expandName name) fs vs ≤ 4194304 then
    let [v] ← pureValues name fs vs | none
    return v
  else none

private theorem pureOp_ok {name fs vs v} (h : pureOp name fs vs = some v) :
    pureValues name fs vs = some [v] := by
  unfold pureOp at h
  by_cases size : byteDemand (expandName name) fs vs ≤ 4194304
  · rw [ite_eq_left size] at h
    cases op : pureValues name fs vs with
    | none => simp [op] at h
    | some xs =>
      cases xs with
      | nil => simp [op] at h
      | cons a as =>
        cases as <;> simp [op] at h
        subst a; rfl
  · simp [size] at h

/-- Match the language's left-to-right argument evaluation. A branch only
    evaluates its selected arm. Unsupported or partial terms fail closed. -/
private def evalAt : Nat → Expr → Option Scalar
  | 0, _ => none
  | _ + 1, .literal v => some v
  | n + 1, .apply name fs args => do
    let vs ← args.mapM (evalAt n)
    pureOp name fs vs
  | n + 1, .branch cond yes no => do
    let .boolean b ← evalAt n cond | none
    evalAt n (if b then yes else no)
  | _ + 1, _ => none

def evalPure (e : Expr) : Option Scalar := evalAt 512 e

private def Silent (d : Document) (x y : Machine) : Prop :=
  ∃ n, Steps (language d) n x [] y

private theorem join {d x y z} (left : Silent d x y) (right : Silent d y z) :
    Silent d x z := by
  obtain ⟨_,p⟩ := left
  obtain ⟨_,q⟩ := right
  exact ⟨_,p.append q⟩

private theorem running (d : Document) {s : State} (h : s.halt = .Running)
    (c : Control) (env : Locals) (ks : List Kont) :
    d.step ⟨s,c,env,ks⟩ = transition d ⟨s,c,env,ks⟩ := by
  simp [Document.step,Machine.done,State.isDone,State.isHalted,State.isRunning,h]

private theorem advance {d : Document} {s : State} (live : s.halt = .Running)
    {c env ks y} (step : transition d ⟨s,c,env,ks⟩ = some (y,[])) :
    Silent d ⟨s,c,env,ks⟩ y :=
  ⟨_, Steps.one ((running d live c env ks).trans step)⟩

private def Evaluates (f : Expr → Option Scalar) : Prop :=
  ∀ {e v}, f e = some v → ∀ (d : Document) (s : State), s.halt = .Running →
    ∀ env ks, Silent d ⟨s,.eval e,env,ks⟩ ⟨s,.values [v],env,ks⟩

/-- Keep the partially evaluated arguments in the same reversed order as
    the continuation machine. The final primitive sees them in source order. -/
private theorem args_ok {f} (ih : Evaluates f) {args : List Expr} {vs : List Scalar}
    (h : args.mapM f = some vs) (d : Document) (s : State) (live : s.halt = .Running)
    (env : Locals) (ks : List Kont) (t : Target) (rev : List Scalar) :
    Silent d ⟨s,.args t rev args,env,ks⟩ ⟨s,.args t (vs.reverse ++ rev) [],env,ks⟩ := by
  induction args generalizing vs rev with
  | nil =>
    simp at h
    subst vs
    exact ⟨0, .nil _⟩
  | cons a rest ind =>
    cases val : f a with
    | none => simp [List.mapM_cons,val] at h
    | some v =>
      cases tail : rest.mapM f with
      | none => simp [List.mapM_cons,val,tail] at h
      | some ws =>
        simp [List.mapM_cons,val,tail] at h
        subst vs
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
        refine join (y := ⟨s,.eval a,env,.collect t rev rest :: ks⟩) (advance live rfl) ?_
        refine join (ih val d s live env _) ?_
        exact join (advance live rfl) (ind tail (v::rev))

private theorem apply_ok {d : Document} {s : State} (live : s.halt = .Running)
    {name : String} {fs : List Field} {rev : List Scalar} {v : Scalar}
    {env : Locals} {ks : List Kont} (h : pureValues name fs rev.reverse = some [v]) :
    Silent d ⟨s,.args (.prim name fs) rev [],env,ks⟩ ⟨s,.values [v],env,ks⟩ := by
  apply advance live
  let m : Machine := ⟨s,.args (.prim name fs) rev [],env,ks⟩
  change (match pureTypes name fs with
    | some _ => do
      let out ← pureValues name fs rev.reverse
      some ((⟨s,.values out,env,ks⟩ : Machine), [])
    | none => do
      guard fs.isEmpty
      afterNative m name (native name rev.reverse s)) = _
  rw [pureValues_typed h]
  simp [h]

private theorem at_ok (n : Nat) : Evaluates (evalAt n) := by
  induction n with
  | zero => intro e v h; simp [evalAt] at h
  | succ n ih =>
    intro e v h d s live env ks
    cases e <;> simp only [evalAt] at h <;> try contradiction
    case literal a =>
      cases h
      exact advance live rfl
    case apply name fs args =>
      cases vals : args.mapM (evalAt n) with
      | none => simp [vals] at h
      | some vs =>
        simp [vals] at h
        let t := Target.prim name fs
        refine join (y := ⟨s,.args t [] args,env,ks⟩) (advance live rfl) ?_
        refine join (args_ok ih vals d s live env ks t []) ?_
        apply apply_ok live
        simpa using pureOp_ok h
    case branch cond yes no =>
      cases val : evalAt n cond with
      | none => simp [val] at h
      | some test =>
        cases test <;> simp [val] at h
        case boolean b =>
          refine join (y := ⟨s,.eval cond,env,.choose yes no :: ks⟩) (advance live rfl) ?_
          refine join (ih val d s live env _) ?_
          exact join (advance live rfl) (ih h d s live env ks)

/-- In any running machine, the checked term yields its singleton value
    silently, preserving the EVM state, local bindings and continuation. -/
theorem evalPure_steps {e v} (ok : evalPure e = some v) (d : Document) (s : State)
    (live : s.halt = .Running) (env : Locals) (ks : List Kont) :
    ∃ n, Steps (language d) n ⟨s,.eval e,env,ks⟩ [] ⟨s,.values [v],env,ks⟩ :=
  at_ok 512 ok d s live env ks

/-- The expression itself does not carry fees. Its measured source costs
    remain on the enclosing node, including a possibly failing exit fee. -/
private theorem exitArg {e v} (ok : evalPure e = some v) (d : Document) (s : State)
    (live : s.halt = .Running) (name : String) :
    Silent d (Witness.atExpr s (.apply name [] [e]))
      ⟨s,.args (.prim name []) [v] [],[],[]⟩ := by
  let target := Target.prim name []
  unfold Witness.atExpr
  refine join (y := ⟨s,.args target [] [e],[],[]⟩) (advance live rfl) ?_
  refine join (y := ⟨s,.eval e,[],[.collect target [] []]⟩) (advance live rfl) ?_
  refine join (evalPure_steps ok d s live [] _) ?_
  exact advance live rfl

private theorem appendExit {d : Document} {x y z : Machine} {es : List Event}
    (path : Silent d x y) (step : d.step y = some (z,es)) :
    Segment (language d) x es z := by
  obtain ⟨n,p⟩ := path
  refine ⟨n,?_⟩
  have q : Steps (language d) 1 y es z := Steps.one step
  simpa only [List.nil_append,Nat.add_comm 1] using p.append q

theorem computesPure {e : Expr} {b : List UInt8} (ok : evalPure e = some (.bytes b)) :
    Witness.Computes (.apply "return" [] [e]) (.returned b) := by
  intro d s live top
  let t := {s with halt := HaltKind.Returned, hReturn := ByteArray.mk b.toArray}
  refine ⟨⟨t,.values [],[],[]⟩,?_,?_⟩
  · apply appendExit (exitArg ok d s live "return")
    rw [running d live]
    change some ((⟨t,if t.callStack.isEmpty then .values [] else .child "return",[],[]⟩ : Machine),
      observeExit t) = _
    simp [observeExit,t,State.isDone,State.isHalted,State.isRunning,top]
    rfl
  · simp [Machine.done,t,State.isDone,State.isHalted,State.isRunning,top]

theorem computesPureRevert {e : Expr} {b : List UInt8}
    (ok : evalPure e = some (.bytes b)) :
    Witness.Computes (.apply "revert" [] [e]) (.reverted b) := by
  intro d s live top
  let t := {s with halt := HaltKind.Reverted, hReturn := ByteArray.mk b.toArray}
  refine ⟨⟨t,.values [],[],[]⟩,?_,?_⟩
  · apply appendExit (exitArg ok d s live "revert")
    rw [running d live]
    change some ((⟨t,if t.callStack.isEmpty then .values [] else .child "revert",[],[]⟩ : Machine),
      observeExit t) = _
    simp [observeExit,t,State.isDone,State.isHalted,State.isRunning,top]
    rfl
  · simp [Machine.done,t,State.isDone,State.isHalted,State.isRunning,top]

end Decompiler.High
