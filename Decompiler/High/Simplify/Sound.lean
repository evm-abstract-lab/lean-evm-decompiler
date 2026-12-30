import Decompiler.High.Simplify.Deliver

namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured

variable {d d' : Document} {q : Scope} {s : State} {x y : Locals} {a b : List Kont}
  {u v : Expr} {k : Nat}

private theorem effect {c : Control} {name reply} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (invoked : ∀ doc env ks, transition doc (machine s env ks c) =
      afterNative (machine s env ks c) name reply) :
    Advances d d' k (machine s x a c) (machine s y b c) := by
  intro z es step
  rw [step_live live,invoked] at step
  rcases reply with _|⟨state,values,events⟩
  · contradiction
  · have run : d'.step (machine s y b c) =
        some (machine state y b (if state.callStack.isEmpty then .values values else .child name),events) := by
      rw [step_live live,invoked]; rfl
    cases step
    cases same : state.callStack.isEmpty with
    | true => rw [same] at run; exact .one run (by simp only [ite_true]; exact .values stack)
    | false => rw [same] at run; exact .one run (by simp only [Bool.false_eq_true,ite_false]; exact .child stack)

private theorem prim (name : String) (fs : List Field) (vs : List Scalar) (live : s.isDone = false)
    (stack : Stacks d'.functions q x y a b) :
    Advances d d' k (machine s x a (.args (.prim name fs) vs [])) (machine s y b (.args (.prim name fs) vs [])) := by
  let c := Control.args (.prim name fs) vs []
  have execute (doc env ks) : transition doc (machine s env ks c) =
      (match pureTypes name fs with
      | some _ => do
        let value ← pureValues name fs vs.reverse
        some (machine s env ks (.values value),[])
      | none => do
        guard fs.isEmpty
        afterNative (machine s env ks c) name (native name vs.reverse s)) := by
    rfl
  cases kind : pureTypes name fs with
  | none =>
    cases fields : fs.isEmpty with
    | false =>
      apply Advances.stuck
      rw [step_live live,execute,kind]
      simp [fields,guard]
    | true =>
      apply effect (c := c) (name := name) (reply := native name vs.reverse s) live stack
      intro doc env ks
      rw [execute,kind]
      simp [fields,guard,c]
  | some _ =>
    intro z es step
    rw [step_live live,execute,kind] at step
    cases result : pureValues name fs vs.reverse with
    | none => simp [result] at step
    | some vals =>
      rw [result] at step
      cases step
      have run : d'.step (machine s y b c) = some (machine s y b (.values vals),[]) := by
        rw [step_live live,execute,kind]
        simp [result]
      exact .one run (.values stack)

private theorem args {t vs es es'} (stack : Stacks d'.functions q x y a b)
    (target : Direct t) (terms : Codes q es es') :
    Advances d d' k (machine s x a (.args t vs es)) (machine s y b (.args t vs es')) := by
  by_cases live : s.isDone = false
  · cases terms with
    | nil =>
      cases target with
      | tuple => exact Advances.pair live rfl rfl (.values stack)
      | prim => exact prim _ _ _ live stack
    | cons first rest =>
      exact Advances.pair live rfl rfl (.eval (.push stack (.collect target rest)) first)
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

private theorem initial (stack : Stacks d'.functions q x y a b) (body : Code q u v) :
    Advances d d' k (machine s x a (.start u)) (machine s y b (.start v)) := by
  by_cases live : s.isDone = false
  · cases active : precompileActive s with
    | false =>
      have enter (doc env ks e) : transition doc (machine s env ks (.start e)) =
          some (machine s env ks (.eval e),[]) := by
        simp only [transition,active,Bool.false_eq_true,ite_false]; rfl
      exact Advances.pair live (enter ..) (enter ..) (.eval stack body)
    | true =>
      intro step
      rw [step_live live] at step
      simp only [transition,active,ite_true] at step
      rcases result : dispatchPrecompile s with _|⟨state,events⟩
      · simp [result] at step
      · rw [result] at step
        cases step
        have run : d'.step (machine s y b (.start v)) = some (machine state y b (.values []),events) := by
          rw [step_live live]
          simp only [transition,active,ite_true,result]; rfl
        exact .one run (.values stack)
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

/-- Matching the exact step count preserves the rank obligation for empty paths. -/
private theorem lockstep_steps {R : Machine → Machine → Prop} {n x y z es}
    (stable : Track.Run.Lockstep d R) (path : Steps (language d) n x es y) (current : R x z) :
    ∃ w, Steps (language d) n z es w ∧ R y w := by
  induction path generalizing z with
  | nil => exact ⟨_,.nil _,current⟩
  | cons first _ ih =>
    obtain ⟨_,step,next⟩ := (stable _ _ current).2 _ _ first
    obtain ⟨_,rest,last⟩ := ih next
    exact ⟨_,.cons step rest,last⟩

theorem advance {i x y} (rel : Related d d' i x y) : Advances d d' i x y := by
  induction rel with
  | start stack body => exact initial stack body
  | eval stack code => exact Advances.eval stack code
  | finish p front stack len shape ready => exact Advances.finish p front stack len shape ready
  | landing p front stack len result => exact Advances.landing p front stack len result
  | discard stack first body => exact Advances.discard stack first body
  | inside stack code pre prior => exact Advances.inside stack code pre prior
  | values stack => exact Advances.values stack
  | transfer stack => exact Advances.transfer stack
  | charging stack safe after => exact Advances.charging stack safe after
  | silent live path steps next => exact Advances.silent live path steps next
  | followed _ stable current ih =>
    intro z es first
    obtain ⟨j,_,n,path,more,decrease⟩ := ih first
    obtain ⟨w,steps,last⟩ := lockstep_steps stable path current
    exact ⟨j,w,n,steps,.followed more stable last,decrease⟩
  | exit _ _ lo hi left right =>
    intro z es step
    cases Option.some.inj (lo.symm.trans step)
    exact .one hi (.closed (left.trans right.symm) (Document.halted left))
  | closed _ bad => exact Advances.stuck bad
  | counter w stack check body tail => exact Advances.counter w stack check body tail
  | args stack direct code => exact args stack direct code
  | repeats stack body _ _ loop => exact Advances.repeats stack body loop
  | together stack body _ _ pair => exact Advances.together stack body pair
  | @run _ s _ _ _ _ _ _ stack body =>
    by_cases live : s.isDone = false
    · exact Advances.pair live rfl rfl (.eval (.push stack (.loop body)) body)
    · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live
  | @child _ s _ _ _ _ name stack =>
    by_cases live : s.isDone = false
    · exact effect (name := name) (reply := nested name s) live stack (fun _ _ _ => rfl)
    · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

theorem simulation (d d' : Document) : Simulation (language d) (language d') (Related d d') :=
  ⟨fun rel => rel.done,fun rel => advance rel⟩

/-- Transport the base's certificate for every invocation of the actual
    source. This is independent of parsing, rendering and the entry cap. -/
def preserve {src} (original : Certificate src d) {body functions checkNames}
    (change : Code {table := functions,checkNames} d.body body) :
    Certificate src {d with body, functions} :=
  transport original (simulation _ _) fun _ => ⟨0,.start .empty change⟩

end Decompiler.High.Simplify
