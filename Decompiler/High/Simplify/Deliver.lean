import Decompiler.High.Simplify.Execute

namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured

variable {d d' : Document} {q : Scope} {s : State} {x y : Locals} {a b : List Kont}
  {u v : Expr} {k : Nat} {vs : List Scalar}

private def valuesFor (ns : List (Option Nat)) (vals : List Scalar) :=
  match ns,vals with
  | [_],[.boolean flag,.bytes data] => [Scalar.reply flag data]
  | _,_ => vals

private def added (ns : List (Option Nat)) (vals : List Scalar) : Locals :=
  (ns.zip vals).filterMap fun (n,value) => n.map (·,value)

private theorem newNames {ns} (clear : q.clear ns = true) (vals : List Scalar) :
    ∀ n ∈ (added ns vals).map Prod.fst, q.limit ≤ n := by
  induction ns generalizing vals with
  | nil => simp [added]
  | cons id names ih =>
    obtain ⟨above,rest⟩ := (Bool.and_eq_true _ _).mp clear
    cases vals with
    | nil => simp [added]
    | cons val vals =>
      cases id with
      | none => exact ih rest vals
      | some n =>
        change ∀ k ∈ n :: (added names vals).map Prod.fst, q.limit ≤ k
        exact List.forall_mem_cons.mpr ⟨of_decide_eq_true above,ih rest vals⟩

private theorem bindStep (doc : Document) (s : State) (env : Locals) (ks : List Kont)
    (ns : List (Option Nat)) (body : Expr) (vs : List Scalar) :
    transition doc (machine s env (.bind ns body::ks) (.values vs)) = (do
      let vals := valuesFor ns vs
      guard (ns.length == vals.length)
      let locals := added ns vals
      some (machine s (locals++env) (.pop locals.length::ks) (.eval body),[])) := rfl

private theorem bind {ns} (live : s.isDone = false) (stack : Stacks q x y a b)
    (safe : q.clear ns = true) (body : Code q u v) :
    Advances d d' k (machine s x (.bind ns u::a) (.values vs)) (machine s y (.bind ns v::b) (.values vs)) := by
  by_cases fits : ns.length == (valuesFor ns vs).length
  · have perform (doc env ks e) :
        transition doc (machine s env (.bind ns e::ks) (.values vs)) =
        some (machine s (added ns (valuesFor ns vs)++env)
          (.pop (added ns (valuesFor ns vs)).length::ks) (.eval e),[]) := by
      rw [bindStep]
      simp [fits,guard]
    exact Advances.pair live (perform ..) (perform ..)
      (.eval (.block _ stack (newNames safe _)) body)
  · apply Advances.stuck
    rw [step_live live,bindStep]
    simp [fits,guard]

private theorem assign {n} (live : s.isDone = false) (stack : Stacks q x y a b)
    (safe : q.limit ≤ n) :
    Advances d d' k (machine s x (.assign n::a) (.values vs)) (machine s y (.assign n::b) (.values vs)) := by
  rcases vs with _|⟨v,_|⟨w,vs⟩⟩
  · apply Advances.stuck; rw [step_live live]; rfl
  · cases write : update.run n v x with
    | none => apply Advances.stuck; rw [step_live live,update.step,write]; rfl
    | some next =>
      obtain ⟨after,put,related⟩ := stack.assign safe write
      have one := update.step d s x a n v
      have two := update.step d' s y b n v
      rw [write] at one
      rw [put] at two
      intro z es actual
      rw [step_live live,one] at actual
      cases actual
      exact .one ((step_live live).trans two) (.values related)
  · apply Advances.stuck; rw [step_live live]; rfl

private theorem deliver {l r} (live : s.isDone = false) (stack : Stacks q x y a b)
    (frame : Frame q l r) : Advances d d' k (machine s x (l::a) (.values vs)) (machine s y (r::b) (.values vs)) := by
  cases frame with
  | bind safe body => exact bind live stack safe body
  | assign safe => exact assign live stack safe
  | next h => exact Advances.pair live rfl rfl (.eval stack h)
  | leave => exact Advances.pair live rfl rfl (.transfer stack)
  | loop h => exact Advances.pair live rfl rfl (.run stack h)
  | collect t rest =>
    rcases vs with _|⟨v,_|⟨w,vs⟩⟩ <;> first
    | exact Advances.pair live rfl rfl (.args stack t rest)
    | apply Advances.stuck; rw [step_live live]; rfl
  | choose h j =>
    rcases vs with _|⟨v,_|⟨w,vs⟩⟩ <;> try (apply Advances.stuck; rw [step_live live]; rfl)
    all_goals cases v <;> try (apply Advances.stuck; rw [step_live live]; rfl)
    rename_i flag
    cases flag
    · exact Advances.pair live rfl rfl (.eval stack j)
    · exact Advances.pair live rfl rfl (.eval stack h)
  | setBuffer =>
    rcases vs with _|⟨v,_|⟨w,vs⟩⟩ <;> try (apply Advances.stuck; rw [step_live live]; rfl)
    all_goals cases v <;> try (apply Advances.stuck; rw [step_live live]; rfl)
    exact Advances.pair live rfl rfl (.values stack)

theorem Advances.values (stack : Stacks q x y a b) :
    Advances d d' a.length (machine s x a (.values vs)) (machine s y b (.values vs)) := by
  by_cases live : s.isDone = false
  · cases stack with
    | empty => apply Advances.stuck; rw [step_live live]; rfl
    | push prev frame => exact deliver live prev frame
    | remove prev _ _ _ => exact Advances.idle live rfl (.values prev) (Nat.lt_succ_self _)
    | block xs prev _ =>
      have pop (doc : Document) env ks : transition doc
          (machine s (xs++env) (.pop xs.length::ks) (.values vs)) =
          some (machine s env ks (.values vs),[]) := by
        change some (machine s ((xs++env).drop xs.length) ks (.values vs),[]) = _
        simp
      exact Advances.pair live (pop ..) (pop ..) (.values prev)
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

theorem Advances.transfer {result} (stack : Stacks q x y a b) :
    Advances d d' a.length (machine s x a (.transfer result)) (machine s y b (.transfer result)) := by
  by_cases live : s.isDone = false
  · cases stack with
    | empty => apply Advances.stuck; rw [step_live live]; rfl
    | push prev frame =>
      cases frame <;> try exact Advances.pair live rfl rfl (.transfer prev)
      rename_i body
      cases result with
      | none => exact Advances.pair live rfl rfl (.run prev body)
      | some vs => exact Advances.pair live rfl rfl (.values prev)
    | remove prev _ _ _ => exact Advances.idle live rfl (.transfer prev) (Nat.lt_succ_self _)
    | block xs prev _ =>
      have pop (doc : Document) env ks : transition doc
          (machine s (xs++env) (.pop xs.length::ks) (.transfer result)) =
          some (machine s env ks (.transfer result),[]) := by
        change some (machine s ((xs++env).drop xs.length) ks (.transfer result),[]) = _
        simp
      exact Advances.pair live (pop ..) (pop ..) (.transfer prev)
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

end Decompiler.High.Simplify
