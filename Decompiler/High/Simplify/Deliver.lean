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

private theorem names_added (ns : List (Option Nat)) (vals : List Scalar)
    (len : ns.length = vals.length) :
    (added ns vals).map Prod.fst = ns.filterMap id := by
  induction ns generalizing vals with
  | nil => simp [added]
  | cons a ns ih =>
    cases vals with
    | nil => contradiction
    | cons x xs =>
      have h := ih xs (Nat.succ.inj len)
      cases a with
      | none => exact h
      | some k => exact congrArg (k :: ·) h

private theorem bindStep (doc : Document) (s : State) (env : Locals) (ks : List Kont)
    (ns : List (Option Nat)) (body : Expr) (vs : List Scalar) :
    transition doc (machine s env (.bind ns body::ks) (.values vs)) = (do
      let vals := valuesFor ns vs
      guard (ns.length == vals.length)
      let locals := added ns vals
      some (machine s (locals++env) (.pop locals.length::ks) (.eval body),[])) := rfl

private theorem bind {ns} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (safe : q.clear ns = true) (body : Code (q.extend (ns.filterMap id)) u v) :
    Advances d d' k (machine s x (.bind ns u::a) (.values vs)) (machine s y (.bind ns v::b) (.values vs)) := by
  by_cases fits : ns.length == (valuesFor ns vs).length
  · have perform (doc env ks e) :
        transition doc (machine s env (.bind ns e::ks) (.values vs)) =
        some (machine s (added ns (valuesFor ns vs)++env)
          (.pop (added ns (valuesFor ns vs)).length::ks) (.eval e),[]) := by
      rw [bindStep]
      simp [fits,guard]
    rw [← names_added _ _ (eq_of_beq fits)] at body
    exact Advances.pair live (perform ..) (perform ..)
      (.eval (.block _ stack (newNames safe _)) body)
  · apply Advances.stuck
    rw [step_live live,bindStep]
    simp [fits,guard]

private theorem assign {n} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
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

private theorem deliver {l r} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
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

/-- A nested sequence of single binders unwinds one entry at a time.
    The outlined call releases its whole tuple together. Respect this
    difference for both normal results and nonlocal loop transfers. -/
private theorem unwind {xs ys : Locals} {c : Control} {rank}
    (live : s.isDone = false) (cons : xs ≠ [])
    (resume : Related d d' rank (machine s x a c) (machine s y b c)) (fits : rank = a.length)
    (pop : ∀ doc env ks n, transition doc (machine s env (.pop n::ks) c) =
      some (machine s (env.drop n) ks c,[])) :
    Advances d d' (popMany xs a).length (machine s (xs++x) (popMany xs a) c)
      (machine s (ys++y) (popBlock ys b) c) := by
  have dropAll (ls : Locals) : Steps (language d) ls.length
      (machine s (ls++x) (popMany ls a) c) [] (machine s x a c) := by
    induction ls with
    | nil => exact .nil _
    | cons e ls ih =>
      have step := (step_live live).trans (pop d (e::ls++x) (popMany ls a) 1)
      simpa [popMany,List.replicate_succ] using
        Steps.cons (s := language d) (a := []) step ih
  have packed : Silent d' (machine s (ys++y) (popBlock ys b) c) (machine s y b c) := by
    cases ys with
    | nil => exact ⟨0,.nil _⟩
    | cons v ys =>
      apply Silent.one
      rw [step_live live]
      change transition _ (machine _ _ (.pop (v::ys).length::b) _) = _
      rw [pop,List.drop_left]
  obtain ⟨l,run⟩ := packed
  cases xs with
  | nil => contradiction
  | cons v xs =>
    intro z es step
    have first := (step_live live).trans (pop d (v::xs++x) (popMany xs a) 1)
    have h : d.step (machine s ((v::xs)++x) (popMany (v::xs) a) c) =
        some (machine s (xs++x) (popMany xs a) c,[]) := by
      simpa [popMany,List.replicate_succ] using first
    cases Option.some.inj (h.symm.trans step)
    cases xs with
    | nil => exact ⟨_,_,_,run,resume,by simp [popMany,fits]⟩
    | cons v' tail =>
      have move := dropAll (v'::tail)
      refine ⟨_,_,_,run,.silent (n := tail.length) live move (.nil _) resume,?_⟩
      simp [popMany,fits]
      omega

theorem Advances.values (stack : Stacks d'.functions q x y a b) :
    Advances d d' a.length (machine s x a (.values vs)) (machine s y b (.values vs)) := by
  by_cases live : s.isDone = false
  · cases stack with
    | empty => apply Advances.stuck; rw [step_live live]; rfl
    | push prev frame => exact deliver live prev frame
    | remove prev _ _ _ => exact Advances.idle live rfl (.values prev) (Nat.lt_succ_self _)
    | fragment prev ext => exact unwind live ext.nonempty (.values prev) rfl (fun _ _ _ _ => rfl)
    | block xs prev _ =>
      have pop (doc : Document) env ks : transition doc
          (machine s (xs++env) (.pop xs.length::ks) (.values vs)) =
          some (machine s env ks (.values vs),[]) := by
        change some (machine s ((xs++env).drop xs.length) ks (.values vs),[]) = _
        simp
      exact Advances.pair live (pop ..) (pop ..) (.values prev)
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

theorem Advances.transfer {result} (stack : Stacks d'.functions q x y a b) :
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
    | fragment prev ext => exact unwind live ext.nonempty (.transfer prev) rfl (fun _ _ _ _ => rfl)
    | block xs prev _ =>
      have pop (doc : Document) env ks : transition doc
          (machine s (xs++env) (.pop xs.length::ks) (.transfer result)) =
          some (machine s env ks (.transfer result),[]) := by
        change some (machine s ((xs++env).drop xs.length) ks (.transfer result),[]) = _
        simp
      exact Advances.pair live (pop ..) (pop ..) (.transfer prev)
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

end Decompiler.High.Simplify
