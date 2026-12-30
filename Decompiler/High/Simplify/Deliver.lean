import Decompiler.High.Simplify.Execute

namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured

variable {d d' : Document} {q : Scope} {s : State} {x y : Locals} {a b : List Kont}
  {u v : Expr} {k : Nat} {vs : List Scalar}

def valuesFor (ns : List (Option Nat)) (vals : List Scalar) :=
  match ns,vals with
  | [_],[.boolean flag,.bytes data] => [Scalar.reply flag data]
  | _,_ => vals

def added (ns : List (Option Nat)) (vals : List Scalar) : Locals :=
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

theorem bindStep (doc : Document) (s : State) (env : Locals) (ks : List Kont)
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

private theorem simpleFlag (flag : Nat) : simple (flag+1) (flagWord flag) = true := by
  simp [simple,admissible,admissibleList,flagWord,
    show unaryOutput "bool.word" [] = true from rfl]

private theorem readFlag (flag : Nat) (val : Scalar) (xs : Locals) :
    compute ((flag,val)::xs) (flagWord flag) = oneValue "bool.word" [] [val] := by
  simp [flagWord,compute,readTerm,readTerms,List.lookup]

/-- The two source scopes contain the conversion and the flag. The
    target has just the flag. Both names remain protected from mutation
    and rebinding throughout the rewritten lexical continuation. -/
private theorem flagExtension {flag n : Nat} {val word : Scalar}
    (kept : q.limit ≤ flag) (fresh : q.limit ≤ n)
    (result : oneValue "bool.word" [] [val] = some word) :
    Extension q (q.withFlag flag n) [(n,word),(flag,val)] [(flag,val)] := by
  refine ⟨Scope.extend_table ..,?_,?_,?_,by simp,?_⟩
  · change q.limit ≤ max flag n + 1
    omega
  · intro k h
    change k < max flag n + 1
    simp at h
    omega
  · intro k h
    change k < max flag n + 1
    simp at h
    omega
  · intro old new agree
    have prior : (q.extend [flag]).agree ((flag,val)::old) ((flag,val)::new) :=
      agree.push [(flag,val)] (by simpa using kept)
    exact prior.defineAt (by rw [Scope.extend_limit]; exact fresh)
      (Nat.lt_succ_of_le (Nat.le_max_right ..)) (Nat.succ_le_succ (Nat.le_max_left ..))
      (simpleFlag flag) ((readFlag ..).trans result)

/-- Inspect the actual first result, with no typing or native-call
    assumption. A failed conversion reaches the original stuck state
    before the continuation can run. Success installs exactly one
    Boolean-derived word and adds no payment or observation. -/
private theorem converted {flag n} (live : s.isDone = false)
    (stack : Stacks d'.functions q x y a b) (kept : q.limit ≤ flag) (fresh : q.limit ≤ n)
    (body : Code (q.withFlag flag n) u v) (val : Scalar) :
    ∃ i, Related d d' i
      (machine s ((flag,val)::x) (.pop 1::a) (.eval (.bind false [some n] (flagWord flag) u)))
      (machine s ((flag,val)::y) (.pop 1::b) (.eval v)) := by
  let xs := (flag,val)::x
  let ks := Kont.bind [some n] u:: .pop 1::a
  have enter : d.step (machine s xs (.pop 1::a) (.eval (.bind false [some n] (flagWord flag) u))) =
      some (machine s xs ks (.eval (flagWord flag)),[]) := by rw [step_live live]; rfl
  have run := evaluate (d := d) xs ks live (flagWord flag) (simpleFlag flag)
  rw [readFlag] at run
  cases result : oneValue "bool.word" [] [val] with
  | none =>
    rw [result] at run
    obtain ⟨_,⟨_,path⟩,ready,bad⟩ := run
    exact ⟨_,.silent live (.cons enter path) (.nil _) (.closed (ready.trans live.symm) bad)⟩
  | some word =>
    rw [result] at run
    have install : d.step (machine s xs ks (.values [word])) =
        some (machine s ((n,word)::xs) (.pop 1:: .pop 1::a) (.eval u),[]) := by
      rw [step_live live]; cases word <;> rfl
    obtain ⟨_,path⟩ := Silent.then run (.one install)
    have ext := flagExtension kept fresh result
    exact ⟨_,.silent live (.cons enter path) (.nil _)
      (.eval (.twoBlocks 1 1 stack ext rfl) body)⟩

private theorem bindFlag {flag n} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (kept : q.limit ≤ flag) (fresh : q.limit ≤ n) (body : Code (q.withFlag flag n) u v) :
    Advances d d' k
      (machine s x (.bind [some flag,none] (.bind false [some n] (flagWord flag) u)::a) (.values vs))
      (machine s y (.bind [some flag,none] v::b) (.values vs)) := by
  rcases vs with _|⟨val,_|⟨_,_|⟨_,_⟩⟩⟩ <;> try (apply Advances.stuck; rw [step_live live]; rfl)
  obtain ⟨_,next⟩ := converted (d := d) live stack kept fresh body val
  exact Advances.pair live rfl rfl next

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

/-- The source can resume only after binding one value. In particular
    the reply-pair convention of the language must be respected. -/
private theorem ignored {n} (live : s.isDone = false) (stack : Stacks d'.functions {} x y a b)
    (body : Code (Scope.hide n) u v) :
    Advances d d' k (machine s x (.bind [some n] u::a) (.values vs))
      (machine s y (.next v::b) (.values vs)) := by
  cases same : valuesFor [some n] vs with
  | nil =>
    apply Advances.stuck
    rw [step_live live,bindStep,same]; rfl
  | cons val more =>
    cases more with
    | cons =>
      apply Advances.stuck
      rw [step_live live,bindStep,same]; rfl
    | nil =>
      have step : transition d (machine s x (.bind [some n] u::a) (.values vs)) =
          some (machine s ((n,val)::x) (.pop 1::a) (.eval u),[]) := by
        rw [bindStep,same]; rfl
      have other : transition d' (machine s y (.next v::b) (.values vs)) =
          some (machine s y b (.eval v),[]) := rfl
      exact fun {_ _} hit => Advances.pair live step other (.eval (.fragment stack (Extension.hide n val)) body) hit

private theorem discardBindings {o : Omissions} {ns : List (Option Nat)} {ws : List Scalar}
    (live : s.isDone = false) (stack : Stacks d'.functions o.scope x y a b) (used : ns.filterMap id ≠ [])
    (body : Code (o.hide (ns.filterMap id)).scope u v) :
    Advances d d' k (machine s x (.bind ns u::a) (.values vs)) (machine s y (.next v::b) (.values ws)) := by
  by_cases fits : ns.length == (valuesFor ns vs).length
  · have perform : transition d (machine s x (.bind ns u::a) (.values vs)) =
        some (machine s (added ns (valuesFor ns vs)++x)
          (.pop (added ns (valuesFor ns vs)).length::a) (.eval u),[]) := by
      rw [bindStep]
      simp [fits,guard]
    have names := names_added ns _ (eq_of_beq fits)
    exact Advances.pair live perform rfl (.eval (.hidden stack (Extension.hideNames names used)) body)
  · apply Advances.stuck
    rw [step_live live,bindStep]
    simp [fits,guard]

private theorem preceding {l r} (live : s.isDone = false) (p : Pending) (front : Locals)
    (stack : Stacks d'.functions p.outer.scope x y a b) (len : front.length = p.pops.sum) (frame : Leading p.outer.scope p.kind l r) :
    Advances d d' k (machine s (front++x) (l::p.left a) (.values vs))
      (machine s (front++y) (r::p.right b) (.values vs)) := by
  cases frame with
  | next body =>
    obtain ⟨_,step⟩ := prepareFinish (d := d) live p front stack len body
    exact Advances.pair live rfl rfl step
  | @bind ns e f body =>
    by_cases fits : ns.length == (valuesFor ns vs).length
    · let xs := added ns (valuesFor ns vs)
      have perform (doc env ks term) :
          transition doc (machine s (front++env) (.bind ns term::ks) (.values vs)) =
            some (machine s ((xs++front)++env) (.pop xs.length::ks) (.eval term),[]) := by
        rw [bindStep]
        simp [xs,fits,guard]
      have longer : (xs++front).length = (p.enter xs.length).pops.sum := by
        simp [Pending.enter,len]
      obtain ⟨_,step⟩ := prepareFinish (d := d) live (p.enter xs.length) (xs++front) stack longer body
      exact Advances.pair live (perform ..) (perform ..) step
    · apply Advances.stuck
      rw [step_live live,bindStep]
      simp [fits,guard]
  | choose yes no =>
    rcases vs with _|⟨v,_|⟨w,vs⟩⟩ <;> try (apply Advances.stuck; rw [step_live live]; rfl)
    all_goals cases v <;> try (apply Advances.stuck; rw [step_live live]; rfl)
    rename_i flag
    cases flag
    · obtain ⟨_,step⟩ := prepareFinish (d := d) live p front stack len no
      exact Advances.pair live rfl rfl step
    · obtain ⟨_,step⟩ := prepareFinish (d := d) live p front stack len yes
      exact Advances.pair live rfl rfl step

private theorem component {o : Omissions} {first n m} {v₁ v₂ : Scalar}
    (live : s.isDone = false) (stack : Stacks d'.functions o.scope x y a b)
    (body : Code (o.single n m first).scope u v) :
    Advances d d' k
      (machine s x (.bind [some n,some m] u::a) (.values [v₁,v₂]))
      (machine s y (.bind [some (Kept.select first n m)] v::b) (.values [Kept.select first v₁ v₂])) := by
  have left : transition d (machine s x (.bind [some n,some m] u::a) (.values [v₁,v₂])) =
      some (machine s ([(n,v₁),(m,v₂)]++x) (.pop 2::a) (.eval u),[]) := by rw [bindStep]; rfl
  have right : transition d' (machine s y (.bind [some (Kept.select first n m)] v::b)
      (.values [Kept.select first v₁ v₂])) =
      some (machine s ([(Kept.select first n m,Kept.select first v₁ v₂)]++y) (.pop 1::b) (.eval v),[]) := by
    rw [bindStep]
    cases Kept.select first v₁ v₂ <;> rfl
  exact fun {_ _} hit => Advances.pair live left right
    (.eval (.grouped stack (Extension.single n m first v₁ v₂)) body) hit

/-- Restore common lexical blocks one at a time before installing the
    selected result. Escaping control never observes a new binding. -/
theorem Advances.landing {c t} (p : Pending) (front : Locals) (stack : Stacks d'.functions p.outer.scope x y a b)
    (len : front.length = p.pops.sum) (result : Landing p.kind c t) :
    Advances d d' 0 (machine s (front++x) (p.left a) c) (machine s (front++y) (p.right b) t) := by
  by_cases live : s.isDone = false
  · obtain ⟨o,kind,l,r,stored,pops⟩ := p
    cases pops with
    | nil =>
      have zero : front = [] := List.eq_nil_of_length_eq_zero len
      subst front
      change Landing kind c t at result
      cases stored with
      | gone used body =>
        cases result with
        | gone => exact discardBindings live stack used body
        | escape => exact Advances.pair live rfl rfl (.transfer stack)
      | part body =>
        cases result with
        | part => exact component live stack body
        | escape => exact Advances.pair live rfl rfl (.transfer stack)
    | cons n pops =>
      let q : Pending := ⟨o,kind,l,r,stored,pops⟩
      change front.length = (n::pops).sum at len
      rw [List.sum_cons] at len
      have enough : n ≤ front.length := by omega
      have size : (front.drop n).length = q.pops.sum := by
        change (front.drop n).length = pops.sum
        rw [List.length_drop]; omega
      have drop (doc : Document) (env : Locals) (ks : List Kont) (ctrl : Control)
          (go : transition doc (machine s (front++env) (.pop n::ks) ctrl) =
            some (machine s ((front++env).drop n) ks ctrl,[])) :
          transition doc (machine s (front++env) (.pop n::ks) ctrl) =
            some (machine s (front.drop n++env) ks ctrl,[]) := by
        rw [go,List.drop_append_of_le_length enough]
      change Landing kind c t at result
      have resume : Related d d' 0 (machine s (front.drop n++x) (q.left a) c)
          (machine s (front.drop n++y) (q.right b) t) := .landing q _ stack size result
      cases result <;> exact Advances.pair live
        (drop d x (q.left a) _ rfl) (drop d' y (q.right b) _ rfl) resume
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

private theorem deliver {l r} (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (frame : Frame q l r) : Advances d d' k (machine s x (l::a) (.values vs)) (machine s y (r::b) (.values vs)) := by
  cases frame with
  | bind safe body => exact bind live stack safe body
  | bindFlag kept fresh body => exact bindFlag live stack kept fresh body
  | assign safe => exact assign live stack safe
  | dropResult eq body => subst q; exact ignored live stack body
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

/-- The source pops its hidden tuple in one silent step while the target waits. -/
private theorem popHidden {xs : Locals} {c : Control} (live : s.isDone = false)
    (resume : Related d d' a.length (machine s x a c) (machine s y b c))
    (pop : transition d (machine s (xs++x) (.pop xs.length::a) c) =
      some (machine s ((xs++x).drop xs.length) a c,[])) :
    Advances d d' (a.length + 1) (machine s (xs++x) (.pop xs.length::a) c) (machine s y b c) := by
  rw [List.drop_left] at pop
  exact Advances.idle live pop resume (Nat.lt_succ_self _)

/-- Each machine pops its own tuple in one silent step. The outer
    environments are restored for both values and loop transfers. -/
private theorem popTuple {xs ys : Locals} {c : Control} {rank}
    (live : s.isDone = false)
    (resume : Related d d' rank (machine s x a c) (machine s y b c))
    (pop : ∀ doc env ks n, transition doc (machine s env (.pop n::ks) c) =
      some (machine s (env.drop n) ks c,[])) :
    Advances d d' k (machine s (xs++x) (.pop xs.length::a) c)
      (machine s (ys++y) (.pop ys.length::b) c) := by
  refine Advances.pair (es' := []) live ?_ ?_ resume <;> rw [pop,List.drop_left]

/-- The first source pop consumes one unit of rank while the target waits.
    The second pop and the tuple pop restore the two outer environments. -/
private theorem popTwoBlocks {xs ys : Locals} {n m : Nat} {c : Control}
    (live : s.isDone = false) (len : xs.length = n + m)
    (resume : Related d d' a.length (machine s x a c) (machine s y b c))
    (pop : ∀ doc env ks count, transition doc (machine s env (.pop count::ks) c) =
      some (machine s (env.drop count) ks c,[])) :
    Advances d d' (a.length + 2) (machine s (xs++x) (.pop n:: .pop m::a) c)
      (machine s (ys++y) (.pop ys.length::b) c) := by
  refine Advances.silent (n := 1) (m := 1) ?_ ?_ ?_ resume
  · exact live
  · have first := (step_live live).trans (pop d (xs++x) (.pop m::a) n)
    have second := (step_live live).trans (pop d ((xs++x).drop n) a m)
    rw [List.drop_drop,← len,List.drop_left] at second
    exact Steps.cons (a := []) first (Steps.one second)
  · have packed := (step_live live).trans (pop d' (ys++y) b ys.length)
    rw [List.drop_left] at packed
    exact Steps.one packed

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

/-- On success the two literals differ for precisely two silent steps.
    Each machine then resumes the corresponding tail with the same state. -/
private theorem skip (live : s.isDone = false) (stack : Stacks d'.functions q x y a b)
    (body : Code q u v) (pass : Bool) :
    Related d d' 3 (machine s x (.next u::a) (.eval (.literal .unit)))
      (machine s y (.next v::b) (.eval (.literal (.boolean pass)))) := by
  have run (doc : Document) (env : Locals) (ks : List Kont) (e : Expr) (value : Scalar) :
      Steps (language doc) 2 (machine s env (.next e::ks) (.eval (.literal value))) []
        (machine s env ks (.eval e)) := by
    have first : doc.step (machine s env (.next e::ks) (.eval (.literal value))) =
        some (machine s env (.next e::ks) (.values [value]),[]) := by rw [step_live live]; rfl
    have last : doc.step (machine s env (.next e::ks) (.values [value])) =
        some (machine s env ks (.eval e),[]) := by rw [step_live live]; rfl
    exact Steps.cons (s := language doc) (a := []) first (Steps.one (s := language doc) last)
  exact .silent (n := 1) live (run ..) (run ..) (.eval stack body)

/-- The exit arm retains the pending sequence. No totality assumption on
    that arm or on the condition is needed, even for a malformed result. -/
private theorem chooseGuard {e e'} (live : s.isDone = false) (pass : Bool)
    (stack : Stacks d'.functions q x y a b) (arm : Code q e e') (body : Code q u v) :
    Advances d d' k
      (machine s x (guardChoice pass .unit e:: .next u::a) (.values vs))
      (machine s y (guardChoice pass (.boolean pass) e':: .next v::b) (.values vs)) := by
  cases pass <;> rcases vs with _|⟨val,_|⟨_,_⟩⟩ <;> try (apply Advances.stuck; rw [step_live live]; rfl)
  all_goals cases val <;> try (apply Advances.stuck; rw [step_live live]; rfl)
  all_goals
    rename_i flag
    cases flag
    all_goals first
      | exact Advances.pair live rfl rfl (.eval (.push stack (.next body)) arm)
      | exact Advances.pair live rfl rfl (skip live stack body true)
      | exact Advances.pair live rfl rfl (skip live stack body false)

theorem Advances.values (stack : Stacks d'.functions q x y a b) :
    Advances d d' a.length (machine s x a (.values vs)) (machine s y b (.values vs)) := by
  by_cases live : s.isDone = false
  · cases stack with
    | empty => apply Advances.stuck; rw [step_live live]; rfl
    | counter w prev gate body tail =>
      exact Advances.updateCounter w live prev gate body tail
    | push prev frame => exact deliver live prev frame
    | leading p xs prev len frame => exact preceding live p xs prev len frame
    | guard pass prev arm body => exact chooseGuard live pass prev arm body
    | remove prev _ _ _ => exact Advances.idle live rfl (.values prev) (Nat.lt_succ_self _)
    | hidden prev _ => exact popHidden live (.values prev) rfl
    | fragment prev ext => exact unwind live ext.nonempty (.values prev) rfl (fun _ _ _ _ => rfl)
    | block _ prev _ | grouped prev _ => exact popTuple live (.values prev) (fun _ _ _ _ => rfl)
    | twoBlocks _ _ prev _ len => exact popTwoBlocks live len (.values prev) (fun _ _ _ _ => rfl)
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

private theorem acrossUpdate (d : Document) (env : Locals) (ks : List Kont)
    (ns : List (Option Nat)) (e body : Expr) (out : Option (List Scalar)) (live : s.isDone = false) :
    Segment (language d)
      (machine s env (.bind ns e::.boundary (.repeatBody body)::ks) (.transfer out)) []
      (machine s env ks (out.elim (.runLoop (.repeatBody body)) Control.values)) := by
  refine ⟨1,.cons (a := []) (y := machine s env (.boundary (.repeatBody body)::ks) (.transfer out))
    ?_ (Steps.one ?_)⟩
  all_goals change Document.step _ _ = _; rw [step_live live]; rfl

theorem Advances.transfer {result} (stack : Stacks d'.functions q x y a b) :
    Advances d d' a.length (machine s x a (.transfer result)) (machine s y b (.transfer result)) := by
  by_cases live : s.isDone = false
  · cases stack with
    | empty => apply Advances.stuck; rw [step_live live]; rfl
    | @counter p n l r src dst u v w prev gate body tail =>
      have left := acrossUpdate d ((p.index,w)::l) (.pop 1::.bind [some n] u::src)
        [some p.temp] p.update p.original result live
      have right := acrossUpdate d' ((p.index,w)::r) (.pop 1::.next v::dst)
        [some p.temp] p.assign p.iterationBody result live
      cases result with
      | none =>
        exact fun first => Advances.segments (by exact live) left right (.counter w prev gate body tail) first
      | some =>
        have ret := Stacks.push prev (Frame.dropResult rfl tail)
        exact fun first => Advances.segments (by exact live) left right
          (.values (.block [(p.index,w)] ret (fun _ _ => Nat.zero_le _))) first
    | leading p xs prev len frame =>
      cases frame <;> exact Advances.pair live rfl rfl (.landing p xs prev len (.escape _ _))
    | push prev frame =>
      cases frame <;> try exact Advances.pair live rfl rfl (.transfer prev)
      rename_i body
      cases result with
      | none => exact Advances.pair live rfl rfl (.run prev body)
      | some vs => exact Advances.pair live rfl rfl (.values prev)
    | guard pass prev _ body =>
      cases pass <;> exact Advances.pair live rfl rfl (.transfer (.push prev (.next body)))
    | remove prev _ _ _ => exact Advances.idle live rfl (.transfer prev) (Nat.lt_succ_self _)
    | hidden prev _ => exact popHidden live (.transfer prev) rfl
    | fragment prev ext => exact unwind live ext.nonempty (.transfer prev) rfl (fun _ _ _ _ => rfl)
    | block _ prev _ | grouped prev _ => exact popTuple live (.transfer prev) (fun _ _ _ _ => rfl)
    | twoBlocks _ _ prev _ len => exact popTwoBlocks live len (.transfer prev) (fun _ _ _ _ => rfl)
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

end Decompiler.High.Simplify
