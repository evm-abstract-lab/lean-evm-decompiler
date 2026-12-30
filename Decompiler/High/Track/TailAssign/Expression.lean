import Decompiler.High.Track.TailAssign.Parallel

/-!
While the two continuations differ, the machine still evaluates all
arguments in their original order and uses the unchanged function table.
Native effects, nested calls and prices share the same state and events.
-/
namespace Decompiler.High.Track.TailAssign
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured

variable {d : Document} {s : State} {x : Locals} {a b : List Kont}
  {e f u v : Expr} {ks : List Nat} {k : Nat}

/-- Pay each fee individually before stepping into the selected operand. -/
private theorem paid {fs : List Fee} (live : s.isDone = false)
    (base : Related d k (machine s x a (.eval e)) (machine s x b (.eval f)))
    (more : ∀ {t gs}, Related d k (machine t x a (.eval (.meter gs e))) (machine t x b (.eval (.meter gs f)))) :
    Moves d k (machine s x a (.eval (.meter fs e))) (machine s x b (.eval (.meter fs f))) := by
  cases fs with
  | nil => exact .pair live rfl rfl base
  | cons fee rest =>
    have bill (env : Locals) (stack : List Kont) (term : Expr) :
        transition d (machine s env stack (.eval (.meter (fee::rest) term))) = (do
          let t ← charge env s fee
          some (machine t env stack (.eval (.meter rest term)),observeExit t)) := rfl
    cases got : charge x s fee with
    | none => apply Moves.stuck; rw [step_live live,bill,got]; rfl
    | some t =>
      exact .pair live (by rw [bill,got]; rfl) (by rw [bill,got]; rfl) more

private theorem unchanged (live : s.isDone = false) (stack : Frames (names x) a b) (e : Expr) :
    Moves d 1 (machine s x a (.eval e)) (machine s x b (.eval e)) := by
  cases e with
  | literal | buffer => exact .pair live rfl rfl (.values stack)
  | var n =>
    have read (bs : List Kont) : transition d (machine s x bs (.eval (.var n))) =
        (do let w ← x.lookup n
            some (machine s x bs (.values [w]),[])) := rfl
    cases value : x.lookup n with
    | none => apply Moves.stuck; rw [step_live live,read,value]; rfl
    | some w => exact .pair live (by rw [read,value]; rfl) (by rw [read,value]; rfl) (.values stack)
  | setBuffer => exact .pair live rfl rfl (.eval (.push stack .setBuffer) (.same _))
  | bind => exact .pair live rfl rfl (.eval (.push stack (.bind (.same _))) (.same _))
  | assign => exact .pair live rfl rfl (.eval (.push stack .assign) (.same _))
  | seq => exact .pair live rfl rfl (.eval (.push stack (.next (.same _))) (.same _))
  | tuple | apply | invoke => exact .pair live rfl rfl (.args stack)
  | branch | andThen | orElse =>
    exact .pair live rfl rfl (.eval (.push stack (.choose (.same _) (.same _))) (.same _))
  | loop | whileDo => exact .pair live rfl rfl (.run stack (.body (.same _)))
  | forIn => exact .pair live rfl rfl (.eval (.push stack .range) (.same _))
  | exitLoop => exact .pair live rfl rfl (.eval (.push stack .leave) (.same _))
  | nextIter => exact .pair live rfl rfl (.transfer stack)
  | builder => exact .pair live rfl rfl (.eval (.push stack .build) (.same _))
  | meter => exact paid live (.eval stack (.same _)) (.eval stack (.same _))

theorem Moves.eval (live : s.isDone = false) (stack : Frames (names x) a b)
    (code : Change e f) : Moves d 1 (machine s x a (.eval e)) (machine s x b (.eval f)) := by
  cases code with
  | same e => exact unchanged live stack e
  | price sub => exact paid live (.eval stack sub) (.eval stack (.price sub))
  | seq first rest => exact .pair live rfl rfl (.eval (.push stack (.next rest)) first)
  | bind first rest => exact .pair live rfl rfl (.eval (.push stack (.bind rest)) first)
  | branch left right => exact .pair live rfl rfl (.eval (.push stack (.choose left right)) (.same _))
  | loop body => exact .pair live rfl rfl (.run stack (.body body))
  | whileDo body => exact .pair live rfl rfl (.run stack (.body (.branch body (.same _))))
  | ignore fs body => exact .pair live rfl rfl (.eval (.push stack (.ignore fs)) body)
  | prepaid clear tail => exact .pair live rfl rfl (.prepaid _ stack clear tail)
  | @assignment job old new tail =>
    intro z es step
    have enter : d.step (machine s x a (.eval (.bind false job.temps old job.emit))) =
        some (machine s x (.bind job.temps job.emit::a) (.eval old),[]) := by
      rw [step_live live]; rfl
    cases Option.some.inj (enter.symm.trans step)
    exact ⟨0,_,0,.nil _,.tail (.root job) stack rfl tail,fun _ => Nat.zero_lt_one⟩

/-- The target installs the inner binding frame one silent step earlier.
    The fee lists are concatenated in execution order. Only after the
    entire leading list succeeds does the source enter that binding. -/
theorem Moves.prepaid {w ns fs gs} (live : s.isDone = false) (job : Action)
    (stack : Frames (names x) a b) (clear : job.clear (List.filterMap id ns)) (tail : Finish job u v) :
    Moves d 3
      (machine s x (.bind job.temps job.emit::a) (.eval (.meter fs (.bind w ns (.meter gs e) u))))
      (machine s x (.bind ns v::b) (.eval (.meter (fs ++ gs) e))) := by
  cases fs with
  | nil =>
    let mid := machine s x (.bind job.temps job.emit::a) (.eval (.bind w ns (.meter gs e) u))
    have frame := Frames.pendingBind (.root job) stack clear tail
    have enter : d.step (machine s x (.bind job.temps job.emit::a)
        (.eval (.meter [] (.bind w ns (.meter gs e) u)))) = some (mid,[]) := by
      rw [step_live live]; rfl
    have bind : d.step mid = some (machine s x (.bind ns u::.bind job.temps job.emit::a)
        (.eval (.meter gs e)),[]) := by
      unfold mid
      rw [step_live live]; rfl
    exact Moves.silent (n := 1) (k := 1) live
      (.cons (a := []) (b := []) (y := mid) enter (Steps.one bind)) (.eval frame (.same _))
  | cons g rest =>
    have bill (ks : List Kont) (es : List Fee) (term : Expr) :
        transition d (machine s x ks (.eval (.meter (g::es) term))) = (do
          let t ← charge x s g
          some (machine t x ks (.eval (.meter es term)),observeExit t)) := rfl
    cases got : charge x s g with
    | none => apply Moves.stuck; rw [step_live live,bill,got]; rfl
    | some t =>
      exact .pair live (by rw [bill,got]; rfl)
        (by rw [List.cons_append,bill,got]; rfl) (.prepaid job stack clear tail)

theorem Moves.tail (live : s.isDone = false) (p : Pending) (stack : Frames ks a b)
    (shape : names x = p.keys ++ ks) (code : Finish p.job e f) :
    Moves d 0 (machine s x (p.left a) (.eval e)) (machine s x (p.right b) (.eval f)) := by
  cases code with
  | scalar job diff scalar => exact p.terminal job diff live stack shape scalar
  | pair job clear => exact p.parallel job clear live stack shape
  | exit =>
    have frames := Frames.pendingLeave p stack
    rw [← shape] at frames
    exact .pair live rfl rfl (.eval frames (.same _))
  | branch yes no =>
    have frames := Frames.pendingChoose p stack yes no
    rw [← shape] at frames
    exact .pair live rfl rfl (.eval frames (.same _))
  | price sub => exact paid live (.tail p stack shape sub) (.tail p stack shape (.price sub))
  | seq rest =>
    have frames := Frames.pendingNext p stack rest
    rw [← shape] at frames
    exact .pair live rfl rfl (.eval frames (.same _))
  | bind free rest =>
    have frames := Frames.pendingBind p stack free rest
    rw [← shape] at frames
    exact .pair live rfl rfl (.eval frames (.same _))

private theorem effect {c : Control} {op : String} {reply}
    (live : s.isDone = false) (stack : Frames (names x) a b)
    (call : ∀ ks, transition d (machine s x ks c) = afterNative (machine s x ks c) op reply) :
    Moves d 0 (machine s x a c) (machine s x b c) := by
  rcases reply with _ | ⟨t,vs,events⟩
  · apply Moves.stuck; rw [step_live live,call]; rfl
  · have step (ks) : transition d (machine s x ks c) =
        some (machine t x ks (if t.callStack.isEmpty then .values vs else .child op),events) := by
      rw [call]; rfl
    apply Moves.pair live (step a) (step b)
    split
    · exact .values stack
    · exact .child stack

theorem Moves.child (live : s.isDone = false) (stack : Frames (names x) a b) (op : String) :
    Moves d 0 (machine s x a (.child op)) (machine s x b (.child op)) :=
  effect (op := op) (reply := nested op s) live stack (fun _ => rfl)

private theorem primitive (live : s.isDone = false) (stack : Frames (names x) a b)
    (op : String) (fields : List Field) (vs : List Scalar) :
    Moves d 0 (machine s x a (.args (.prim op fields) vs []))
      (machine s x b (.args (.prim op fields) vs [])) := by
  let c := Control.args (.prim op fields) vs []
  have action (bs : List Kont) : transition d (machine s x bs c) =
      (match pureTypes op fields with
      | some _ => do
        let value ← pureValues op fields vs.reverse
        some (machine s x bs (.values value),[])
      | none => do
        guard fields.isEmpty
        afterNative (machine s x bs c) op (native op vs.reverse s)) := rfl
  cases kind : pureTypes op fields with
  | none =>
    cases allowed : fields.isEmpty with
    | false =>
      apply Moves.stuck
      rw [step_live live,action,kind]
      simp [allowed,guard]
    | true =>
      apply effect (c := c) (op := op) (reply := native op vs.reverse s) live stack
      intro bs
      rw [action,kind]
      simp [allowed,guard]
  | some sig =>
    cases answer : pureValues op fields vs.reverse with
    | none =>
      apply Moves.stuck
      rw [step_live live,action,kind]
      simp [answer]
    | some values =>
      have run (bs) : transition d (machine s x bs c) = some (machine s x bs (.values values),[]) := by
        rw [action,kind]; simp [answer]
      exact .pair live (run a) (run b) (.values stack)

/-- A helper has the same body and sees exactly its formal arguments.
    Restoring the saved caller also restores its pending lexical scopes. -/
private theorem invoke (live : s.isDone = false) (stack : Frames (names x) a b)
    (n : Nat) (vs : List Scalar) :
    Moves d 0 (machine s x a (.args (.fn n) vs [])) (machine s x b (.args (.fn n) vs [])) := by
  let c := Control.args (.fn n) vs []
  have action (bs : List Kont) : transition d (machine s x bs c) = (do
      let f ← d.functions.find? (·.name == n)
      guard (f.params.length == vs.reverse.length)
      let env := (f.params.map Prod.fst).zip vs.reverse
      some (machine s env (.restore x::bs) (.eval f.body),[])) := rfl
  cases found : d.functions.find? (·.name == n) with
  | none => apply Moves.stuck; rw [step_live live,action,found]; rfl
  | some f =>
    cases fit : f.params.length == vs.reverse.length with
    | false =>
      apply Moves.stuck
      rw [step_live live,action,found]
      simp at fit
      simp [fit,guard]
    | true =>
      let env := (f.params.map Prod.fst).zip vs.reverse
      have step (bs) : transition d (machine s x bs c) =
          some (machine s env (.restore x::bs) (.eval f.body),[]) := by
        rw [action,found]
        simp at fit
        simp [fit,guard,env]
      exact .pair live (step a) (step b) (.eval (.restore stack) (.same _))

theorem Moves.args (live : s.isDone = false) (stack : Frames (names x) a b)
    (t : Target) (vs : List Scalar) (es : List Expr) :
    Moves d 0 (machine s x a (.args t vs es)) (machine s x b (.args t vs es)) := by
  cases es with
  | cons e es => exact .pair live rfl rfl (.eval (.push stack .collect) (.same _))
  | nil =>
    cases t with
    | tuple => exact .pair live rfl rfl (.values stack)
    | prim op fs => exact primitive live stack op fs vs
    | fn n => exact invoke live stack n vs

theorem Moves.run {l r : Iteration} (live : s.isDone = false) (stack : Frames (names x) a b)
    (same : Mode l r) : Moves d 0 (machine s x a (.runLoop l)) (machine s x b (.runLoop r)) := by
  cases same with
  | body code => exact .pair live rfl rfl (.eval (.push stack (.boundary (.body code))) code)
  | @range n i m body =>
    by_cases active : i < m
    · have enter (bs) : transition d (machine s x bs (.runLoop (.range n i m body))) =
          some (machine s ((n,.uint (.ofNat i))::x)
            (.pop 1::.boundary (.range n (i+1) m body)::bs) (.eval body),[]) := by
        simp only [transition,ite_eq_left active]; rfl
      exact .pair live (enter a) (enter b) (.eval (.block [n] (.push stack (.boundary .range))) (.same _))
    · have finish (bs) : transition d (machine s x bs (.runLoop (.range n i m body))) =
          some (machine s x bs (.values [.unit]),[]) := by
        simp only [transition,ite_eq_right active]; rfl
      exact .pair live (finish a) (finish b) (.values stack)

end Decompiler.High.Track.TailAssign
