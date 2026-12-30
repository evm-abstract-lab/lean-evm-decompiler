import Batteries.Tactic.OpenPrivate
import Decompiler.High.Simplify.Simulation
import Decompiler.High.Simplify.Reduction
import DecompilerBase.Formal.Structured

/-!
Put the nonempty branch first in an executable high program. This pass
can run after outlining. It rewrites both the entry point and every
function, including conditions that make calls or carry their own fees.
-/
namespace Decompiler.High.FlipGuard
open EvmLang EvmLang.High EvmSemantics EVM
open DecompilerBase.Structured hiding deliver

def shouldFlip (yes no : Expr) : Bool :=
  (yes matches .literal .unit) && !(no matches .literal .unit)

open private Simplify.Reduction.inverse? Simplify.Reduction.inverted Simplify.Reduction.bit
  from Decompiler.High.Simplify.Reduction

def inverseName? (op : String) : Option String :=
  (Simplify.Reduction.inverse? op).map Subtype.val

def inverseTest? : Expr → Option Expr
  | .apply op [] [a,b] => (inverseName? op).map (fun alt => .apply alt [] [a,b])
  | _ => none

def reverseTest (v : Expr) : Expr := (inverseTest? v).getD (.apply "!" [] [v])

/-- The same checked comparison table determines both operand signatures
    and the law relating successful boolean results. -/
private theorem signatures {op alt} (found : inverseName? op = some alt) :
    Simplify.Reduction.inverted op alt ∧
    pureTypes op [] = some ([.number,.number],[.boolean]) ∧
    pureTypes alt [] = some ([.number,.number],[.boolean]) := by
  obtain ⟨item,ok,rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨item.property,?_⟩
  unfold Simplify.Reduction.inverse? at ok
  split at ok <;> cases ok <;> exact ⟨rfl,rfl⟩

private theorem result {op alt a b vals} (found : inverseName? op = some alt)
    (read : pureValues op [] [a,b] = some vals) :
    ∃ flag, vals = [.boolean flag] ∧ pureValues alt [] [a,b] = some [.boolean (!flag)] := by
  obtain ⟨proof,sig,_⟩ := signatures found
  have typed := congrArg Prod.snd (Option.some.inj ((pureValues_typed read).symm.trans sig))
  change vals.map Pure.ScalarKind = [.boolean] at typed
  rcases vals with _|⟨v,_|tail⟩
  · simp at typed
  · cases v <;> simp [Pure.ScalarKind] at typed
    case boolean flag =>
      refine ⟨flag,rfl,?_⟩
      have first : Simplify.oneValue op [] [a,b] = some (.boolean flag) := by
        unfold Simplify.oneValue
        rw [read]
        rfl
      have last := proof a b
      rw [first,Option.bind_some,Simplify.Reduction.bit] at last
      unfold Simplify.oneValue at last
      cases outcome : pureValues alt [] [a,b] with
      | none => rw [outcome] at last; contradiction
      | some out =>
        rw [outcome] at last
        rcases out with _|⟨w,_|more⟩
        · contradiction
        · have eq : Scalar.boolean (!flag) = w := Option.some.inj last
          rw [eq]
        · contradiction
  · simp at typed

mutual
def rewrite : Expr → Expr
  | .literal v => .literal v
  | .var n => .var n
  | .buffer => .buffer
  | .setBuffer e => .setBuffer (rewrite e)
  | .bind mutable names v body => .bind mutable names (rewrite v) (rewrite body)
  | .assign n v => .assign n (rewrite v)
  | .seq a b => .seq (rewrite a) (rewrite b)
  | .tuple items => .tuple (rewriteList items)
  | .branch c a b =>
    if shouldFlip a b then .branch (reverseTest (rewrite c)) (rewrite b) (rewrite a)
    else .branch (rewrite c) (rewrite a) (rewrite b)
  | .andThen a b => .andThen (rewrite a) (rewrite b)
  | .orElse a b => .orElse (rewrite a) (rewrite b)
  | .loop result body => .loop result (rewrite body)
  | .whileDo c body => .whileDo (rewrite c) (rewrite body)
  | .forIn n count body => .forIn n (rewrite count) (rewrite body)
  | .exitLoop v => .exitLoop (rewrite v)
  | .nextIter => .nextIter
  | .builder n init body => .builder n (rewrite init) (rewrite body)
  | .apply n fs args => .apply n fs (rewriteList args)
  | .invoke n args => .invoke n (rewriteList args)
  | .meter fees body => .meter fees (rewrite body)
termination_by structural e => e

def rewriteList : List Expr → List Expr
  | [] => []
  | e::es => rewrite e :: rewriteList es
termination_by structural es => es
end

private theorem original {cond target} (hit : inverseTest? (rewrite cond) = some target) :
    ∃ op alt a b, inverseName? op = some alt ∧ cond = .apply op [] [a,b] ∧
      target = .apply alt [] [rewrite a,rewrite b] := by
  cases cond <;> simp only [rewrite] at hit <;> try contradiction
  case branch => split at hit <;> contradiction
  case apply op fields args =>
    rcases fields with _|fields
    · rcases args with _|⟨a,_|⟨b,_|more⟩⟩
      · contradiction
      · contradiction
      · change (inverseName? op).map (fun alt => Expr.apply alt [] [rewrite a,rewrite b]) = some target at hit
        obtain ⟨alt,found,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact ⟨op,alt,a,b,found,rfl,rfl⟩
      · contradiction
    · contradiction

/-- The source-position scanner can classify the original predicate
    directly, without rebuilding the entire predicate subtree. -/
theorem inverseTest_rewrite (c : Expr) :
    inverseTest? (rewrite c) = (inverseTest? c).map rewrite := by
  cases c <;> rw [rewrite] <;> try rfl
  case branch => split <;> rfl
  case apply op fs args =>
    rcases fs with _|fs
    · rcases args with _|⟨a,_|⟨b,_|tail⟩⟩
      · rfl
      · rfl
      · simp only [rewriteList,inverseTest?]
        cases inverseName? op <;> rfl
      · rfl
    · rfl

theorem inverseShape (c : Expr) :
    (inverseTest? (rewrite c)).isSome = (inverseTest? c).isSome := by
  rw [inverseTest_rewrite,Option.isSome_map]

private inductive Edit {α : Type} (input output : α) where
  | same (eq : input = output)
  | new (value : α) (eq : value = output)

namespace Edit

variable {α β γ : Type} {x y : α} {a b : β}

@[inline] private def value : Edit x y → α
  | .same _ => x
  | .new v _ => v

private theorem correct (e : Edit x y) : e.value = y := by
  cases e <;> assumption

@[inline] private def wrap (f : α → β) : Edit x y → Edit (f x) (f y)
  | .same eq => .same (congrArg f eq)
  | .new v eq => .new (f v) (congrArg f eq)

@[inline] private def pair (f : α → β → γ) (l : Edit x y) (r : Edit a b) :
    Edit (f x a) (f y b) :=
  match l,r with
  | .same hl,.same hr => .same (by rw [hl,hr])
  | _,_ => .new (f l.value r.value) (by rw [l.correct,r.correct])

private def condition {c a b : Expr} (test : Edit c (rewrite c))
    (yes : Edit a (rewrite a)) (no : Edit b (rewrite b)) :
    Edit (.branch c a b) (rewrite (.branch c a b)) :=
  if flip : shouldFlip a b then
    .new (.branch (reverseTest test.value) no.value yes.value) (by
      rw [test.correct,no.correct,yes.correct,rewrite,ite_eq_left flip])
  else
    match test,yes,no with
    | .same t,.same y,.same n => .same (by
      rw [rewrite,ite_eq_right flip,← t,← y,← n])
    | _,_,_ => .new (.branch test.value yes.value no.value) (by
      rw [test.correct,yes.correct,no.correct,rewrite,ite_eq_right flip])

end Edit

/- Keep the old nodes for prices, operands and subtrees with no
   reoriented test. The location index can share them with the final
   document until publication releases the original input. -/
mutual
private def update : (e : Expr) → Edit e (rewrite e)
  | .literal _ | .var _ | .buffer | .nextIter => .same rfl
  | .setBuffer e => .wrap Expr.setBuffer (update e)
  | .bind w ns a b => .pair (Expr.bind w ns) (update a) (update b)
  | .assign n e => .wrap (Expr.assign n) (update e)
  | .seq a b => .pair Expr.seq (update a) (update b)
  | .tuple items => .wrap Expr.tuple (updates items)
  | .branch c a b => .condition (update c) (update a) (update b)
  | .andThen a b => .pair Expr.andThen (update a) (update b)
  | .orElse a b => .pair Expr.orElse (update a) (update b)
  | .loop ks e => .wrap (Expr.loop ks) (update e)
  | .whileDo c e => .pair Expr.whileDo (update c) (update e)
  | .forIn n count e => .pair (Expr.forIn n) (update count) (update e)
  | .exitLoop e => .wrap Expr.exitLoop (update e)
  | .builder n init e => .pair (Expr.builder n) (update init) (update e)
  | .apply op fs args => .wrap (Expr.apply op fs) (updates args)
  | .invoke id args => .wrap (Expr.invoke id) (updates args)
  | .meter fees e => .wrap (Expr.meter fees) (update e)
termination_by structural e => e

private def updates : (es : List Expr) → Edit es (rewriteList es)
  | [] => .same rfl
  | e::es => .pair List.cons (update e) (updates es)
termination_by structural es => es
end

private def shared (e : Expr) := (update e).value

@[csimp] private theorem rewrite_shared : rewrite = shared :=
  funext fun e => (update e).correct.symm

def function (f : Func) : Func := {f with body := rewrite f.body}

def functions (fs : List Func) : List Func := fs.map function

def document (d : Document) : Document :=
  {d with functions := functions d.functions, body := rewrite d.body}

theorem lookup (fs : List Func) (n : Nat) :
    (functions fs).find? (·.name == n) = (fs.find? (·.name == n)).map function := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change List.find? _ (function f::functions fs) = _
    simp only [List.find?_cons,ih]
    rw [show (function f).name = f.name from rfl]
    cases f.name == n <;> rfl

private def atState (s : State) (x : Locals) (a : List Kont) (c : Control) : Machine :=
  ⟨s,c,x,a⟩

/-- A while loop introduces a branch at run time. That generated branch
    can still have a unit body and needs no negation of its own. -/
private def testBody (c body : Expr) : Expr := .branch c body (.exitLoop (.literal .unit))

private inductive Mode : Iteration → Iteration → Prop where
  | again (e) : Mode (.repeatBody e) (.repeatBody (rewrite e))
  | test (c body) : Mode (.repeatBody (testBody c body))
      (.repeatBody (testBody (rewrite c) (rewrite body)))
  | range (n i limit e) : Mode (.range n i limit e) (.range n i limit (rewrite e))

private inductive Stage : Control → Control → Prop where
  | start (e) : Stage (.start e) (.start (rewrite e))
  | eval (e) : Stage (.eval e) (.eval (rewrite e))
  | test (c body) : Stage (.eval (testBody c body)) (.eval (testBody (rewrite c) (rewrite body)))
  | values (vs) : Stage (.values vs) (.values vs)
  | args (t vs es) : Stage (.args t vs es) (.args t vs (rewriteList es))
  | run {i j} : Mode i j → Stage (.runLoop i) (.runLoop j)
  | transfer (out) : Stage (.transfer out) (.transfer out)
  | child (name) : Stage (.child name) (.child name)

/-- The compared values may each require many machine steps. Their
    evaluation uses the ordinary relation and a paired collector.
    Only the final pure operation yields different boolean values. -/
private inductive Comparing (op alt : String) : Control → Control → Prop where
  | eval (l r) : Comparing op alt (.eval (.apply op [] [l,r]))
      (.eval (.apply alt [] [rewrite l,rewrite r]))
  | start (l r) : Comparing op alt (.args (.prim op []) [] [l,r])
      (.args (.prim alt []) [] [rewrite l,rewrite r])
  | second (v r) : Comparing op alt (.args (.prim op []) [v] [r])
      (.args (.prim alt []) [v] [rewrite r])
  | finish (u v) : Comparing op alt (.args (.prim op []) [v,u] [])
      (.args (.prim alt []) [v,u] [])
  | values (flag) : Comparing op alt (.values [.boolean flag]) (.values [.boolean (!flag)])
  | transfer (out) : Comparing op alt (.transfer out) (.transfer out)

private abbrev negate := Target.prim "!" []

/-- The extra collector remains above the swapped branches for the
    entire evaluation of the condition, including every nested call. -/
private inductive Stack : List Kont → List Kont → Prop where
  | nil : Stack [] []
  | bind {a b} (ns e) : Stack a b → Stack (.bind ns e::a) (.bind ns (rewrite e)::b)
  | assign {a b} (n) : Stack a b → Stack (.assign n::a) (.assign n::b)
  | pop {a b} (n) : Stack a b → Stack (.pop n::a) (.pop n::b)
  | setBuffer {a b} : Stack a b → Stack (.setBuffer::a) (.setBuffer::b)
  | next {a b} (e) : Stack a b → Stack (.next e::a) (.next (rewrite e)::b)
  | choose {a b} (u v) : Stack a b → Stack (.choose u v::a) (.choose (rewrite u) (rewrite v)::b)
  | swapped {a b} (u v) : Stack a b → Stack (.choose u v::a)
      (.collect negate [] [] :: .choose (rewrite v) (rewrite u)::b)
  | collect {a b} (t vs es) : Stack a b → Stack (.collect t vs es::a) (.collect t vs (rewriteList es)::b)
  | restore {a b} (x) : Stack a b → Stack (.restore x::a) (.restore x::b)
  | boundary {a b i j} : Mode i j → Stack a b → Stack (.boundary i::a) (.boundary j::b)
  | leave {a b} : Stack a b → Stack (.leave::a) (.leave::b)
  | range {a b} (n e) : Stack a b → Stack (.range n e::a) (.range n (rewrite e)::b)
  | build {a b} (n e) : Stack a b → Stack (.build n e::a) (.build n (rewrite e)::b)
  | freeze {a b} (n) : Stack a b → Stack (.freeze n::a) (.freeze n::b)
  | first {a b op alt} (yes no r) : inverseName? op = some alt → Stack a b →
      Stack (.collect (.prim op []) [] [r] :: .choose yes no :: a)
        (.collect (.prim alt []) [] [rewrite r] :: .choose (rewrite no) (rewrite yes) :: b)
  | second {a b op alt} (yes no v) : inverseName? op = some alt → Stack a b →
      Stack (.collect (.prim op []) [v] [] :: .choose yes no :: a)
        (.collect (.prim alt []) [v] [] :: .choose (rewrite no) (rewrite yes) :: b)

private inductive Related : Machine → Machine → Prop where
  | same {s x a b c e} : Stack a b → Stage c e →
      Related (atState s x a c) (atState s x b e)
  | compared {s x a b c e op alt} (yes no) : Stack a b → inverseName? op = some alt →
      Comparing op alt c e →
      Related (atState s x (.choose yes no::a) c)
        (atState s x (.choose (rewrite no) (rewrite yes)::b) e)

private def Follows (d : Document) (old : Transition) (y : Machine) : Prop :=
  ∀ z es, old = some (z,es) → ∃ w, Segment (language (document d)) y es w ∧ Related z w

private def Pair (left right : Transition) : Prop :=
  ∀ z es, left = some (z,es) → ∃ w, right = some (w,es) ∧ Related z w

private theorem Pair.empty {right} : Pair none right := by intro z es eq; contradiction

private theorem Pair.same {s x a b c e es} (stack : Stack a b) (stage : Stage c e) :
    Pair (some (atState s x a c,es)) (some (atState s x b e,es)) := by
  intro z events eq
  cases eq
  exact ⟨_,rfl,.same stack stage⟩

private theorem Pair.compared {s x a b c e op alt es} (yes no) (stack : Stack a b)
    (found : inverseName? op = some alt) (stage : Comparing op alt c e) :
    Pair (some (atState s x (.choose yes no::a) c,es))
      (some (atState s x (.choose (rewrite no) (rewrite yes)::b) e,es)) := by
  intro z events eq
  cases eq
  exact ⟨_,rfl,.compared yes no stack found stage⟩

variable {d : Document} {s : State} {x : Locals} {a b : List Kont} {c e : Control}

private theorem step {t es} (live : s.isDone = false)
    (eq : transition d (atState s x a c) = some (t,es)) :
    (language d).step (atState s x a c) = some (t,es) := by
  change Document.step _ _ = _
  simpa only [Document.step,show (atState s x a c).done = false from live,
    Bool.false_eq_true,ite_false] using eq

private theorem Follows.one {old} (live : s.isDone = false)
    (paired : Pair old (transition (document d) (atState s x b e))) :
    Follows d old (atState s x b e) := by
  intro z es hit
  obtain ⟨w,next,rest⟩ := paired z es hit
  exact ⟨w,⟨0,Steps.one (step live next)⟩,rest⟩

private theorem Follows.before {old y} (live : s.isDone = false)
    (first : transition (document d) (atState s x b e) = some (y,[]))
    (tail : Follows d old y) : Follows d old (atState s x b e) := by
  intro z es hit
  obtain ⟨w,⟨n,path⟩,rest⟩ := tail z es hit
  exact ⟨w,⟨n+1,Steps.cons (step live first) path⟩,rest⟩

open private applyTarget beginExpr deliver transfer replaceLocal Machine.push Machine.resume silent
  from EvmLang.Machine

private theorem effects (stack : Stack a b) (name : String)
    (reply : Option (State × List Scalar × List Event)) :
    Pair (afterNative (atState s x a c) name reply) (afterNative (atState s x b e) name reply) := by
  rcases reply with _|⟨t,vs,es⟩
  · exact Pair.empty
  by_cases top : t.callStack.isEmpty = true
  · simp only [afterNative,Option.bind_eq_bind,Option.bind,top,ite_true]
    exact Pair.same stack (.values vs)
  · simp only [afterNative,Option.bind_eq_bind,Option.bind,top,Bool.false_eq_true,ite_false]
    exact Pair.same stack (.child name)

private theorem target (d : Document) (stack : Stack a b) (t : Target) (vs : List Scalar) :
    Pair (applyTarget d (atState s x a c) t vs)
      (applyTarget (document d) (atState s x b e) t vs) := by
  cases t with
  | tuple => exact Pair.same stack (.values vs)
  | prim name fs =>
    simp only [applyTarget]
    cases ty : pureTypes name fs with
    | none =>
      cases free : fs.isEmpty
      · exact Pair.empty
      · exact effects stack name (native name vs s)
    | some _ =>
      cases vals : pureValues name fs vs with
      | none => exact Pair.empty
      | some out => exact Pair.same stack (.values out)
  | fn n =>
    simp only [applyTarget,document,lookup]
    cases found : d.functions.find? (·.name == n) with
    | none => exact Pair.empty
    | some f =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind]
      rw [show (function f).params = f.params from rfl]
      cases ok : f.params.length == vs.length
      · exact Pair.empty
      · exact Pair.same (.restore x stack) (.eval f.body)

private theorem initial (d : Document) (body : Expr) (stack : Stack a b) :
    Pair (transition d (atState s x a (.start body)))
      (transition (document d) (atState s x b (.start (rewrite body)))) := by
  cases active : precompileActive s with
  | false =>
    simp only [transition,atState,active,Bool.false_eq_true,ite_false]
    exact Pair.same stack (.eval body)
  | true =>
    simp only [transition,atState,active,ite_true]
    rcases resp : dispatchPrecompile s with _|⟨t,es⟩
    · exact Pair.empty
    · exact Pair.same stack (.values [])

private theorem meter (d : Document) (fees : List Fee) (body : Expr) (stack : Stack a b) :
    Pair (transition d (atState s x a (.eval (.meter fees body))))
      (transition (document d) (atState s x b (.eval (.meter fees (rewrite body))))) := by
  cases fees with
  | nil => exact Pair.same stack (.eval body)
  | cons price tail =>
    simp only [transition,beginExpr,atState]
    cases result : charge x s price with
    | none => exact Pair.empty
    | some t => exact Pair.same stack (.eval (.meter tail body))

private abbrev Move (d : Document) (s : State) (x : Locals) (a b : List Kont) (c e : Control) :=
  Follows d (transition d (atState s x a c)) (atState s x b e)

private theorem negated (live : s.isDone = false) (stack : Stack a b) (cond yes no : Expr) :
    Move d s x a b (.eval (.branch cond yes no))
      (.eval (.branch (.apply "!" [] [rewrite cond]) (rewrite no) (rewrite yes))) := by
  let ks := Kont.choose (rewrite no) (rewrite yes) :: b
  refine Follows.before (y := atState s x ks (.eval (.apply "!" [] [rewrite cond]))) live rfl ?_
  refine Follows.before (y := atState s x ks (.args negate [] [rewrite cond])) live rfl ?_
  exact Follows.one live (Pair.same (.swapped yes no stack) (.eval cond))

private theorem flipped (live : s.isDone = false) (stack : Stack a b) (cond yes no : Expr) :
    Move d s x a b (.eval (.branch cond yes no))
      (.eval (.branch (reverseTest (rewrite cond)) (rewrite no) (rewrite yes))) := by
  unfold reverseTest
  cases hit : inverseTest? (rewrite cond) with
  | none => exact negated live stack cond yes no
  | some test =>
    obtain ⟨op,alt,l,r,found,rfl,rfl⟩ := original hit
    exact Follows.one live (Pair.compared yes no stack found (.eval l r))

private theorem evaluation (live : s.isDone = false) (stack : Stack a b) (expr : Expr) :
    Move d s x a b (.eval expr) (.eval (rewrite expr)) := by
  cases expr with
  | literal v => exact Follows.one live (Pair.same stack (.values [v]))
  | var n =>
    apply Follows.one live
    simp only [rewrite,transition,atState,beginExpr]
    cases x.lookup n with
    | none => exact Pair.empty
    | some v => exact Pair.same stack (.values [v])
  | buffer => exact Follows.one live (Pair.same stack (.values [.bytes s.memory.data.toList]))
  | setBuffer v => exact Follows.one live (Pair.same (.setBuffer stack) (.eval v))
  | bind _ ns v body => exact Follows.one live (Pair.same (.bind ns body stack) (.eval v))
  | assign n v => exact Follows.one live (Pair.same (.assign n stack) (.eval v))
  | seq u v => exact Follows.one live (Pair.same (.next v stack) (.eval u))
  | tuple items => exact Follows.one live (Pair.same stack (.args .tuple [] items))
  | branch cond yes no =>
    rw [rewrite]
    split
    · exact flipped live stack cond yes no
    · exact Follows.one live (Pair.same (.choose yes no stack) (.eval cond))
  | andThen u v =>
    exact Follows.one live (Pair.same (.choose v (.literal (.boolean false)) stack) (.eval u))
  | orElse u v =>
    exact Follows.one live (Pair.same (.choose (.literal (.boolean true)) v stack) (.eval u))
  | loop _ body => exact Follows.one live (Pair.same stack (.run (.again body)))
  | whileDo cond body => exact Follows.one live (Pair.same stack (.run (.test cond body)))
  | forIn n count body => exact Follows.one live (Pair.same (.range n body stack) (.eval count))
  | exitLoop v => exact Follows.one live (Pair.same (.leave stack) (.eval v))
  | nextIter => exact Follows.one live (Pair.same stack (.transfer none))
  | builder n init body => exact Follows.one live (Pair.same (.build n body stack) (.eval init))
  | invoke n args => exact Follows.one live (Pair.same stack (.args (.fn n) [] args))
  | apply name fs args => exact Follows.one live (Pair.same stack (.args (.prim name fs) [] args))
  | meter fees body => exact Follows.one live (meter d fees body stack)

/-- The original condition has already returned. No operand is evaluated
    a second time. The extra steps only collect and negate that boolean. -/
private theorem negateResult (live : s.isDone = false) (stack : Stack a b)
    (yes no : Expr) (flag : Bool) :
    Move d s x (.choose yes no::a) (.collect negate [] [] :: .choose (rewrite no) (rewrite yes)::b)
      (.values [.boolean flag]) (.values [.boolean flag]) := by
  let ks := Kont.choose (rewrite no) (rewrite yes) :: b
  refine Follows.before (y := atState s x ks (.args negate [.boolean flag] [])) live rfl ?_
  refine Follows.before (y := atState s x ks (.values [.boolean (!flag)])) live rfl ?_
  cases flag
  · exact Follows.one live (Pair.same stack (.eval no))
  · exact Follows.one live (Pair.same stack (.eval yes))

private theorem run (d : Document) {i j} (stack : Stack a b) (mode : Mode i j) :
    Pair (transition d (atState s x a (.runLoop i)))
      (transition (document d) (atState s x b (.runLoop j))) := by
  cases mode with
  | again body => exact Pair.same (.boundary (.again body) stack) (.eval body)
  | test cond body => exact Pair.same (.boundary (.test cond body) stack) (.test cond body)
  | range n k limit body =>
    simp only [transition,atState]
    split
    · exact Pair.same (.pop 1 (.boundary (.range n (k+1) limit body) stack)) (.eval body)
    · exact Pair.same stack (.values [.unit])

/-- Continue and break unwind both added continuations. No collector
    has an argument to evaluate while the machine is unwinding. -/
private theorem unwind (live : s.isDone = false) (stack : Stack a b) (out) :
    Move d s x a b (.transfer out) (.transfer out) := by
  cases stack with
  | nil | restore _ _ => exact Follows.one live Pair.empty
  | boundary mode stack =>
    cases out with
    | none => exact Follows.one live (Pair.same stack (.run mode))
    | some vs => exact Follows.one live (Pair.same stack (.values vs))
  | first yes no _ found stack | second yes no _ found stack =>
    exact Follows.one live (Pair.compared yes no stack found (.transfer out))
  | @swapped a b yes no stack =>
    refine Follows.before (y := atState s x (.choose (rewrite no) (rewrite yes)::b)
      (.transfer out)) live rfl ?_
    exact Follows.one live (Pair.same stack (.transfer out))
  | bind _ _ stack | assign _ stack | pop _ stack | setBuffer stack | next _ stack
  | choose _ _ stack | collect _ _ _ stack | leave stack | range _ _ stack
  | build _ _ stack | freeze _ stack =>
    exact Follows.one live (Pair.same stack (.transfer out))

private theorem deliverBind (d : Document) (stack : Stack a b) (ns body vs) :
    Pair (transition d (atState s x (.bind ns body::a) (.values vs)))
      (transition (document d) (atState s x (.bind ns (rewrite body)::b) (.values vs))) := by
  simp only [transition,atState,deliver,guard]
  split
  · exact Pair.same (.pop _ stack) (.eval body)
  · split
    · exact Pair.same (.pop _ stack) (.eval body)
    · exact Pair.empty

private theorem delivered (live : s.isDone = false) (stack : Stack a b) (vs) :
    Move d s x a b (.values vs) (.values vs) := by
  cases stack with
  | nil => exact Follows.one live Pair.empty
  | bind ns body stack => exact Follows.one live (deliverBind d stack ns body vs)
  | assign n stack =>
    apply Follows.one live
    rcases vs with _|⟨v,_|tail⟩
    · exact Pair.empty
    · simp only [transition,atState,deliver]
      cases replaceLocal n v x with
      | none => exact Pair.empty
      | some _ => exact Pair.same stack (.values [.unit])
    · exact Pair.empty
  | pop _ stack | restore _ stack => exact Follows.one live (Pair.same stack (.values vs))
  | setBuffer stack =>
    apply Follows.one live
    rcases vs with _|⟨v,_|tail⟩
    · exact Pair.empty
    · cases v <;> first | exact Pair.empty | exact Pair.same stack (.values [.unit])
    · cases v <;> exact Pair.empty
  | next body stack => exact Follows.one live (Pair.same stack (.eval body))
  | choose yes no stack =>
    apply Follows.one live
    rcases vs with _|⟨v,_|tail⟩
    · exact Pair.empty
    · cases v <;> try exact Pair.empty
      case boolean flag =>
        cases flag
        · exact Pair.same stack (.eval no)
        · exact Pair.same stack (.eval yes)
    · cases v <;> exact Pair.empty
  | swapped yes no stack =>
    rcases vs with _|⟨v,_|tail⟩
    · exact Follows.one live Pair.empty
    · cases v <;> try exact Follows.one live Pair.empty
      case boolean flag => exact negateResult live stack yes no flag
    · cases v <;> exact Follows.one live Pair.empty
  | first yes no arg found stack =>
    rcases vs with _|⟨v,_|tail⟩
    · exact Follows.one live Pair.empty
    · exact Follows.one live (Pair.compared yes no stack found (.second v arg))
    · exact Follows.one live Pair.empty
  | second yes no left found stack =>
    rcases vs with _|⟨v,_|tail⟩
    · exact Follows.one live Pair.empty
    · exact Follows.one live (Pair.compared yes no stack found (.finish left v))
    · exact Follows.one live Pair.empty
  | collect t rev rest stack =>
    rcases vs with _|⟨v,_|tail⟩
    · exact Follows.one live Pair.empty
    · exact Follows.one live (Pair.same stack (.args t (v::rev) rest))
    · exact Follows.one live Pair.empty
  | boundary mode stack => exact Follows.one live (Pair.same stack (.run mode))
  | leave stack => exact Follows.one live (Pair.same stack (.transfer (some vs)))
  | range n body stack =>
    apply Follows.one live
    rcases vs with _|⟨v,_|tail⟩
    · exact Pair.empty
    · simp only [transition,atState,deliver]
      cases v.numeric with
      | none => exact Pair.empty
      | some bound => exact Pair.same stack (.run (.range n 0 bound.toNat body))
    · exact Pair.empty
  | build n body stack =>
    apply Follows.one live
    rcases vs with _|⟨v,_|tail⟩
    · exact Pair.empty
    · cases v <;> first | exact Pair.empty | exact Pair.same (.freeze n stack) (.eval body)
    · cases v <;> exact Pair.empty
  | freeze n stack =>
    apply Follows.one live
    rcases x with _|⟨⟨m,v⟩,tail⟩
    · exact Pair.empty
    · cases v <;> try exact Pair.empty
      case bytes data =>
        simp only [transition,atState,deliver,guard]
        split
        · exact Pair.same stack (.values [.bytes data])
        · exact Pair.empty

private theorem advance (live : s.isDone = false) (stack : Stack a b) (stage : Stage c e) :
    Move d s x a b c e := by
  cases stage with
  | start body => exact Follows.one live (initial d body stack)
  | eval expr => exact evaluation live stack expr
  | test cond body =>
    exact Follows.one live (Pair.same (.choose body (.exitLoop (.literal .unit)) stack) (.eval cond))
  | values vs => exact delivered live stack vs
  | args t vs es =>
    cases es with
    | nil =>
      apply Follows.one live
      exact target (c := .args t vs []) (e := .args t vs []) d stack t vs.reverse
    | cons arg rest => exact Follows.one live (Pair.same (.collect t vs rest stack) (.eval arg))
  | run mode => exact Follows.one live (run d stack mode)
  | transfer out => exact unwind live stack out
  | child name =>
    apply Follows.one live
    exact effects (c := .child name) (e := .child name) stack name (nested name s)

private theorem compareStep {op alt} (live : s.isDone = false) (yes no : Expr)
    (stack : Stack a b) (found : inverseName? op = some alt) (stage : Comparing op alt c e) :
    Move d s x (.choose yes no::a) (.choose (rewrite no) (rewrite yes)::b) c e := by
  cases stage with
  | eval l r => exact Follows.one live (Pair.compared yes no stack found (.start l r))
  | start l r => exact Follows.one live (Pair.same (.first yes no r found stack) (.eval l))
  | second v r => exact Follows.one live (Pair.same (.second yes no v found stack) (.eval r))
  | finish u v =>
    obtain ⟨_,left,right⟩ := signatures found
    apply Follows.one live
    simp only [transition,atState,applyTarget,left,right,show [v,u].reverse = [u,v] from rfl]
    cases read : pureValues op [] [u,v] with
    | none => exact Pair.empty
    | some vs =>
      obtain ⟨flag,rfl,other⟩ := result found read
      rw [other]
      exact Pair.compared yes no stack found (.values flag)
  | values flag =>
    cases flag
    · exact Follows.one live (Pair.same stack (.eval no))
    · exact Follows.one live (Pair.same stack (.eval yes))
  | transfer out => exact Follows.one live (Pair.same stack (.transfer out))

private theorem relatedStep {r t} (pair : Related r t) (live : r.done = false) :
    Follows d (transition d r) t := by
  cases pair with
  | same stack stage => exact advance live stack stage
  | compared yes no stack found stage => exact compareStep live yes no stack found stage

/-- Every source transition has a nonempty image with identical events.
    The relation preserves the complete underlying EVM state, even while
    a callee is active or when a fee ends execution. -/
private theorem simulation (d : Document) :
    Simplify.Simulation (language d) (language (document d)) (fun _ => Related) where
  finished := by
    intro k r t pair
    cases pair <;> rfl
  advance := by
    intro k r t u es pair first
    change d.step r = some (u,es) at first
    by_cases live : r.done = false
    · simp only [Document.step,live,Bool.false_eq_true,ite_false] at first
      obtain ⟨w,⟨n,path⟩,next⟩ := relatedStep (d := d) pair live u es first
      exact ⟨0,w,n+1,path,next,by omega⟩
    · rw [Document.halted ((Bool.not_eq_false ..).mp live)] at first
      contradiction

/-- Postcompose the original certificate without any hypothesis about
    the shape of calls, fees, loops or the source invocation. -/
def preserve {src d} (original : Certificate src d) : Certificate src (document d) :=
  Simplify.transport original (simulation d) fun _ => ⟨0,.same .nil (.start d.body)⟩

def publish (e : Evidence) : Evidence :=
  ⟨e.source,document e.document,preserve e.proof⟩

end Decompiler.High.FlipGuard
