import Batteries.Tactic.OpenPrivate
import Decompiler.High.Outline.Forwarded

/-!
Fold an immediately tested EXTCODESIZE into its empty-revert guard.
The first comparison operand still runs the native operation once. The
second pays the old guard fees before producing the zero for comparison.
-/
namespace Decompiler.High.Outline.AccountCheck
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

open private Forwarded.Schedule Forwarded.Schedule.nil Forwarded.Schedule.cons
  Forwarded.fixed Forwarded.runFees from Decompiler.High.Outline.Forwarded

structure Site where
  n : Nat
  arg : Expr
  pre : List Fee
  post : List Fee
  reject : List Fee

private def zero := Expr.literal (.uint 0)
private def pass := Expr.literal .unit
private def fail := Expr.apply "revert" [] [.literal (.bytes [])]
private def size (arg : Expr) := Expr.apply "evm.extcodesize" [] [arg]
private def Site.read (p : Site) := Meters p.pre (size p.arg)
private def Site.check (p : Site) (lhs rhs : Expr) :=
  Expr.branch (.apply "!=" [] [lhs,rhs]) pass (.meter p.reject fail)
private def Site.body (p : Site) (u : Expr) :=
  Expr.seq (.meter p.post (p.check (.var p.n) zero)) u

def Site.source (p : Site) (u : Expr) := Expr.bind false [some p.n] p.read (p.body u)

def Site.replacement (p : Site) (v : Expr) :=
  Expr.seq (p.check p.read (.meter p.post zero)) v

def Site.next (p : Site) (q : Scope) := ScopeAfter q [p.n] []

private def operand (q : Scope) : Expr → Bool
  | .var i => q.retains i
  | .literal (.uint _) => true
  | _ => false

private def fixedFee : Fee → Bool
  | .fixed _ => true
  | _ => false

def Site.safe (p : Site) (q : Scope) : Bool :=
  q.tracks && q.subst.isEmpty && operand q p.arg &&
    p.pre.all q.keepFee && p.post.all fixedFee && p.reject.all fixedFee

/-- The witness keeps the original successor without comparing its subtree. -/
structure Match (e : Expr) where
  site : Site
  tail : Expr
  same : site.source tail = e

def parse? : (e : Expr) → Option (Match e)
  | .bind false [some n] (.meter (f::fs) (.apply "evm.extcodesize" [] [arg]))
      (.seq (.meter post (.branch (.apply "!=" [] [.var k,.literal (.uint z)])
        (.literal .unit) (.meter reject (.apply "revert" [] [.literal (.bytes [])])))) u) =>
    if ok : k = n ∧ z = 0 then
      some ⟨⟨n,arg,f::fs,post,reject⟩,u,by obtain ⟨rfl,rfl⟩ := ok; rfl⟩
    else none
  | .bind false [some n] (.apply "evm.extcodesize" [] [arg])
      (.seq (.meter post (.branch (.apply "!=" [] [.var k,.literal (.uint z)])
        (.literal .unit) (.meter reject (.apply "revert" [] [.literal (.bytes [])])))) u) =>
    if ok : k = n ∧ z = 0 then
      some ⟨⟨n,arg,[],post,reject⟩,u,by obtain ⟨rfl,rfl⟩ := ok; rfl⟩
    else none
  | _ => none

variable {q : Scope} {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
    {resume : Machine → Machine → Prop} {u v : Expr}

private theorem schedule {fs : List Fee} (ok : fs.all fixedFee = true) :
    Forwarded.Schedule x y fs fs := by
  induction fs with
  | nil => exact Forwarded.Schedule.nil
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
    cases f <;> try contradiction
    exact Forwarded.Schedule.cons (Forwarded.fixed _) (ih tail)

private theorem resultStack (s : State) (w : UInt256) :
    (applyOperation .EXTCODESIZE {s with stack := [w]}).callStack = s.callStack := by
  let input := {s with stack := [w]}
  change (applyOperation .EXTCODESIZE input).callStack = _
  unfold applyOperation
  dsimp only
  split
  · simp only [stepF.env,show input.stack = [w] from rfl]
    by_cases paid : Gas.extcodesizeTotal input w ≤ input.gasAvailable
    · rw [dite_eq_left paid]; rfl
    · rw [dite_eq_right paid]
  · rfl

private theorem collected {t : State} {vs es} (top : s.callStack = [])
    (got : collect .EXTCODESIZE s (observeExit s) = some (t,vs,es)) :
    t.callStack = [] ∧ es = observeExit t ∧ (t.isDone = false → ∃ w, vs = [.uint w]) := by
  cases running : s.isRunning with
  | false =>
    have done : s.isDone = true := by simp [State.isDone,State.isHalted,running,top]
    rw [show collect .EXTCODESIZE s (observeExit s) = some (s,[],observeExit s) by
      simp [collect,top,running]] at got
    cases got
    exact ⟨top,rfl,by simp [done]⟩
  | true =>
    simp only [collect,show s.callStack.isEmpty = true by simp [top],running,Bool.true_and,ite_true] at got
    change (do let w ← s.stack.head?
               some ({s with stack := []},[Scalar.uint w],observeExit s)) = _ at got
    cases read : s.stack.head? <;> rw [read] at got <;> cases got
    exact ⟨top,rfl,fun _ => ⟨_,rfl⟩⟩

/-- The native guard rules out nested frames and nonnumeric locals.
    Keep the entire native output state, including account warmth. -/
private theorem nativeResult {t : State} {vs es} (live : s.isDone = false) (arg : Scalar)
    (got : native "evm.extcodesize" [arg] s = some (t,vs,es)) :
    t.callStack = [] ∧ es = observeExit t ∧ (t.isDone = false → ∃ w, vs = [.uint w]) := by
  cases stack : s.callStack with
  | cons frame rest =>
    have bad : native "evm.extcodesize" [arg] s = none := by
      cases s; simp only at stack; subst_vars; rfl
    rw [bad] at got
    contradiction
  | nil =>
    have running : s.halt = .Running := by
      cases h : s.halt <;> simp_all [State.isDone,State.isHalted,State.isRunning]
    have staged : ∃ w : UInt256,
        let r := applyOperation .EXTCODESIZE {s with stack := [w]}
        native "evm.extcodesize" [arg] s = collect .EXTCODESIZE r (observeExit r) := by
      cases s; simp only at stack running; subst_vars
      cases arg <;> try contradiction
      all_goals rename_i w; exact ⟨w,rfl⟩
    obtain ⟨w,h⟩ := staged
    rw [h] at got
    exact collected ((resultStack s w).trans stack) got

private theorem argument (active : q.tracks = true) (clean : q.subst.isEmpty = true)
    (agree : q.agree x y) (ok : operand q u = true) :
    ∃ limit w, simple limit u = true ∧ compute x u = some w ∧ compute y u = some w := by
  unfold operand at ok
  split at ok <;> try contradiction
  · rename_i i
    obtain ⟨w,l,r⟩ := captured active clean agree (Bool.and_eq_true _ _ |>.mp ok).1
    exact ⟨i+1,w,decide_eq_true (Nat.lt_succ_self i),l,r⟩
  · exact ⟨0,_,rfl,rfl,rfl⟩

private theorem prepare {limit : Nat} {arg : Scalar} (live : s.isDone = false)
    (name : String) (ok : simple limit u = true) (read : compute x u = some arg) :
    Silent d (machine s x a (.eval (.apply name [] [u])))
      (machine s x a (.args (.prim name []) [arg] [])) := by
  let t := Target.prim name []
  have start : d.step (machine s x a (.eval (.apply name [] [u]))) =
      some (machine s x a (.args t [] [u]),[]) := by rw [step_live live]; rfl
  have path := evaluateList (d := d) (limit := limit) false x a live t [] [u]
    (by simp [admissibleList,ok])
  have found : readTerms (image s false) x [u] = some [arg] := by
    change readTerms none x [u] = _
    unfold compute at read
    rw [readTerms,read]
    rfl
  rw [found] at path
  exact (Silent.one start).then path

private theorem readSize (live : s.isDone = false) (active : q.tracks = true)
    (clean : q.subst.isEmpty = true) (agree : q.agree x y) (ok : operand q u = true)
    (after : ∀ (t : State) (w : UInt256), t.isDone = false → t.callStack = [] →
      Pair d d' resume (machine t x a (.values [.uint w])) (machine t y b (.values [.uint w]))) :
    Pair d d' resume (machine s x a (.eval (size u))) (machine s y b (.eval (size u))) := by
  obtain ⟨_,arg,simple,left,right⟩ := argument active clean agree ok
  apply before (prepare live "evm.extcodesize" simple left) (prepare live "evm.extcodesize" simple right)
  let c := Control.args (.prim "evm.extcodesize" []) [arg] []
  have step (doc env ks) : Document.step doc (machine s env ks c) =
      afterNative (machine s env ks c) "evm.extcodesize" (native "evm.extcodesize" [arg] s) := by
    rw [step_live live]; rfl
  cases hit : native "evm.extcodesize" [arg] s with
  | none =>
    refine stuck live live ?_
    rw [step,hit]; rfl
  | some out =>
    obtain ⟨t,vs,es⟩ := out
    obtain ⟨top,rfl,word⟩ := nativeResult live arg hit
    have go (doc env ks) : Document.step doc (machine s env ks c) =
        some (machine t env ks (.values vs),observeExit t) := by
      rw [step,hit]
      change some (machine t env ks (if t.callStack.isEmpty then .values vs
        else .child "evm.extcodesize"),observeExit t) = _
      rw [top]; rfl
    cases done : t.isDone with
    | true =>
      exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit (go d x a) (go d' y b) done done⟩
    | false =>
      obtain ⟨w,rfl⟩ := word done
      rw [show observeExit t = [] by simp [observeExit,done]] at go
      exact before (.one (go d x a)) (.one (go d' y b)) (after t w done top)

private theorem revertEmpty (live : s.isDone = false) (top : s.callStack = []) :
    Pair d d' resume (machine s x a (.eval fail)) (machine s y b (.eval fail)) := by
  let t := {s with halt := HaltKind.Reverted, hReturn := ⟨([].toArray : Array UInt8)⟩}
  have done : t.isDone = true := by simp [t,State.isDone,State.isHalted,State.isRunning,top]
  have start (doc env ks) : Silent doc (machine s env ks (.eval fail))
      (machine s env ks (.args (.prim "revert" []) [.bytes []] [])) :=
    prepare (limit := 0) (u := .literal (.bytes [])) live "revert" rfl rfl
  have go (doc env ks) : Document.step doc (machine s env ks (.args (.prim "revert" []) [.bytes []] [])) =
      some (machine t env ks (.values []),observeExit t) := by
    rw [step_live live]
    change some (machine t env ks (if s.callStack.isEmpty then .values [] else .child "revert"),
      observeExit t) = _
    rw [top]; rfl
  exact ⟨_,_,start d x a,start d' y b,live,live,.exit (go d x a) (go d' y b) done done⟩

private def ne := Target.prim "!=" []
private def Site.choice (p : Site) := Kont.choose pass (.meter p.reject fail)
private def Site.first (p : Site) := Kont.collect ne [] [.meter p.post zero]
private def second (w : UInt256) := Kont.collect ne [.uint w] []
private def decision (w : UInt256) := Control.values [.boolean (w != 0)]

private theorem sourceTest (p : Site) (w : UInt256) (live : s.isDone = false) :
    Silent d (machine s ((p.n,.uint w)::x) a (.eval (p.check (.var p.n) zero)))
      (machine s ((p.n,.uint w)::x) (p.choice::a) (decision w)) := by
  let env := (p.n,Scalar.uint w)::x
  let test := Expr.apply "!=" [] [.var p.n,zero]
  have start : d.step (machine s env a (.eval (p.check (.var p.n) zero))) =
      some (machine s env (p.choice::a) (.eval test),[]) := by rw [step_live live]; rfl
  have pure : simple (p.n+1) test = true := by
    simp [test,zero,simple,admissible,admissibleList,show unaryOutput "!=" [] = true from rfl]
  have value : compute env test = some (.boolean (w != 0)) := by
    simp only [test,zero,compute,readTerm,readTerms,show env.lookup p.n = some (.uint w) by
      simp [env,List.lookup]]
    rfl
  have run := evaluate (d := d) env (p.choice::a) live test pure
  rw [value] at run
  exact (Silent.one start).then run

private theorem targetTest (w : UInt256) (live : s.isDone = false) :
    Silent d (machine s y (second w::b) (.eval zero)) (machine s y b (decision w)) := by
  have read : d.step (machine s y (second w::b) (.eval zero)) =
      some (machine s y (second w::b) (.values [.uint 0]),[]) := by rw [step_live live]; rfl
  have put : d.step (machine s y (second w::b) (.values [.uint 0])) =
      some (machine s y b (.args ne [.uint 0,.uint w] []),[]) := by rw [step_live live]; rfl
  refine (Silent.one read).then ((Silent.one put).then (.one ?_))
  rw [step_live live]; rfl

private theorem proceed (live : s.isDone = false) :
    Silent d (machine s x (.next u::a) (.eval pass)) (machine s x a (.eval u)) := by
  have unit : d.step (machine s x (.next u::a) (.eval pass)) =
      some (machine s x (.next u::a) (.values [.unit]),[]) := by rw [step_live live]; rfl
  refine (Silent.one unit).then (.one ?_)
  rw [step_live live]; rfl

private theorem choose (p : Site) (w : UInt256) (live : s.isDone = false) (top : s.callStack = [])
    (reject : p.reject.all fixedFee = true)
    (ext : Extension q (p.next q) [(p.n,.uint w)] []) :
    Pair d d' (Resume q (p.next q) x y a b u v)
      (machine s ((p.n,.uint w)::x) (p.choice::.next u::.pop 1::a) (decision w))
      (machine s y (p.choice::.next v::b) (decision w)) := by
  have branch (doc env ks) : Document.step doc (machine s env (p.choice::ks) (decision w)) =
      some (machine s env ks (.eval (if w != 0 then pass else .meter p.reject fail)),[]) := by
    rw [step_live live]; rfl
  apply before (.one (branch d _ _)) (.one (branch d' _ _))
  cases h : w != 0 with
  | true =>
    exact ⟨_,_,proceed live,proceed live,live,live,.success (.nextExpr (.frame ext))⟩
  | false =>
    apply Forwarded.runFees live (schedule reject)
    intro t running _ stack
    exact revertEmpty running (stack.trans top)

/-- Install the size only on the source side. The target has already
    entered the comparison, with precisely the second operand left. -/
private theorem guardSize (p : Site) (w : UInt256) (live : s.isDone = false) (top : s.callStack = [])
    (active : q.tracks = true) (clean : q.subst.isEmpty = true)
    (post : p.post.all fixedFee = true) (reject : p.reject.all fixedFee = true) :
    Pair d d' (Resume q (p.next q) x y a b u v)
      (machine s x (.bind [some p.n] (p.body u)::a) (.values [.uint w]))
      (machine s y (p.first::p.choice::.next v::b) (.values [.uint w])) := by
  let env := (p.n,Scalar.uint w)::x
  let ks := p.choice::Kont.next v::b
  let rhs := Expr.meter p.post zero
  have bind := letStep (d := d) (x := x) (a := a) (n := p.n) (v := p.body u) live (.uint w)
  have seq : d.step (machine s env (.pop 1::a) (.eval (p.body u))) =
      some (machine s env (.next u::.pop 1::a) (.eval (.meter p.post (p.check (.var p.n) zero))),[]) := by
    rw [step_live live]; rfl
  have collect : d'.step (machine s y (p.first::ks) (.values [.uint w])) =
      some (machine s y ks (.args ne [.uint w] [rhs]),[]) := by rw [step_live live]; rfl
  have take : d'.step (machine s y ks (.args ne [.uint w] [rhs])) =
      some (machine s y (second w::ks) (.eval rhs),[]) := by rw [step_live live]; rfl
  apply before ((Silent.one bind).then (.one seq)) ((Silent.one collect).then (.one take))
  apply Forwarded.runFees live (schedule post)
  intro t running _ stack
  apply before (sourceTest p w running) (targetTest w running)
  exact choose p w running (stack.trans top) reject (restored active clean rfl (by simp) (by simp) (by simp))

/-- Compare the two executable trees for either entry used by Simplify.
    A prior contraction can already have pushed the target sequence. -/
theorem Site.share (p : Site) (ok : p.safe q = true) (u v : Expr) :
    Fragment q (p.next q) (p.source u) (p.replacement v) u v where
  statement := rfl
  runs := by
    intro d d' _ s live x y agree a b pre _
    simp only [safe,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨active,clean⟩,arg⟩,bill⟩,post⟩,reject⟩ := ok
    let left := machine s x (.bind [some p.n] (p.body u)::a) (.eval p.read)
    let rhs := Expr.meter p.post zero
    let ks := p.choice::Kont.next v::b
    let test := Expr.apply "!=" [] [p.read,rhs]
    let right := machine s y ks (.eval test)
    have start : d.step (machine s x a (.eval (p.source u))) = some (left,[]) := by
      rw [step_live live]; rfl
    have branch : d'.step (machine s y (.next v::b) (.eval (p.check p.read rhs))) =
        some (right,[]) := by rw [step_live live]; rfl
    have enter : d'.step right = some (machine s y ks (.args ne [] [p.read,rhs]),[]) := by
      unfold right; rw [step_live live]; rfl
    have take : d'.step (machine s y ks (.args ne [] [p.read,rhs])) =
        some (machine s y (p.first::ks) (.eval p.read),[]) := by rw [step_live live]; rfl
    have run : Pair d d' (Resume q (p.next q) x y a b u v) left right := by
      apply before ⟨0,.nil _⟩ ((Silent.one enter).then (.one take))
      apply firstPrices live agree bill
      intro t running
      apply readSize running active clean agree arg
      intro z w alive top
      exact guardSize p w alive top active clean post reject
    cases pre with
    | true => exact beginBoth start branch run
    | false =>
      have seq : d'.step (machine s y b (.eval (p.replacement v))) =
          some (machine s y (.next v::b) (.eval (p.check p.read rhs)),[]) := by rw [step_live live]; rfl
      exact beginBoth start seq (before ⟨0,.nil _⟩ (.one branch) run)

/-- Every site built with these constructors is recognized, with the
    exact successor available for the recursive rewrite. -/
theorem parse?_source (p : Site) (u : Expr) :
    parse? (p.source u) = some ⟨p,u,rfl⟩ := by
  obtain ⟨n,arg,fees,post,reject⟩ := p
  cases fees <;> simp [parse?,Site.source,Site.body,Site.read,Meters,Site.check,size,zero,pass,fail]

theorem Match.share {e : Expr} (m : Match e) (ok : m.site.safe q = true) (v : Expr) :
    Fragment q (m.site.next q) e (m.site.replacement v) m.tail v := by
  obtain ⟨p,u,rfl⟩ := m
  exact p.share ok u v

end Decompiler.High.Outline.AccountCheck
