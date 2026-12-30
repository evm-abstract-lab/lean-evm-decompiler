import Decompiler.High.Outline.Invoke
import Decompiler.High.Simplify.Rewrite
import Decompiler.High.Track.ReadTest

/-!
Share a pure local calculation and the test which consumes it. Both
price lists stay on the first caller argument, in their original order.
Only the predicate moves to a declaration. Both arms and the continuation
remain in the caller and are checked in the scope without the private word.
-/
namespace Decompiler.High.Outline.GuardRead
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Track.Choice.ReadTest (Agree paid prices)

open private Decompiler.High.Simplify.revertsWithCall from Decompiler.High.Simplify.Rewrite
local notation "E" => EvmLang.High.Expr

/-- A shared test followed by a helper-built revert can use the same
    short-circuit form as an unshared test. The next statement consumes
    the successful Boolean, so it cannot replace a returned value. -/
structure Check (yes no l r : E) where
  term : E → E
  frame : Kont
  valid : StatementChoice yes no l r frame
  start : ∀ (d : Document) (s : State) (x : Locals) (ks : List Kont) (c : E),
    transition d (machine s x ks (.eval (term c))) = some (machine s x (frame::ks) (.eval c),[])

def check (yes no l r : E) : Check yes no l r :=
  match yes,no with
  | .literal .unit,_ =>
    if Decompiler.High.Simplify.revertsWithCall r then ⟨(.orElse · r),.choose (.literal (.boolean true)) r,.orElse,fun _ _ _ _ _ => rfl⟩
    else ⟨(.branch · l r),.choose l r,.both,fun _ _ _ _ _ => rfl⟩
  | _,.literal .unit =>
    if Decompiler.High.Simplify.revertsWithCall l then ⟨(.andThen · l),.choose l (.literal (.boolean false)),.andThen,fun _ _ _ _ _ => rfl⟩
    else ⟨(.branch · l r),.choose l r,.both,fun _ _ _ _ _ => rfl⟩
  | _,_ => ⟨(.branch · l r),.choose l r,.both,fun _ _ _ _ _ => rfl⟩

structure Site where
  slot : Nat
  load : List Fee
  value : EvmLang.High.Expr
  gate : List Fee
  test : EvmLang.High.Expr

namespace Site
variable (p : Site)

def source (yes no u : EvmLang.High.Expr) :=
  EvmLang.High.Expr.bind false [some p.slot] (.meter p.load p.value)
    (.seq (.meter p.gate (.branch p.test yes no)) u)

def next (q : Scope) := ScopeAfter q [p.slot] []

def invoke (id : Nat) (ns : List Nat) :=
  EvmLang.High.Expr.invoke id (.meter p.load (.meter p.gate .buffer)::ns.map EvmLang.High.Expr.var)

def use (id : Nat) (ns : List Nat) (yes no l r v : E) :=
  EvmLang.High.Expr.seq ((check yes no l r).term (p.invoke id ns)) v

private def wait (yes no l r v : E) (ks : List Kont) := (check yes no l r).frame::.next v::ks

end Site

structure Lowered (p : Site) (ns : List Nat) where
  value : Value (initial ns) p.value
  test : Value ((initial ns).save p.slot) p.test

def lower (p : Site) (ns : List Nat) : Option (Lowered p ns) := do
  let value ← liftValue (initial ns) p.value
  let test ← liftValue ((initial ns).save p.slot) p.test
  return ⟨value,test⟩

variable {p : Site} {ns : List Nat} {q : Scope} {x y z : Locals}
  {d d' : Document} {s : State} {a b : List Kont} {id : Nat}
  {yes no yes' no' u v : EvmLang.High.Expr}

private theorem bound (ok : q.agree x y) (n : Nat) (w : Scalar) :
    Agree q (some n) ((n,w)::x) y := by
  refine ⟨x,?_,ok⟩
  intro i
  by_cases h : i = n
  · subst i; simp [Scope.hide,Scope.visible,Scope.tracks]
  · simp [Scope.hide,Scope.visible,Scope.tracks,List.lookup,Ne.symm h,beq_eq_false_iff_ne.mpr h]

private theorem discardSlot (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (p : Site) (w : Scalar) :
    Extension q (p.next q) [(p.slot,w)] [] :=
  restored (Scope.tracks_table active) clean rfl (by simp) (by simp) (by simp)

private def resume (q : Scope) (p : Site) (x y : Locals) (a b : List Kont)
    (yes no u yes' no' v : EvmLang.High.Expr) :=
  Resume q (p.next q) x y a b (.tuple [yes,no,u]) (.tuple [yes',no',v])

namespace Lowered
variable (c : Lowered p ns)

def body := EvmLang.High.Expr.bind false [some (initial ns).next] c.value.term c.test.term

def declaration (id : Nat) : Func :=
  ⟨id,(Parameters.buffered ns).signature,[.boolean],c.body⟩

private theorem replayRead (live : s.isDone = false)
    (same : Matches (initial ns) x z s.memory) {w : Scalar}
    (hit : readTerm (some (contents s.memory)) x p.value = some w) :
    Silent d (machine s z a (.eval c.body))
      (machine s (((initial ns).next,w)::z) (.pop 1::a) (.eval c.test.term)) := by
  let ks := Kont.bind [some (initial ns).next] c.test.term::a
  have step : d.step (machine s z a (.eval c.body)) =
      some (machine s z ks (.eval c.value.term),[]) := by rw [step_live live]; rfl
  have run := evaluate (d := d) z ks live _ c.value.pure
  rw [← c.value.equal same.lookup same.buffer,hit] at run
  exact (Silent.one step).then ((Silent.then run (.one (letStep live w))))

private theorem compare (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (live : s.isDone = false) (same : Matches (initial ns) x z s.memory) {w : Scalar}
    (hit : readTerm (some (contents s.memory)) x p.value = some w) :
    Pair d d' (resume q p x y a b yes no u yes' no' v)
      (machine s ((p.slot,w)::x) (.next u::.pop 1::a) (.eval (.branch p.test yes no)))
      (machine s z (.restore y::Site.wait yes no yes' no' v b) (.eval c.body)) := by
  let ks := Kont.choose yes no::.next u::.pop 1::a
  have step : d.step (machine s ((p.slot,w)::x) (.next u::.pop 1::a) (.eval (.branch p.test yes no))) =
      some (machine s ((p.slot,w)::x) ks (.eval p.test),[]) := by rw [step_live live]; rfl
  apply before (.one step) (c.replayRead live same hit)
  apply Outline.value (m := s.memory) live (same.save p.slot w) c.test
  intro result
  exact ⟨_,_,⟨0,.nil _⟩,returnFrom live [result] 1,live,live,
    .success (.statement (discardSlot active clean p w) rfl rfl (check yes no yes' no').valid)⟩

private theorem afterLoad (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (live : s.isDone = false) (ok : q.agree x y)
    (visible : ∀ j ∈ ns, q.visible j = true) (costs : p.gate.all (paid q (some p.slot)) = true)
    (found : d'.functions.find? (·.name == id) = some (c.declaration id)) :
    Pair d d' (resume q p x y a b yes no u yes' no' v)
      (machine s x (.bind [some p.slot] (.seq (.meter p.gate (.branch p.test yes no)) u)::a) (.eval p.value))
      (machine s y (gather id ns (Site.wait yes no yes' no' v b)) (.eval (.meter p.gate .buffer))) := by
  let rest := EvmLang.High.Expr.seq (.meter p.gate (.branch p.test yes no)) u
  let ks := Kont.bind [some p.slot] rest::a
  have run := evaluateWith (d := d) true x ks live _ c.value.source
  cases hit : readTerm (image s true) x p.value with
  | none =>
    rw [hit] at run
    obtain ⟨t,path,awake,bad⟩ := run
    exact before path ⟨0,.nil _⟩ (stuck awake live bad)
  | some w =>
    rw [hit] at run
    let stack := Kont.next u::.pop 1::a
    have step : d.step (machine s ((p.slot,w)::x) (.pop 1::a) (.eval rest)) =
        some (machine s ((p.slot,w)::x) stack (.eval (.meter p.gate (.branch p.test yes no))),[]) := by
      rw [step_live live]; rfl
    apply before (Silent.then run ((Silent.one (letStep live w)).then (.one step))) ⟨0,.nil _⟩
    apply (prices (bound ok p.slot w) costs).run live
    intro t ready mem
    obtain ⟨args,old,new⟩ := capture active clean ok visible
    have params : (c.declaration id).params.map Prod.fst = 0 :: List.range' 1 ns.length := by
      simp [declaration,Parameters.signature,Parameters.others,List.map_map,Function.comp_def]
    have enter := Outline.invoke (d := d') (b := Site.wait yes no yes' no' v b) ready new params found
    exact before ⟨0,.nil _⟩ enter (c.compare active clean ready (initial_matches _ old) (by rw [mem]; exact hit))

theorem share (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (visible : ∀ j ∈ ns, q.visible j = true)
    (front : p.load.all (paid q none) = true) (costs : p.gate.all (paid q (some p.slot)) = true)
    (found : q.table.find? (·.name == id) = some (c.declaration id))
    (yes no u yes' no' v : EvmLang.High.Expr) :
    Fragment q (p.next q) (p.source yes no u) (p.use id ns yes no yes' no' v)
      (.tuple [yes,no,u]) (.tuple [yes',no',v]) where
  statement := rfl
  runs := by
    intro d d' table s live x y ok a b pre _
    let ks := Site.wait yes no yes' no' v b
    let args := Control.args (.fn id) [] (.meter p.load (.meter p.gate .buffer)::ns.map EvmLang.High.Expr.var)
    have call : d'.step (machine s y ks (.eval (p.invoke id ns))) =
        some (machine s y ks args,[]) := by rw [step_live live]; rfl
    have first : d'.step (machine s y ks args) =
        some (machine s y (gather id ns ks) (.eval (.meter p.load (.meter p.gate .buffer))),[]) := by
      rw [step_live live]; rfl
    have go : Pair d d' (resume q p x y a b yes no u yes' no' v)
        (machine s x (.bind [some p.slot] (.seq (.meter p.gate (.branch p.test yes no)) u)::a)
          (.eval (.meter p.load p.value)))
        (machine s y ks (.eval (p.invoke id ns))) := by
      apply before ⟨0,.nil _⟩ ((Silent.one call).then (.one first))
      apply (prices (q := q) (name := none) ok front).run live
      intro t ready _
      exact c.afterLoad active clean ready ok visible costs (by rw [← table]; exact found)
    have start : d'.step (machine s y (.next v::b) (.eval ((check yes no yes' no').term (p.invoke id ns)))) =
        some (machine s y ks (.eval (p.invoke id ns)),[]) := by
      rw [step_live live]
      exact (check yes no yes' no').start ..
    cases pre with
    | true => exact beginBoth ((step_live live).trans rfl) start go
    | false =>
      apply beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
      exact before ⟨0,.nil _⟩ (.one start) go

end Lowered

private def assemble (p : Site) (id : Nat) (ns : List Nat) (yes no : E) : EvmLang.High.Expr → EvmLang.High.Expr
  | .tuple [l,r,v] => p.use id ns yes no l r v
  | e => e

private theorem tupleShape {out : EvmLang.High.Expr} (code : Code q (.tuple [yes,no,u]) out) :
    ∃ a b v, out = .tuple [a,b,v] := by
  cases code with
  | extract h _ => have bad := h.statement; contradiction
  | tuple args =>
    cases args with | cons x rest =>
    cases rest with | cons y tail =>
    cases tail with | cons z last =>
    cases last
    exact ⟨_,_,_,rfl⟩

def replace? (q : Scope) (id : Nat) (ns : List Nat) :
    (e : EvmLang.High.Expr) → Option (Simplify.Step q e)
  | .bind false [some n] (.meter fs value) (.seq (.meter gs (.branch c yes no)) u) => do
    let p : Site := ⟨n,fs,value,gs,c⟩
    let t ← lower p ns
    if ok : q.table ≠ [] ∧ q.subst.isEmpty = true ∧ (∀ j ∈ ns, q.visible j = true) ∧
        fs.all (paid q none) = true ∧ gs.all (paid q (some n)) = true ∧
        q.table.find? (·.name == id) = some (t.declaration id) then
      return ⟨.tuple [yes,no,u],p.next q,2,assemble p id ns yes no,by
        intro out code
        obtain ⟨active,clean,visible,front,costs,found⟩ := ok
        obtain ⟨a,b,v,rfl⟩ := tupleShape code
        exact .extract (t.share active clean visible front costs found yes no u a b v) code⟩
    else none
  | _ => none

end Decompiler.High.Outline.GuardRead
