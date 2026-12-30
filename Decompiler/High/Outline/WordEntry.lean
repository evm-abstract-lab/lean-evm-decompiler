import Decompiler.High.Outline.WordLoop

/-!
The helper samples the buffer before evaluating the three operands.
Both machines still evaluate each operand in the caller's environment.
A failed lookup or partial addition can therefore stop the source before
either loop is entered.
-/
namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

private def operand (q : Scope) : Expr → Bool
  | .var i => q.retains i
  | .literal (.uint _) => true
  | .apply "+" [] [.literal (.uint _),.var i] | .apply "+" [] [.var i,.literal (.uint _)] => q.retains i
  | _ => false

/-- Check the syntax and lexical availability of all three inputs.
    Their runtime values may be arbitrary scalars. -/
def Site.safe (p : Site) (q : Scope) : Bool :=
  match p.args with
  | [u,v,w] => operand q u && operand q v && operand q w
  | _ => false

/-- Keep the result names distinct from the four parameters and
    from all eight locals of the copy loop. -/
def slots : List (Option Nat) := names 12 ++ [some 15]

def extended (id : Nat) (c : Template) (outs : List Ty) (tail : Expr) : Func :=
  {declaration id c with result := outs, body := .bind false slots (declaration id c).body tail}

variable {d : Document} {q : Scope} {s : State} {x y : Locals} {a b : List Kont}

private theorem operand_ok (im : Option Scalar) (agree : q.agree x y) (e : Expr)
    (ok : operand q e = true) :
    ∃ n : Nat, (∀ k > n, admissible true k e = true) ∧ readTerm im x e = readTerm im y e := by
  unfold operand at ok
  split at ok <;> try contradiction
  · rename_i i
    exact ⟨i,fun _ h => decide_eq_true h,agree.present ok⟩
  · exact ⟨0,fun _ _ => rfl,rfl⟩
  all_goals
    first | rename_i _ i; guard_hyp ok : q.retains i = true | rename_i i _
    refine ⟨i,?_,?_⟩
    · intro k h
      simp [admissible,admissibleList,show unaryOutput "+" [] = true from rfl,h]
    · simp only [readTerm,readTerms,agree.present (show q.retains i = true from ok)]

private theorem checked (im : Option Scalar) (agree : q.agree x y) {p : Site}
    (safe : p.safe q = true) :
    ∃ k, admissibleList true k p.args = true ∧ readTerms im x p.args = readTerms im y p.args ∧
      ∀ vs, readTerms im y p.args = some vs → ∃ v : Words, vs = v.values := by
  unfold Site.safe at safe
  split at safe <;> try contradiction
  rename_i u v w eq
  rw [eq]
  simp only [Bool.and_eq_true] at safe
  obtain ⟨i,hu,eu⟩ := operand_ok im agree u safe.1.1
  obtain ⟨j,hv,ev⟩ := operand_ok im agree v safe.1.2
  obtain ⟨l,hw,ew⟩ := operand_ok im agree w safe.2
  let k := i+j+l+1
  refine ⟨k,?_,?_,?_⟩
  · simp [admissibleList,hu k (by omega),hv k (by omega),hw k (by omega)]
  · simp only [readTerms,eu,ev,ew]
  · intro vs hit
    simp [readTerms,bind,Option.bind_eq_some_iff] at hit
    obtain ⟨src,_,_,⟨dst,_,_,⟨size,_,rfl⟩,rfl⟩,rfl⟩ := hit
    exact ⟨⟨src,dst,size⟩,rfl⟩

private theorem sourceLoop (p : Site) (live : s.isDone = false) (v : Words) :
    Silent d (machine s x (.bind (names p.base) (repeatCopy p.template p.base false)::a)
      (.args .tuple v.values.reverse []))
      (machine s (v.locals p.base x) (.pop 3::a) (.runLoop (.repeatBody (body p.template p.base false)))) := by
  let loop := repeatCopy p.template p.base false
  let ks := Kont.bind (names p.base) loop::a
  have tuple : d.step (machine s x ks (.args .tuple v.values.reverse [])) =
      some (machine s x ks (.values v.values),[]) := by rw [step_live live]; rfl
  have bind : d.step (machine s x ks (.values v.values)) =
      some (machine s (v.locals p.base x) (.pop 3::a) (.eval loop),[]) := by rw [step_live live]; rfl
  refine (Silent.one tuple).then ((Silent.one bind).then (.one ?_))
  rw [step_live live]; rfl

private theorem calleeLoop (c : Template) (id : Nat) (live : s.isDone = false)
    {result : List Ty} {entry : Expr} {ks : List Kont}
    (found : d.functions.find? (·.name == id) = some {declaration id c with result := result, body := entry})
    (setup : ∀ z, Silent d (machine s z (.restore y::b) (.eval entry))
      (machine s z ks (.eval (declaration id c).body))) (v : Words) :
    Silent d (machine s y b (.args (.fn id) (contents s.memory::v.values).reverse []))
      (machine s (v.captured s.memory (params v s.memory)) (.pop 4::ks)
        (.runLoop (.repeatBody (body c 4 true)))) := by
  let env := params v s.memory
  let inner := Kont.bind (returned 4) (repeatCopy c 4 true)::ks
  let es : List Expr := [.var 1,.var 2,.var 3,.var 0]
  let vs := v.values ++ [contents s.memory]
  have call : d.step (machine s y b (.args (.fn id) (contents s.memory::v.values).reverse [])) =
      some (machine s env (.restore y::b) (.eval entry),[]) := by
    rw [step_live live]
    change (do
      let f ← d.functions.find? (fun (g : Func) => g.name == id)
      let args := contents s.memory::v.values
      guard (f.params.length == args.length)
      some (machine s ((f.params.map Prod.fst).zip args) (.restore y::b) (.eval f.body),[])) = _
    rw [found]; rfl
  have start : d.step (machine s env ks (.eval (declaration id c).body)) =
      some (machine s env inner (.eval (.tuple es)),[]) := by rw [step_live live]; rfl
  have tuple : d.step (machine s env inner (.eval (.tuple es))) =
      some (machine s env inner (.args .tuple [] es),[]) := by rw [step_live live]; rfl
  have read : Silent d (machine s env inner (.args .tuple [] es))
      (machine s env inner (.args .tuple vs.reverse [])) :=
    evaluateList (d := d) (limit := 4) false env inner live .tuple [] es rfl
  have collect : d.step (machine s env inner (.args .tuple vs.reverse [])) =
      some (machine s env inner (.values vs),[]) := by rw [step_live live]; rfl
  have bind : d.step (machine s env inner (.values vs)) =
      some (machine s (v.captured s.memory env) (.pop 4::ks) (.eval (repeatCopy c 4 true)),[]) := by
    rw [step_live live]; rfl
  apply (Silent.one call).then
  apply (setup env).then
  apply (Silent.one start).then
  apply (Silent.one tuple).then
  apply read.then
  refine (Silent.one collect).then ((Silent.one bind).then (.one ?_))
  rw [step_live live]; rfl

private theorem enterBufferWith {d' : Document} {ks : List Kont} {rel : Machine → Machine → Prop}
    (p : Site) (id : Nat) (live : s.isDone = false)
    (agree : q.agree x y) (safe : p.safe q = true)
    (callee : ∀ v : Words, Silent d' (machine s y b (.args (.fn id) (contents s.memory::v.values).reverse []))
      (machine s (v.captured s.memory (params v s.memory)) (.pop 4::ks)
        (.runLoop (.repeatBody (body p.template 4 true)))))
    (more : ∀ v : Words, readTerms (Simplify.image s true) x p.args = some v.values → Pair d d' rel
      (machine s (v.locals p.base x) (.pop 3::a) (.runLoop (.repeatBody (body p.template p.base false))))
      (machine s (v.captured s.memory (params v s.memory)) (.pop 4::ks)
        (.runLoop (.repeatBody (body p.template 4 true))))) :
    Both d d' rel (machine s x a (.eval p.source))
      (machine s y (.collect (.fn id) [] p.args::b) (.eval .buffer)) := by
  let left := Kont.bind (names p.base) (repeatCopy p.template p.base false)::a
  let right := Kont.collect (.fn id) [] p.args::b
  have bind : d.step (machine s x a (.eval p.source)) =
      some (machine s x left (.eval (.tuple p.args)),[]) := by rw [step_live live]; rfl
  have tuple : d.step (machine s x left (.eval (.tuple p.args))) =
      some (machine s x left (.args .tuple [] p.args),[]) := by rw [step_live live]; rfl
  have sample : d'.step (machine s y right (.eval .buffer)) =
      some (machine s y right (.values [contents s.memory]),[]) := by rw [step_live live]; rfl
  have collect : d'.step (machine s y right (.values [contents s.memory])) =
      some (machine s y b (.args (.fn id) [contents s.memory] p.args),[]) := by rw [step_live live]; rfl
  apply beginBoth bind sample
  apply before (.one tuple) (.one collect)
  obtain ⟨k,ok,same,three⟩ := checked (Simplify.image s true) agree safe
  have old := evaluateList (d := d) true x left live .tuple [] p.args ok
  rw [same] at old
  cases result : readTerms (Simplify.image s true) y p.args with
  | none =>
    rw [result] at old
    obtain ⟨_,path,active,bad⟩ := old
    exact ⟨_,_,path,⟨0,.nil _⟩,active,live,.stuck bad⟩
  | some vs =>
    obtain ⟨v,rfl⟩ := three vs result
    have new := evaluateList (d := d') true y b live (.fn id) [contents s.memory] p.args ok
    rw [result] at old new
    apply before old new
    exact before (sourceLoop p live v) (callee v) (more v (same.trans result))

/-- The caller chooses the entire return continuation. Start at the buffer
    read so a leading meter can also be attached to the first argument. -/
theorem enterBuffer {d d' : Document} {q : Scope} {s : State} {x y : Locals} {a b : List Kont}
    {rel : Machine → Machine → Prop} (p : Site) (id : Nat) (live : s.isDone = false)
    (agree : q.agree x y) (safe : p.safe q = true)
    (found : d'.functions.find? (·.name == id) = some (declaration id p.template))
    (more : ∀ v : Words, Pair d d' rel
      (machine s (v.locals p.base x) (.pop 3::a) (.runLoop (.repeatBody (body p.template p.base false))))
      (machine s (v.captured s.memory (params v s.memory)) (.pop 4::.restore y::b)
        (.runLoop (.repeatBody (body p.template 4 true))))) :
    Both d d' rel (machine s x a (.eval p.source))
      (machine s y (.collect (.fn id) [] p.args::b) (.eval .buffer)) :=
  enterBufferWith p id live agree safe (calleeLoop p.template id live found (fun _ => ⟨0,.nil _⟩)) (fun v _ => more v)

/-- The extended declaration pushes the suffix binding above the caller's
    restore frame before starting the same copy loop. -/
theorem enterBufferNext {d d' : Document} {q : Scope} {s : State} {x y : Locals} {a b : List Kont}
    {rel : Machine → Machine → Prop} (p : Site) (id : Nat) (outs : List Ty) (tail : Expr) (live : s.isDone = false)
    (agree : q.agree x y) (safe : p.safe q = true)
    (found : d'.functions.find? (·.name == id) = some (extended id p.template outs tail))
    (more : ∀ v : Words, readTerms (Simplify.image s true) x p.args = some v.values → Pair d d' rel
      (machine s (v.locals p.base x) (.pop 3::a) (.runLoop (.repeatBody (body p.template p.base false))))
      (machine s (v.captured s.memory (params v s.memory)) (.pop 4::.bind slots tail::.restore y::b)
        (.runLoop (.repeatBody (body p.template 4 true))))) :
    Both d d' rel (machine s x a (.eval p.source))
      (machine s y (.collect (.fn id) [] p.args::b) (.eval .buffer)) := by
  refine enterBufferWith p id live agree safe (calleeLoop p.template id live found ?_) more
  intro z
  apply Silent.one
  rw [step_live live]; rfl

theorem toBuffer (p : Site) (id : Nat) (live : s.isDone = false) (head : Expr) :
    Silent d (machine s y b (.eval (.invoke id (head::p.args))))
      (machine s y (.collect (.fn id) [] p.args::b) (.eval head)) := by
  refine (Silent.one (b := machine s y b (.args (.fn id) [] (head::p.args))) ?_).then (.one ?_)
    <;> rw [step_live live] <;> rfl

theorem enter {d d' : Document} {q : Scope} {s : State} {x y : Locals} {a b : List Kont}
    {rel : Machine → Machine → Prop} (p : Site) (id : Nat) (live : s.isDone = false)
    (agree : q.agree x y) (safe : p.safe q = true)
    (found : d'.functions.find? (·.name == id) = some (declaration id p.template)) (pre : Bool)
    (more : ∀ v : Words, Pair d d' rel
      (machine s (v.locals p.base x) (.pop 3::a) (.runLoop (.repeatBody (body p.template p.base false))))
      (machine s (v.captured s.memory (params v s.memory))
        (.pop 4::.restore y::.bind (returned p.base) (install p.base)::b)
        (.runLoop (.repeatBody (body p.template 4 true))))) :
    Both d d' rel (machine s x a (.eval p.source)) (Prepared s y b (p.call id) pre) := by
  let right := Kont.bind (returned p.base) (install p.base)::b
  obtain ⟨_,_,old,new,done⟩ := enterBuffer p id live agree safe found more
  have call := toBuffer (d := d') (y := y) (b := right) p id live .buffer
  refine ⟨_,_,old,?_,done⟩
  cases pre with
  | true => exact call.finish new
  | false =>
    have start : d'.step (machine s y b (.eval (p.call id))) =
        some (machine s y right (.eval (.invoke id (.buffer::p.args))),[]) := by rw [step_live live]; rfl
    exact scopes start (call.finish new)

end Decompiler.High.Outline.WordLoop
