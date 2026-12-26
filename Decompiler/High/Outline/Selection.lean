import Decompiler.High.Outline.Invoke

/-!
A repeated decision is shared as one function returning either a
word or a tuple of results. Only the taken alternative is charged.
A scalar-only invocation never samples the buffer, even speculatively.
-/
namespace Decompiler.High.Outline.Selection
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

inductive Leaf (ρ : Names) : Expr → Expr → Prop where
  | one {e} (v : Term false ρ e) : Leaf ρ e v.term
  | many {es} (vs : Terms false ρ es) : Leaf ρ (.tuple es) (.tuple vs.terms)
  | priced {f fs gs a b} : Prices ρ (f::fs) gs → Leaf ρ a b →
      Leaf ρ (.meter (f::fs) a) (Meters gs b)

inductive Selects (ρ : Names) : Expr → Expr → Prop where
  | choose {c a b x y} (test : Term false ρ c) : Leaf ρ a x → Leaf ρ b y →
      Selects ρ (.branch c a b) (.branch test.term x y)

private def payload (ρ : Names) : (e : Expr) → Option {v : Expr // Leaf ρ e v}
  | .tuple es => do
    let vs ← terms false ρ es
    return ⟨.tuple vs.terms,.many vs⟩
  | e => do
    let v ← term false ρ e
    return ⟨v.term,.one v⟩

private def leaf (ρ : Names) : (e : Expr) → Option {v : Expr // Leaf ρ e v}
  | .meter (f::fs) e => do
    let ⟨gs,paid⟩ ← liftPrices ρ (f::fs)
    let ⟨v,vals⟩ ← payload ρ e
    return ⟨Meters gs v,.priced paid vals⟩
  | e => payload ρ e

def lower (ρ : Names) : (e : Expr) → Option {v : Expr // Selects ρ e v}
  | .branch c a b => do
    let test ← term false ρ c
    let ⟨x,left⟩ ← leaf ρ a
    let ⟨y,right⟩ ← leaf ρ b
    return ⟨.branch test.term x y,.choose test left right⟩
  | _ => none

variable {d d' : Document} {s : State} {ρ : Names} {q : Simplify.Scope}
  {x y z : Locals} {a b : List Kont} {src dst u v : Expr}

private theorem finish (live : s.isDone = false) (vs : List Scalar) :
    Pair d d' (Resume q q x y a b u v) (machine s x a (.values vs))
      (machine s z (.restore y::b) (.values vs)) :=
  ⟨_,_,⟨0,.nil _⟩,returnFrom live vs 0,live,live,.success .returned⟩

private theorem tupleStep (d : Document) (live : s.isDone = false)
    (env : Locals) (ks : List Kont) (vs : List Scalar) :
    d.step (machine s env ks (.args .tuple (vs.reverse++[]) [])) =
      some (machine s env ks (.values vs),[]) := by
  rw [step_live live,List.append_nil]
  simp only [transition,List.reverse_reverse]
  rfl

private theorem Leaf.run (ok : Leaf ρ src dst) (reads : Reads ρ x z) (live : s.isDone = false) :
    Pair d d' (Resume q q x y a b u v) (machine s x a (.eval src))
      (machine s z (.restore y::b) (.eval dst)) := by
  induction ok generalizing s with
  | one val =>
    exact termValue (m := s.memory) live reads (by simp) val (fun w => finish live [w])
  | @many es vals =>
    let ks := Kont.restore y::b
    have l : d.step (machine s x a (.eval (.tuple es))) =
        some (machine s x a (.args .tuple [] es),[]) := by rw [step_live live]; rfl
    have r : d'.step (machine s z ks (.eval (.tuple vals.terms))) =
        some (machine s z ks (.args .tuple [] vals.terms),[]) := by rw [step_live live]; rfl
    apply before (.one l) (.one r)
    have first := evaluateList (d := d) true x a live .tuple [] es vals.source
    have second := evaluateList (d := d') false z ks live .tuple [] vals.terms vals.pure
    change Arrives _ _ ((readTerms (some (contents s.memory)) x es).map _) at first
    change Arrives _ _ ((computeList z vals.terms).map _) at second
    rw [vals.equal reads (by simp)] at first
    cases out : computeList z vals.terms with
    | none =>
      rw [out] at first
      obtain ⟨_,path,active,bad⟩ := first
      exact ⟨_,_,path,⟨0,.nil _⟩,active,live,.stuck bad⟩
    | some vs =>
      rw [out] at first second
      apply before first second
      exact before (.one (tupleStep d live x a vs)) (.one (tupleStep d' live z ks vs)) (finish live vs)
  | priced bill _ ih =>
    apply bill.run (m := s.memory) reads live
    intro t active same
    rw [← same]
    exact ih active

private theorem enter {ns vs} {f : Func} (live : s.isDone = false)
    (read : select y ns = some vs)
    (params : f.params.map Prod.fst = List.range' 0 ns.length)
    (found : d.functions.find? (·.name == f.name) = some f) :
    Silent d (machine s y b (.args (.fn f.name) [] (ns.map Expr.var)))
      (machine s (scalarEnv ns vs) (.restore y::b) (.eval f.body)) := by
  have len : f.params.length = vs.length := by
    have same := congrArg List.length params
    simpa [select_length read] using same
  have run : d.step (machine s y b (.args (.fn f.name) (vs.reverse++[]) [])) =
      some (machine s (scalarEnv ns vs) (.restore y::b) (.eval f.body),[]) := by
    rw [step_live live,List.append_nil]
    simp only [transition,List.reverse_reverse]
    change (do
      let g ← d.functions.find? (fun (v : Func) => v.name == f.name)
      guard (g.params.length == vs.length)
      let env := (g.params.map Prod.fst).zip vs
      some (machine s env (.restore y::b) (.eval g.body),[])) = _
    simp [found,len,params,guard,scalarEnv]
  exact (inputs live (.fn f.name) [] read).then (.one run)

/-- The caller's binder is left in place. Its right hand side returns
    exactly the original list of values to the original continuation. -/
theorem share {ns : List Nat} {f : Func} (code : Selects (scalarNames ns) src f.body)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (known : ∀ n ∈ ns, q.visible n = true)
    (found : q.table.find? (·.name == f.name) = some f)
    (params : f.params.map Prod.fst = List.range' 0 ns.length) (u v : Expr) :
    Fragment q q src (.invoke f.name (ns.map Expr.var)) u v where
  statement := by generalize h : f.body = body at code; cases code; rfl
  runs := by
    intro d d' table s live x y agree a b pre
    obtain ⟨values,original,actual⟩ := capture active clean agree known
    let env := scalarEnv ns values
    let callee := Kont.restore y::b
    have begin : d'.step (Prepared s y b (.invoke f.name (ns.map Expr.var)) pre) =
        some (machine s y b (.args (.fn f.name) [] (ns.map Expr.var)),[]) := by
      cases pre <;> exact (step_live live).trans rfl
    have start := enter (d := d') (b := b) live actual params (by rw [← table]; exact found)
    generalize h : f.body = body at code start
    cases code with
    | @choose c yes no l r cond left right =>
      have eval : d.step (machine s x a (.eval (.branch c yes no))) =
          some (machine s x (.choose yes no::a) (.eval c),[]) := by rw [step_live live]; rfl
      have test : d'.step (machine s env callee (.eval (.branch cond.term l r))) =
          some (machine s env (.choose l r::callee) (.eval cond.term),[]) := by rw [step_live live]; rfl
      apply beginBoth eval begin
      apply before ⟨0,.nil _⟩ (start.then (.one test))
      have reads := scalarReads original
      apply termValue (m := s.memory) live reads (by simp) cond
      intro w
      rw [show withMemory s s.memory = s from rfl]
      cases w <;> try exact stuck (by exact live) (by exact live) (by rw [step_live live]; rfl)
      case boolean flag =>
        cases flag
        · apply before _ _ (right.run reads live) <;> apply Silent.one <;> rw [step_live live] <;> rfl
        · apply before _ _ (left.run reads live) <;> apply Silent.one <;> rw [step_live live] <;> rfl

end Decompiler.High.Outline.Selection
