import Decompiler.High.Outline.Invoke
import Decompiler.High.Simplify.Deliver

/-!
A repeated decision is shared as one function returning either a
word or a tuple of results. Only the taken alternative is charged.
A scalar-only invocation never samples the buffer, even speculatively.
-/
namespace Decompiler.High.Outline.Selection
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

private structure Available (image : Bool) (ρ : Names) (x y : Locals) (m : ByteArray) : Prop where
  reads : Reads ρ x y
  buffer : image = true → y.lookup ρ.current = some (contents m)
  bound : image = true → ρ.current < ρ.next

variable {image : Bool} {ρ : Names} {x z : Locals}

private theorem Available.save {m : ByteArray} (h : Available image ρ x z m) (n : Nat) (v : Scalar) :
    Available image (ρ.save n) ((n,v)::x) ((ρ.next,v)::z) m where
  reads := h.reads.save n v
  buffer := by
    intro uses
    simp [Names.save,List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (h.bound uses)),h.buffer uses]
  bound := fun uses => Nat.lt_succ_of_lt (h.bound uses)

/-- Process simultaneous bindings from the tail. A discarded result
    consumes its value without allocating a name in either environment.
    Source and destination agree even when a name shadows an old one. -/
structure Binding (ρ : Names) (ns : List (Option Nat)) where
  target : List (Option Nat)
  out : Names
  length : target.length = ns.length
  private holds : ∀ {image x z m} {vs : List Scalar}, Available image ρ x z m → ns.length = vs.length →
    Available image out (added ns vs ++ x) (added target vs ++ z) m

def bindings (ρ : Names) : (ns : List (Option Nat)) → Binding ρ ns
  | [] => ⟨[],ρ,rfl,fun h _ => h⟩
  | none::ns =>
    let p := bindings ρ ns
    ⟨none::p.target,p.out,congrArg Nat.succ p.length,by
      intro image x z m vs h eq
      cases vs with
      | nil => contradiction
      | cons => exact p.holds h (Nat.succ.inj eq)⟩
  | some n::ns =>
    let p := bindings ρ ns
    ⟨some p.out.next::p.target,p.out.save n,congrArg Nat.succ p.length,by
      intro image x z m vs h eq
      cases vs with
      | nil => contradiction
      | cons v => exact (p.holds h (Nat.succ.inj eq)).save n v⟩

private theorem sameValues (ns ms : List (Option Nat)) (same : ms.length = ns.length)
    (vs : List Scalar) : valuesFor ms vs = valuesFor ns vs := by
  rcases ms with _|⟨_,_|⟨_,_⟩⟩ <;> rcases ns with _|⟨_,_|⟨_,_⟩⟩ <;>
    first | rfl | simp at same
  unfold valuesFor
  split <;> try rfl
  split <;> simp_all

private theorem bindBoth {ns : List (Option Nat)} {d d' : Document} {s : State}
    {a b : List Kont} {rel : Machine → Machine → Prop} {u v : Expr} (p : Binding ρ ns)
    (live : s.isDone = false) (ok : Available image ρ x z s.memory) (vs : List Scalar)
    (done : ∀ xs ys : Locals, Available image p.out (xs++x) (ys++z) s.memory →
      Pair d d' rel (machine s (xs++x) (.pop xs.length::a) (.eval u))
        (machine s (ys++z) (.pop ys.length::b) (.eval v))) :
    Pair d d' rel (machine s x (.bind ns u::a) (.values vs))
      (machine s z (.bind p.target v::b) (.values vs)) := by
  let vals := valuesFor ns vs
  by_cases fits : ns.length = vals.length
  · have started (doc env ks e) (names : List (Option Nat)) (eq : names.length = ns.length) :
        Document.step doc (machine s env (.bind names e::ks) (.values vs)) =
          some (machine s (added names vals ++ env) (.pop (added names vals).length::ks) (.eval e),[]) := by
      rw [step_live live,bindStep,sameValues ns names eq,eq]
      simp [guard,show ns.length = (valuesFor ns vs).length from fits,vals]
    exact before (.one (started d x a u ns rfl)) (.one (started d' z b v p.target p.length))
      (done _ _ (p.holds ok fits))
  · apply stuck
    · exact live
    · exact live
    rw [step_live live,bindStep]
    simp [guard,show ns.length ≠ (valuesFor ns vs).length from fits]

private theorem pop {d : Document} {s : State} (live : s.isDone = false)
    (env xs : Locals) (ks : List Kont) (vs : List Scalar) :
    d.step (machine s (xs++env) (.pop xs.length::ks) (.values vs)) =
      some (machine s env ks (.values vs),[]) := by
  rw [step_live live]
  change some (machine s ((xs++env).drop xs.length) ks (.values vs),[]) = _
  rw [List.drop_left]

inductive Leaf (image : Bool) : Names → Expr → Expr → Prop where
  | one {ρ e} (v : Term image ρ e) : Leaf image ρ e v.term
  | many {ρ es} (vs : Terms image ρ es) : Leaf image ρ (.tuple es) (.tuple vs.terms)
  | priced {ρ f fs gs a b} : Prices ρ (f::fs) gs → Leaf image ρ a b →
      Leaf image ρ (.meter (f::fs) a) (Meters gs b)
  | localValues {ρ ns e v a b} (names : Binding ρ ns) :
      Leaf image ρ e v → Leaf image names.out a b →
      Leaf image ρ (.bind false ns e a) (.bind false names.target v b)
  | choice {ρ c a b x y} (test : Term image ρ c) : Leaf image ρ a x → Leaf image ρ b y →
      Leaf image ρ (.branch c a b) (.branch test.term x y)

inductive Selects (image : Bool) (ρ : Names) : Expr → Expr → Prop where
  | choose {c a b x y} (test : Term image ρ c) : Leaf image ρ a x → Leaf image ρ b y →
      Selects image ρ (.branch c a b) (.branch test.term x y)

private def leaf (image : Bool) (ρ : Names) : (e : Expr) → Option {v : Expr // Leaf image ρ e v}
  | .meter (f::fs) e => do
    let ⟨gs,paid⟩ ← liftPrices ρ (f::fs)
    let ⟨v,vals⟩ ← leaf image ρ e
    return ⟨Meters gs v,.priced paid vals⟩
  | .bind false ns value body => do
    let names := bindings ρ ns
    let ⟨e,rhs⟩ ← leaf image ρ value
    let ⟨v,rest⟩ ← leaf image names.out body
    return ⟨.bind false names.target e v,.localValues names rhs rest⟩
  | .branch c a b => do
    let test ← term image ρ c
    let ⟨x,left⟩ ← leaf image ρ a
    let ⟨y,right⟩ ← leaf image ρ b
    return ⟨.branch test.term x y,.choice test left right⟩
  | .tuple es => do
    let vs ← terms image ρ es
    return ⟨.tuple vs.terms,.many vs⟩
  | e => do
    let v ← term image ρ e
    return ⟨v.term,.one v⟩
termination_by structural e => e

def lower (image : Bool) (ρ : Names) : (e : Expr) → Option {v : Expr // Selects image ρ e v}
  | .branch c a b => do
    let test ← term image ρ c
    let ⟨x,left⟩ ← leaf image ρ a
    let ⟨y,right⟩ ← leaf image ρ b
    return ⟨.branch test.term x y,.choose test left right⟩
  | _ => none

variable {d d' : Document} {s : State} {q : Simplify.Scope}
  {y : Locals} {a b : List Kont} {src dst u v : Expr}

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

private theorem Leaf.run {rel : Machine → Machine → Prop} (ok : Leaf image ρ src dst)
    (inputs : Available image ρ x z s.memory) (live : s.isDone = false)
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory → ∀ vs, Pair d d' rel
      (machine t x a (.values vs)) (machine t z b (.values vs))) :
    Pair d d' rel (machine s x a (.eval src)) (machine s z b (.eval dst)) := by
  induction ok generalizing s x z a b with
  | one val =>
    exact termValue (m := s.memory) live inputs.reads inputs.buffer val (fun w => done s live rfl [w])
  | @many _ es vals =>
    let ks := b
    have l : d.step (machine s x a (.eval (.tuple es))) =
        some (machine s x a (.args .tuple [] es),[]) := by rw [step_live live]; rfl
    have r : d'.step (machine s z ks (.eval (.tuple vals.terms))) =
        some (machine s z ks (.args .tuple [] vals.terms),[]) := by rw [step_live live]; rfl
    apply before (.one l) (.one r)
    have first := evaluateList (d := d) true x a live .tuple [] es vals.source
    have second := evaluateList (d := d') false z ks live .tuple [] vals.terms vals.pure
    change Arrives _ _ ((readTerms (some (contents s.memory)) x es).map _) at first
    change Arrives _ _ ((computeList z vals.terms).map _) at second
    rw [vals.equal inputs.reads inputs.buffer] at first
    cases out : computeList z vals.terms with
    | none =>
      rw [out] at first
      obtain ⟨_,path,active,bad⟩ := first
      exact ⟨_,_,path,⟨0,.nil _⟩,active,live,.stuck bad⟩
    | some vs =>
      rw [out] at first second
      apply before first second
      exact before (.one (tupleStep d live x a vs)) (.one (tupleStep d' live z ks vs)) (done s live rfl vs)
  | priced bill _ ih =>
    apply bill.run (m := s.memory) inputs.reads live
    intro t active same
    rw [← same]
    exact ih (same.symm ▸ inputs) active (fun z h keep => done z h (keep.trans same))
  | @localValues ρ ns e v left right names _ _ value tail =>
    let aa := Kont.bind ns left::a
    let bb := Kont.bind names.target right::b
    have one : d.step (machine s x a (.eval (.bind false ns e left))) =
        some (machine s x aa (.eval e),[]) := by rw [step_live live]; rfl
    have two : d'.step (machine s z b (.eval (.bind false names.target v right))) =
        some (machine s z bb (.eval v),[]) := by rw [step_live live]; rfl
    apply before (.one one) (.one two)
    apply value inputs live
    intro t active kept args
    apply bindBoth names active (by rw [kept]; exact inputs) args
    intro xs ys bound
    apply tail bound active
    intro last running same vs
    exact before (.one (pop running x xs a vs)) (.one (pop running z ys b vs))
      (done last running (same.trans kept) vs)
  | @choice _ c yes no l r cond _ _ lhs rhs =>
    have eval : d.step (machine s x a (.eval (.branch c yes no))) =
        some (machine s x (.choose yes no::a) (.eval c),[]) := by rw [step_live live]; rfl
    have test : d'.step (machine s z b (.eval (.branch cond.term l r))) =
        some (machine s z (.choose l r::b) (.eval cond.term),[]) := by rw [step_live live]; rfl
    apply before (.one eval) (.one test)
    apply termValue (m := s.memory) live inputs.reads inputs.buffer cond
    rw [show withMemory s s.memory = s from rfl]
    intro w
    cases w <;> try exact stuck (by exact live) (by exact live) (by rw [step_live live]; rfl)
    case boolean flag =>
      cases flag
      · apply before _ _ (rhs inputs live done) <;> apply Silent.one <;> rw [step_live live] <;> rfl
      · apply before _ _ (lhs inputs live done) <;> apply Silent.one <;> rw [step_live live] <;> rfl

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

def root (image : Bool) (ns : List Nat) := if image then initial ns else scalarNames ns

def actuals (image : Bool) (ns : List Nat) : List Expr :=
  if image then .buffer::ns.map Expr.var else ns.map Expr.var

def indices (image : Bool) (ns : List Nat) : List Nat :=
  if image then 0::List.range' 1 ns.length else List.range' 0 ns.length

private theorem start {ns vs} {f : Func} (live : s.isDone = false)
    (read : select y ns = some vs) (original : select x ns = some vs)
    (params : f.params.map Prod.fst = indices image ns)
    (found : d.functions.find? (·.name == f.name) = some f) :
    ∃ env, Available image (root image ns) x env s.memory ∧
      Silent d (machine s y b (.args (.fn f.name) [] (actuals image ns)))
        (machine s env (.restore y::b) (.eval f.body)) := by
  cases image with
  | false =>
    exact ⟨_,⟨scalarReads original,by simp,by simp⟩,enter live read params found⟩
  | true =>
    have h := initial_matches s.memory original
    have first : d.step (machine s y b (.args (.fn f.name) [] (actuals true ns))) =
        some (machine s y (gather f.name ns b) (.eval .buffer),[]) := by rw [step_live live]; rfl
    exact ⟨_,⟨h.lookup,fun _ => h.buffer,fun _ => h.bound⟩,
      (Silent.one first).then (Outline.invoke live read params found)⟩

/-- The caller's binder is left in place. Its right hand side returns
    exactly the original list of values to the original continuation. -/
theorem share {ns : List Nat} {f : Func} (code : Selects image (root image ns) src f.body)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (known : ∀ n ∈ ns, q.visible n = true)
    (found : q.table.find? (·.name == f.name) = some f)
    (params : f.params.map Prod.fst = indices image ns) (u v : Expr) :
    Fragment q q src (.invoke f.name (actuals image ns)) u v where
  statement := by generalize h : f.body = body at code; cases code; rfl
  runs := by
    intro d d' table s live x y agree a b pre
    obtain ⟨values,original,actual⟩ := capture active clean agree known
    let callee := Kont.restore y::b
    have begin : d'.step (Prepared s y b (.invoke f.name (actuals image ns)) pre) =
        some (machine s y b (.args (.fn f.name) [] (actuals image ns)),[]) := by
      cases pre <;> exact (step_live live).trans rfl
    obtain ⟨env,inputs,path⟩ := start (d := d') (b := b) live actual original params (by rw [← table]; exact found)
    generalize h : f.body = body at code path
    cases code with
    | @choose c yes no l r cond left right =>
      have eval : d.step (machine s x a (.eval (.branch c yes no))) =
          some (machine s x (.choose yes no::a) (.eval c),[]) := by rw [step_live live]; rfl
      have test : d'.step (machine s env callee (.eval (.branch cond.term l r))) =
          some (machine s env (.choose l r::callee) (.eval cond.term),[]) := by rw [step_live live]; rfl
      apply beginBoth eval begin
      apply before ⟨0,.nil _⟩ (path.then (.one test))
      apply termValue (m := s.memory) live inputs.reads inputs.buffer cond
      intro w
      rw [show withMemory s s.memory = s from rfl]
      cases w <;> try exact stuck (by exact live) (by exact live) (by rw [step_live live]; rfl)
      case boolean flag =>
        cases flag
        · apply before _ _ (right.run inputs live (fun _ running _ vs => finish running vs)) <;> apply Silent.one <;> rw [step_live live] <;> rfl
        · apply before _ _ (left.run inputs live (fun _ running _ vs => finish running vs)) <;> apply Silent.one <;> rw [step_live live] <;> rfl

end Decompiler.High.Outline.Selection
