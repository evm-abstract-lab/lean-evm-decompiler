import Decompiler.High.Outline.Inputs
import Decompiler.High.Outline.Return

/-!
Call a checked function via the actual language machine. The first
payment list stays at the use site, on the first argument. Hence a
shared declaration may serve entries with different leading charges.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

variable {q : Scope} {x y : Locals} {d d' : Document} {s : State}
  {a b : List Kont} {f : Func} {ns : List Nat}
  {resume : Machine → Machine → Prop} {u v : Expr}

private theorem paid {x : Locals} {price fees t} (live : s.isDone = false) (quote : charge x s price = some t) :
    d.step (machine s x a (.eval (.meter (price::fees) u))) =
      some (machine t x a (.eval (.meter fees u)),observeExit t) := by
  rw [step_live live]
  change (do let state ← charge x s price
             some (machine state x a (.eval (.meter fees u)),observeExit state)) = _
  rw [quote]; rfl

private theorem runPrices {fs : List Fee} (live : s.isDone = false) (ok : q.agree x y)
    (prices : fs.all q.keepFee = true) (after : ∀ t : State, t.isDone = false →
      Pair d d' resume (machine t x a (.eval u)) (machine t y b (.eval v))) :
    Pair d d' resume (machine s x a (.eval (.meter fs u))) (machine s y b (.eval (.meter fs v))) := by
  induction fs generalizing s with
  | nil =>
    apply before _ _ (after s live) <;> apply Silent.one <;> rw [step_live live] <;> rfl
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true _ _ |>.mp prices
    have eq := ok.fee s head
    cases first : charge x s f with
    | none =>
      apply stuck
      · exact live
      · exact live
      rw [step_live live]
      change (do let w ← charge x s f
                 some (machine w x a (.eval (.meter fs u)),observeExit w)) = none
      rw [first]; rfl
    | some t =>
      have lo := paid (d := d) (u := u) (a := a) (fees := fs) live first
      have hi := paid (d := d') (u := v) (a := b) (fees := fs) live (eq.symm.trans first)
      cases active : t.isDone with
      | true => exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit lo hi active active⟩
      | false =>
        have quiet : observeExit t = [] := by simp [observeExit,active]
        rw [quiet] at lo hi
        exact before (.one lo) (.one hi) (ih active tail)

theorem firstPrices {fs : List Fee} (live : s.isDone = false) (ok : q.agree x y)
    (prices : fs.all q.keepFee = true) (after : ∀ t : State, t.isDone = false →
      Pair d d' resume (machine t x a (.eval u)) (machine t y b (.eval v))) :
    Pair d d' resume (machine s x a (.eval (Meters fs u))) (machine s y b (.eval (Meters fs v))) := by
  cases fs with
  | nil => exact after s live
  | cons f fs => exact runPrices live ok prices after

def gather (n : Nat) (ns : List Nat) (ks : List Kont) :=
  Kont.collect (.fn n) [] (ns.map Expr.var)::ks

def call (n : Nat) (prices : List Fee) (head : Expr) (ns : List Nat) :=
  Expr.invoke n (Meters prices head::ns.map Expr.var)

theorem enter {i prices ids head} (live : s.isDone = false) (pre : Bool) :
    Segment (language d) (Prepared s y b (.bind false ids (call i prices head ns) v) pre) []
      (machine s y (gather i ns (.bind ids v::b)) (.eval (Meters prices head))) := by
  let ks := Kont.bind ids v::b
  let t := Target.fn i
  let args := Meters prices head::ns.map Expr.var
  have prepare : d.step (machine s y ks (.eval (call i prices head ns))) =
      some (machine s y ks (.args t [] args),[]) := by rw [step_live live]; rfl
  have take : d.step (machine s y ks (.args t [] args)) =
      some (machine s y (gather i ns ks) (.eval (Meters prices head)),[]) := by rw [step_live live]; rfl
  cases pre with
  | true => exact scopes prepare ⟨0,Steps.one take⟩
  | false =>
    have begin : d.step (machine s y b (.eval (.bind false ids (call i prices head ns) v))) =
        some (machine s y ks (.eval (call i prices head ns)),[]) := by rw [step_live live]; rfl
    exact scopes begin (scopes prepare ⟨0,Steps.one take⟩)

/-- A buffer-only return goes to the setter before the caller's
    continuation. No local is allocated to immediately read it back. -/
theorem enterImage {i prices head} (live : s.isDone = false) (pre : Bool) :
    Segment (language d) (Prepared s y b (.seq (.setBuffer (call i prices head ns)) v) pre) []
      (machine s y (gather i ns (.setBuffer::.next v::b)) (.eval (Meters prices head))) := by
  let ks := Kont.setBuffer::.next v::b
  let t := Target.fn i
  let args := Meters prices head::ns.map Expr.var
  have install : d.step (machine s y (.next v::b) (.eval (.setBuffer (call i prices head ns)))) =
      some (machine s y ks (.eval (call i prices head ns)),[]) := by rw [step_live live]; rfl
  have prepare : d.step (machine s y ks (.eval (call i prices head ns))) =
      some (machine s y ks (.args t [] args),[]) := by rw [step_live live]; rfl
  have take : d.step (machine s y ks (.args t [] args)) =
      some (machine s y (gather i ns ks) (.eval (Meters prices head)),[]) := by rw [step_live live]; rfl
  cases pre with
  | true => exact scopes install (scopes prepare ⟨0,Steps.one take⟩)
  | false =>
    have begin : d.step (machine s y b (.eval (.seq (.setBuffer (call i prices head ns)) v))) =
        some (machine s y (.next v::b) (.eval (.setBuffer (call i prices head ns))),[]) := by rw [step_live live]; rfl
    exact scopes begin (scopes install (scopes prepare ⟨0,Steps.one take⟩))

private theorem invokeHead {args : List Scalar} {head value} (live : s.isDone = false)
    (captured : select y ns = some args)
    (params : f.params.map Prod.fst = 0 :: List.range' 1 ns.length)
    (found : d.functions.find? (·.name == f.name) = some f)
    (read : d.step (machine s y (gather f.name ns b) (.eval head)) =
      some (machine s y (gather f.name ns b) (.values [value]),[])) :
    Silent d (machine s y (gather f.name ns b) (.eval head))
      (machine s ((0,value)::(List.range' 1 ns.length).zip args) (.restore y::b) (.eval f.body)) := by
  let t := Target.fn f.name
  have take : d.step (machine s y (gather f.name ns b) (.values [value])) =
      some (machine s y b (.args t [value] (ns.map Expr.var)),[]) := by rw [step_live live]; rfl
  have length : f.params.length = (value::args).length := by
    have eq := congrArg List.length params
    simpa [select_length captured] using eq
  have run : d.step (machine s y b (.args t (args.reverse++[value]) [])) =
      some (machine s ((0,value)::(List.range' 1 ns.length).zip args) (.restore y::b) (.eval f.body),[]) := by
    rw [step_live live]
    simp only [transition,List.reverse_append,List.reverse_reverse,List.reverse_singleton,List.singleton_append]
    change (do
      let g ← d.functions.find? (fun (v : Func) => v.name == f.name)
      guard (g.params.length == (value::args).length)
      let env := (g.params.map Prod.fst).zip (value::args)
      some (machine s env (.restore y::b) (.eval g.body),[])) = _
    simp [found,length,params,guard]
  exact (Silent.one read).then ((Silent.one take).then ((inputs live t [value] captured).then (.one run)))

theorem invoke {args : List Scalar} (live : s.isDone = false)
    (captured : select y ns = some args)
    (params : f.params.map Prod.fst = 0 :: List.range' 1 ns.length)
    (found : d.functions.find? (·.name == f.name) = some f) :
    Silent d (machine s y (gather f.name ns b) (.eval .buffer))
      (machine s (capturedEnv ns args s.memory) (.restore y::b) (.eval f.body)) :=
  invokeHead (value := contents s.memory) live captured params found (by rw [step_live live]; rfl)

theorem Parameters.run {args : List Scalar} (p : Parameters) (live : s.isDone = false)
    (original : select x p.inputs = some args) (captured : select y p.inputs = some args)
    (params : f.params.map Prod.fst = p.indices)
    (found : d.functions.find? (·.name == f.name) = some f) :
    ∃ z, Matches p.root x z s.memory ∧
      Silent d (machine s y (gather f.name p.others b) (.eval p.first))
        (machine s z (.restore y::b) (.eval f.body)) := by
  cases p with
  | buffered ns => exact ⟨_,initial_matches s.memory original,invoke live captured params found⟩
  | words n ns =>
    change select y (n::ns) = _ at captured
    rw [select_cons] at captured
    cases get : y.lookup n <;> cases more : select y ns <;> simp [get,more] at captured
    rename_i val rest
    subst args
    refine ⟨scalarEnv (n::ns) (val::rest),⟨by simp [root,scalarNames],by simp [root,scalarNames],
      scalarReads original⟩,?_⟩
    rw [scalarEnv,List.length_cons,List.range'_succ,List.zip_cons_cons]
    apply invokeHead (value := val) live more params found
    rw [step_live live]
    change (do let w ← y.lookup n
               some (machine s y (gather f.name ns b) (.values [w]),[])) = _
    rw [get]; rfl

end Decompiler.High.Outline
