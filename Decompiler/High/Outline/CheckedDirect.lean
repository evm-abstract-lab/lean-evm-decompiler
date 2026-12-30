import Decompiler.High.Outline.CheckedShare

namespace Decompiler.High.Outline.Checked
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open Selection

open private dropStep from Decompiler.High.Flow.Wiring
open private runPrices from Decompiler.High.Outline.Invoke
open private readLocal Decompiler.High.Outline.Checked.sameReject from Decompiler.High.Outline.CheckedFinish

/-- A preceding contraction can enter the binding before this fragment starts.
    `Both` still needs a silent step before the first charge, which can halt.
    Enter the call first and charge on argument zero, before any read. -/
private def pricedCall (id : Nat) : List Fee → List Expr → Expr
  | _, [] => .invoke id []
  | fs, e::es => .invoke id (.meter fs e::es)

/-- Bind the result under its original name and check the flag in the caller. -/
def direct (image : Bool) (ns : List Nat) (id j tmp : Nat) (fs : List Fee) (v : Expr) :=
  Expr.bind false [some j,some tmp] (pricedCall id fs (actuals image ns))
    (.seq (.branch (.var tmp) (.literal .unit) reject) v)

variable {q : Scope} {d d' : Document} {s : State} {x y z : Locals} {a b : List Kont}
  {u v : Expr} {j tmp : Nat}

private def directFrame (j tmp : Nat) (v : Expr) : Kont :=
  .bind [some j,some tmp] (.seq (.branch (.var tmp) (.literal .unit) reject) v)

private theorem checkFlag (live : s.isDone = false) (small : tmp < j) (w : Scalar) (ok : Bool) :
    Silent d (machine s z (.restore y::directFrame j tmp v::b) (.values [w,.boolean ok]))
      (machine s ((j,w)::(tmp,.boolean ok)::y) (.next v::.pop 2::b)
        (.eval (if ok then .literal .unit else reject))) := by
  let env : Locals := (j,w)::(tmp,.boolean ok)::y
  let rest := Kont.next v::.pop 2::b
  let test := Kont.choose (.literal .unit) reject::rest
  have flag : env.lookup tmp = some (.boolean ok) := by
    simp [env,List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt small)]
  apply (returnFrom live _ 0).then
  refine (Silent.one (b := machine s env (.pop 2::b)
    (.eval (.seq (.branch (.var tmp) (.literal .unit) reject) v))) ?_).then ?_
  · rw [step_live live]; rfl
  refine (Silent.one (b := machine s env rest
    (.eval (.branch (.var tmp) (.literal .unit) reject))) ?_).then ?_
  · rw [step_live live]; rfl
  refine (Silent.one ?_).then ((readLocal (b := test) live flag).then (.one ?_))
    <;> rw [step_live live] <;> rfl

private theorem continueUnit (live : s.isDone = false) (v : Expr) :
    Silent d (machine s y (.next v::b) (.eval (.literal .unit))) (machine s y b (.eval v)) := by
  refine (Silent.one (b := machine s y (.next v::b) (.values [.unit])) ?_).then (.one ?_)
    <;> rw [step_live live] <;> rfl

private theorem finishDirect (live : s.isDone = false) (small : tmp < j)
    (hidden : q.visible tmp = false) (clear : q.clear [some j] = true)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true) (w : Scalar) :
    Pair d d' (Resume q (ScopeAfter q [j,tmp] [j]) x y a b u v)
      (machine s x (.bind [some j] u::a) (.values [w]))
      (machine s z (.restore y::directFrame j tmp v::b) (.values [w,.boolean true])) :=
  ⟨_,_,.one (letStep live w),(checkFlag live small w true).then (continueUnit live v),
    live,live,.success (.grouped (privateResult hidden clear active clean w (.boolean true)))⟩

/-- Pay the same list before evaluating any actual. The call has already selected its first argument when payment ends. -/
private theorem enterDirect {src body : Expr} {fs : List Fee} {R : Machine → Machine → Prop}
    (id : Nat) (args : List Expr) (inputs : args ≠ []) (live : s.isDone = false) (agree : q.agree x y)
    (bill : fs.all q.keepFee = true)
    (run : ∀ t : State, t.isDone = false → ∃ env,
      Silent d' (machine t y b (.args (.fn id) [] args))
        (machine t env (.restore y::b) (.eval body)) ∧
      Pair d d' R (machine t x a (.eval src)) (machine t env (.restore y::b) (.eval body))) :
    ∃ head, d'.step (machine s y b (.eval (pricedCall id fs args))) = some (head,[]) ∧
      Pair d d' R (machine s x a (.eval (.meter fs src))) head := by
  cases args with
  | nil => contradiction
  | cons e es =>
    let arg := Expr.meter fs e
    let ks := Kont.collect (.fn id) [] es::b
    let head := machine s y b (.args (.fn id) [] (arg::es))
    refine ⟨head,(step_live live).trans rfl,?_⟩
    have take : d'.step head = some (machine s y ks (.eval arg),[]) := by
      rw [step_live live]; rfl
    apply before ⟨0,.nil _⟩ (.one take)
    apply runPrices live agree bill
    intro t running
    obtain ⟨_,⟨_ | n,path⟩,done⟩ := run t running
    · cases path
    have first : d'.step (machine t y b (.args (.fn id) [] (e::es))) =
        some (machine t y ks (.eval e),[]) := by rw [step_live running]; rfl
    exact before ⟨0,.nil _⟩ ⟨n,dropStep first path⟩ done

/-- Bind the original result and the private success flag together. Only
    the original result is available in the successor. -/
theorem shareDirect {q : Scope} {src : Expr} {ns : List Nat} {f : Func} {image : Bool}
    (j tmp : Nat) (fs : List Fee) (code : Choice image (root image ns) src f.body)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (known : ∀ i ∈ ns, q.visible i = true)
    (found : q.table.find? (·.name == f.name) = some f)
    (params : f.params.map Prod.fst = indices image ns) (small : tmp < j)
    (hidden : q.visible tmp = false) (clear : q.clear [some j] = true)
    (inputs : actuals image ns ≠ []) (bill : fs.all q.keepFee = true) (u v : Expr) :
    Fragment q (ScopeAfter q [j,tmp] [j]) (.bind false [some j] (.meter fs src) u)
      (direct image ns f.name j tmp fs v) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    let ks := directFrame j tmp v::b
    let rhs := pricedCall f.name fs (actuals image ns)
    let left := machine s x (.bind [some j] u::a) (.eval (.meter fs src))
    have bind : d.step (machine s x a (.eval (.bind false [some j] (.meter fs src) u))) =
        some (left,[]) := by rw [step_live live]; rfl
    suffices ∃ head, d'.step (machine s y ks (.eval rhs)) = some (head,[]) ∧
        Pair d d' (Resume q (ScopeAfter q [j,tmp] [j]) x y a b u v) left head by
      obtain ⟨_,step,run⟩ := this
      cases pre with
      | true => exact beginBoth bind step run
      | false =>
        have enter : d'.step (machine s y b (.eval (direct image ns f.name j tmp fs v))) =
            some (machine s y ks (.eval rhs),[]) := by rw [step_live live]; rfl
        exact beginBoth bind enter (before ⟨0,.nil _⟩ (.one step) run)
    apply enterDirect (body := f.body) f.name (actuals image ns) inputs live agree bill
    intro t running
    obtain ⟨_,original,actual⟩ := capture active clean agree known
    obtain ⟨env,inputs,path⟩ := Selection.start (d := d') (b := ks) running actual original params
      (by rw [← table]; exact found)
    refine ⟨env,path,?_⟩
    have tree : Tree image (root image ns) src f.body := by
      generalize h : f.body = body at code ⊢
      cases code with
      | choose cond yes no => exact .fork cond yes no
    apply tree.run inputs running
    · intro state valid _ w
      exact finishDirect valid small hidden clear active clean w
    · intro state valid _ l k
      exact before ⟨0,.nil _⟩ (checkFlag valid small (.uint 0) false)
        (Decompiler.High.Outline.Checked.sameReject valid)

end Decompiler.High.Outline.Checked
