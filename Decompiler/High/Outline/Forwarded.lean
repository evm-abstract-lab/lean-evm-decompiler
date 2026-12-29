import Decompiler.High.Outline.Invoke
import Decompiler.High.Flow.ByteValues

/-!
Share the checked slice of a child reply. The original RETURNDATASIZE
is still evaluated once per occurrence, before the pure helper is entered.
The helper receives the actual reply and the observed 256-bit length.
It performs the original copy and exit payments, including the contextual
bounds check. The caller alone invokes RETURN or REVERT.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

namespace Forwarded

structure Costs where
  first : Nat
  second : Nat
  last : Nat
  deriving BEq, Inhabited, Hashable

def fees (c : Costs) (n : Nat) : List Fee :=
  [.fixed c.first,.fixed c.second,.returnRange 3 (.const 0) (.const 0) (.var n) 3,
   .fixed 2,.fixed c.last,.memory 0 (.const 0) (.var n) 0]

private def size := Expr.apply "evm.returndatasize" [] []
private def data := Expr.apply "evm.returndata" [] []

private def slice (bytes : Expr) (n : Nat) :=
  Expr.apply "slice" [] [bytes,.literal (.uint 0),.var n]

def declaration (id : Nat) (c : Costs) : Func :=
  ⟨id,[(0,.number),(1,.bytes)],[.bytes],.meter (fees c 0) (slice (.var 1) 0)⟩

structure Site where
  n : Nat
  action : String
  front : List Fee
  costs : Costs

/-- Propose a signature from the fee shape. Both the occurrence scan
    and the checked replacement compare the complete source term. -/
def parse? (n : Nat) (rhs tail : Expr) : Option Site := do
  let front ← match rhs with
    | .apply "evm.returndatasize" [] [] => some []
    | .meter fs (.apply "evm.returndatasize" [] []) => some fs
    | _ => none
  let .meter [.fixed a,.fixed b,.returnRange ..,.fixed 2,.fixed z,.memory ..]
    (.apply name [] [_]) := tail | none
  guard (name == "return" || name == "revert")
  return ⟨n,name,front,⟨a,b,z⟩⟩

private def exit (p : Site) :=
  Expr.meter (fees p.costs p.n) (.apply p.action [] [slice data p.n])

def source (p : Site) := Expr.bind false [some p.n] (Meters p.front size) (exit p)

def replacement (p : Site) (id : Nat) :=
  Expr.apply p.action [] [.invoke id [Meters p.front size,data]]

def next (q : Scope) (p : Site) := afterImage q [⟨some p.n,[],size⟩]

variable {q : Scope} {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
    {resume : Machine → Machine → Prop} {u v : Expr}

private def readSize := Control.args (.prim "evm.returndatasize" []) [] []

private theorem executeSize (live : s.isDone = false) (env : Locals) (ks : List Kont) :
    d.step (machine s env ks readSize) =
      afterNative (machine s env ks readSize) "evm.returndatasize" (native "evm.returndatasize" [] s) := by
  rw [step_live live]
  rfl

private theorem observeSize (live : s.isDone = false)
    (after : ∀ (t : State) (n : UInt256), t.isDone = false → t.callStack = [] →
      Pair d d' resume (machine t x a (.values [.uint n])) (machine t y b (.values [.uint n]))) :
    Pair d d' resume (machine s x a (.eval size)) (machine s y b (.eval size)) := by
  have start (doc env ks) : Document.step doc (machine s env ks (.eval size)) =
      some (machine s env ks readSize,[]) := by rw [step_live live]; rfl
  apply before (.one (start d x a)) (.one (start d' y b))
  cases stack : s.callStack with
  | cons frame tail =>
    apply stuck
    · exact live
    · exact live
    rw [executeSize live]
    have bad : native "evm.returndatasize" [] s = none := by
      cases s; simp only at stack; subst_vars; rfl
    rw [bad]; rfl
  | nil =>
    have running : s.halt = .Running := by
      cases h : s.halt <;> simp_all [State.isDone,State.isHalted,State.isRunning]
    let input := {s with stack := []}
    let op := Operation.RETURNDATASIZE
    let cost := Gas.baseCost s.fork op
    let n := UInt256.ofNat s.returnData.size
    let t := (deduct input cost).replaceStackAndIncrPC [n]
    have result : native "evm.returndatasize" [] s =
        collect op (applyOperation op input) (observeExit (applyOperation op input)) := by
      cases s; simp only at stack running; subst_vars; rfl
    have execution : applyOperation op input = if cost ≤ s.gasAvailable then t else fault input := by
      unfold applyOperation
      by_cases paid : cost ≤ s.gasAvailable
      · rw [dite_eq_left (show Gas.baseCost input.fork op ≤ input.gasAvailable from paid),ite_eq_left paid]
        rfl
      · rw [dite_eq_right (show ¬ Gas.baseCost input.fork op ≤ input.gasAvailable from paid),ite_eq_right paid]
        rfl
    rw [execution] at result
    split at result
    · have alive : t.isRunning = true := by
        change s.isRunning = true
        simp [State.isRunning,running]
      have top : t.callStack = [] := stack
      have ok : t.isDone = false := live
      rw [show observeExit t = [] by simp [observeExit,ok]] at result
      have got : collect op t [] = some ({t with stack := []},[.uint n],[]) := by
        unfold collect
        simp only [top,List.isEmpty_nil,alive,Bool.true_and,ite_true]
        rfl
      rw [got] at result
      have good (doc env ks) : Document.step doc (machine s env ks readSize) =
          some (machine {t with stack := []} env ks (.values [.uint n]),[]) := by
        rw [executeSize live,result]
        simp only [afterNative,top]
        rfl
      exact before (.one (good d x a)) (.one (good d' y b)) (after _ n ok top)
    · have top : (fault input).callStack = [] := stack
      have no : (fault input).isRunning = false := rfl
      have done : (fault input).isDone = true := by simp [State.isDone,State.isHalted,no,top]
      have bad : collect op (fault input) (observeExit (fault input)) =
          some (fault input,[],observeExit (fault input)) := by simp [collect,top,no]
      rw [bad] at result
      have out (doc env ks) : Document.step doc (machine s env ks readSize) =
          some (machine (fault input) env ks (.values []),observeExit (fault input)) := by
        rw [executeSize live,result]
        change some (machine (fault input) env ks (if (fault input).callStack.isEmpty then .values []
          else .child "evm.returndatasize"),observeExit (fault input)) = _
        rw [top]; rfl
      exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit (out d x a) (out d' y b) done done⟩

private def SameCharge (x y : Locals) (f g : Fee) : Prop :=
  ∀ st : State, ∃ t, charge x st f = some t ∧ charge y st g = some t ∧
    t.returnData = st.returnData ∧ t.callStack = st.callStack

private inductive Schedule (x y : Locals) : List Fee → List Fee → Prop where
  | nil : Schedule x y [] []
  | cons {f g fs gs} : SameCharge x y f g → Schedule x y fs gs → Schedule x y (f::fs) (g::gs)

private theorem paid (s : State) (cost words : Nat) :
    (pay s cost words).returnData = s.returnData ∧ (pay s cost words).callStack = s.callStack := by
  unfold pay
  split <;> exact ⟨rfl,rfl⟩

private theorem fixed (n : Nat) : SameCharge x y (.fixed n) (.fixed n) :=
  fun s => ⟨_,rfl,rfl,paid s n s.activeWords.toNat⟩

private theorem feesMatch (c : Costs) {i j n}
    (left : Operand.resolve x (.var i) = some (UInt256.toNat n))
    (right : Operand.resolve y (.var j) = some n.toNat) :
    Schedule x y (fees c i) (fees c j) := by
  refine .cons (fixed _) (.cons (fixed _) (.cons ?_ (.cons (fixed _) (.cons (fixed _) (.cons ?_ .nil)))))
  · intro st
    have fits : MachineState.activeWordsAfter st.activeWords.toNat 0 n.toNat < UInt256.size :=
      Bytes.bound _ 0 n st.activeWords.val.isLt
    rw [charge_returnRange (p := 0) (off := 0) rfl rfl left fits,
      charge_returnRange (p := 0) (off := 0) rfl rfl right fits]
    refine ⟨_,rfl,rfl,?_⟩
    split
    · exact ⟨rfl,rfl⟩
    · exact paid ..
  · intro st
    have fits : MachineState.activeWordsAfter st.activeWords.toNat 0 n.toNat < UInt256.size :=
      Bytes.bound _ 0 n st.activeWords.val.isLt
    have check (env k) (ok : Operand.resolve env (.var k) = some n.toNat) :
        Fee.quote env st.activeWords.toNat (.memory 0 (.const 0) (.var k) 0) =
          some (MachineState.memExpansionDelta st.activeWords.toNat 0 n.toNat,
            MachineState.activeWordsAfter st.activeWords.toNat 0 n.toNat) := by
      simp only [Fee.quote,ok,show Operand.resolve env (.const 0) = some 0 from rfl]
      simp [guard,fits]
    exact ⟨_,charge_of_quote (check _ _ left),charge_of_quote (check _ _ right),paid ..⟩

private theorem runFees {fs gs} (live : s.isDone = false)
    (ok : Schedule x y fs gs)
    (after : ∀ t : State, t.isDone = false → t.returnData = s.returnData → t.callStack = s.callStack →
      Pair d d' resume (machine t x a (.eval u)) (machine t y b (.eval v))) :
    Pair d d' resume (machine s x a (.eval (.meter fs u))) (machine s y b (.eval (.meter gs v))) := by
  induction ok generalizing s with
  | nil =>
    apply before _ _ (after s live rfl rfl) <;> apply Silent.one <;> rw [step_live live] <;> rfl
  | @cons f g fs gs cost _ ih =>
    obtain ⟨t,l,r,reply,stack⟩ := cost s
    have step (doc env ks e price prices) (ok : charge env s price = some t) :
        Document.step doc (machine s env ks (.eval (.meter (price::prices) e))) =
          some (machine t env ks (.eval (.meter prices e)),observeExit t) := by
      rw [step_live live]
      change (do let st ← charge env s price
                 some (machine st env ks (.eval (.meter prices e)),observeExit st)) = _
      rw [ok]; rfl
    have lo := step d x a u _ fs l
    have hi := step d' y b v _ gs r
    cases done : t.isDone with
    | true => exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit lo hi done done⟩
    | false =>
      rw [show observeExit t = [] by simp [observeExit,done]] at lo hi
      exact before (.one lo) (.one hi) (ih done fun z h rd st => after z h (rd.trans reply) (st.trans stack))

private def Eval (d : Document) (s : State) (env : Locals) (e : Expr) (val : Scalar) :=
  ∀ ks, Silent d (machine s env ks (.eval e)) (machine s env ks (.values [val]))

private theorem reply (live : s.isDone = false) (top : s.callStack = []) :
    Eval d s x data (contents s.returnData) := by
  intro ks
  have enter : d.step (machine s x ks (.eval data)) =
      some (machine s x ks (.args (.prim "evm.returndata" []) [] []),[]) := by rw [step_live live]; rfl
  apply (Silent.one enter).then
  apply Silent.one
  rw [step_live live]
  change some (machine s x ks (if s.callStack.isEmpty then .values [contents s.returnData]
    else .child "evm.returndata"),[]) = _
  rw [top]; rfl

private theorem variableValue {i val} (live : s.isDone = false) (hit : x.lookup i = some val) :
    Eval d s x (.var i) val := by
  intro ks
  apply Silent.one
  rw [step_live live]
  change (do let v ← x.lookup i
             some (machine s x ks (.values [v]),[])) = _
  rw [hit]; rfl

private theorem argument {e w} (live : s.isDone = false) (target : Target)
    (args : List Scalar) (rest : List Expr) (get : Eval d s x e w) :
    Silent d (machine s x a (.args target args (e::rest)))
      (machine s x a (.args target (w::args) rest)) := by
  let k := Kont.collect target args rest
  have begin : d.step (machine s x a (.args target args (e::rest))) =
      some (machine s x (k::a) (.eval e),[]) := by rw [step_live live]; rfl
  have put : d.step (machine s x (k::a) (.values [w])) =
      some (machine s x a (.args target (w::args) rest),[]) := by rw [step_live live]; rfl
  exact (Silent.one begin).then ((get _).then (.one put))

private def readySlice (bytes count : Scalar) :=
  Control.args (.prim "slice" []) [count,.uint 0,bytes] []

private theorem prepare {i bytes count} (live : s.isDone = false) (get : Eval d s x u bytes)
    (amount : x.lookup i = some count) :
    Silent d (machine s x a (.eval (slice u i))) (machine s x a (readySlice bytes count)) := by
  let t := Target.prim "slice" []
  have begin : d.step (machine s x a (.eval (slice u i))) =
      some (machine s x a (.args t [] [u,.literal (.uint 0),.var i]),[]) := by rw [step_live live]; rfl
  apply (Silent.one begin).then
  apply (argument live t _ _ get).then
  have zero : Eval d s x (.literal (.uint 0)) (.uint 0) := by
    intro ks; apply Silent.one; rw [step_live live]; rfl
  apply (argument live t _ _ zero).then
  exact argument live t _ _ (variableValue live amount)

private theorem computeSlice (live : s.isDone = false) (bs n : Scalar) (env : Locals) (ks : List Kont) :
    d.step (machine s env ks (readySlice bs n)) =
      (do let vs ← pureValues "slice" [] [bs,.uint 0,n]
          some (machine s env ks (.values vs),[])) := by
  rw [step_live live]
  rfl

private def params (n : UInt256) (bytes : ByteArray) : Locals := [(0,.uint n),(1,contents bytes)]
private def pending (p : Site) := Kont.collect (.prim p.action []) [] []

private theorem finish (p : Site) (n : UInt256) (live : s.isDone = false) (top : s.callStack = [])
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true) :
    Pair d d' (Resume q (next q p) x y a b u v)
      (machine s ((p.n,.uint n)::x) (.pop 1::a) (.eval (.apply p.action [] [slice data p.n])))
      (machine s (params n s.returnData) (.restore y::pending p::b) (.eval (slice (.var 1) 0))) := by
  let t := Target.prim p.action []
  let old := (p.n,Scalar.uint n)::x
  let inside := params n s.returnData
  let bytes := contents s.returnData
  have op : d.step (machine s old (.pop 1::a) (.eval (.apply p.action [] [slice data p.n]))) =
      some (machine s old (.pop 1::a) (.args t [] [slice data p.n]),[]) := by rw [step_live live]; rfl
  have take : d.step (machine s old (.pop 1::a) (.args t [] [slice data p.n])) =
      some (machine s old (pending p::.pop 1::a) (.eval (slice data p.n)),[]) := by rw [step_live live]; rfl
  have len : old.lookup p.n = some (.uint n) := by simp [old,List.lookup]
  have actual : inside.lookup 1 = some bytes := rfl
  apply before ((Silent.one op).then ((Silent.one take).then (prepare live (reply live top) len)))
    (prepare live (variableValue live actual) (show inside.lookup 0 = some (.uint n) from rfl))
  cases result : pureValues "slice" [] [bytes,.uint 0,.uint n] with
  | none =>
    apply stuck
    · exact live
    · exact live
    rw [computeSlice live,result]; rfl
  | some vs =>
    obtain ⟨val,rfl⟩ := single_value (op := "slice") (fs := []) rfl result
    have yes (doc env ks) : Document.step doc (machine s env ks (readySlice bytes (.uint n))) =
        some (machine s env ks (.values [val]),[]) := by rw [computeSlice live,result]; rfl
    let ls : List Line := [⟨some p.n,[],size⟩]
    have completed : Completion q (next q p) [(p.n,.uint n)] [] :=
      imageCompletion (ls := ls) active clean rfl
    exact ⟨_,_,.one (yes d _ _), (Silent.one (yes d' _ _)).then (returnFrom live [val] 0),
      live,live,.success (.operand completed)⟩

private def waiting (id : Nat) := Kont.collect (.fn id) [] [data]

private theorem enter (p : Site) (id : Nat) (live : s.isDone = false) (pre : Bool) :
    Segment (language d) (Prepared s y b (replacement p id) pre) []
      (machine s y (waiting id::pending p::b) (.eval (Meters p.front size))) := by
  let t := Target.prim p.action []
  let first := Meters p.front size
  let call := Expr.invoke id [first,data]
  have start : d.step (Prepared s y b (replacement p id) pre) =
      some (machine s y b (.args t [] [call]),[]) := by
    cases pre <;> rw [Prepared] <;> exact (step_live live).trans rfl
  have take : d.step (machine s y b (.args t [] [call])) =
      some (machine s y (pending p::b) (.eval call),[]) := by rw [step_live live]; rfl
  have invoke : d.step (machine s y (pending p::b) (.eval call)) =
      some (machine s y (pending p::b) (.args (.fn id) [] [first,data]),[]) := by rw [step_live live]; rfl
  have read : d.step (machine s y (pending p::b) (.args (.fn id) [] [first,data])) =
      some (machine s y (waiting id::pending p::b) (.eval first),[]) := by rw [step_live live]; rfl
  exact scopes start (scopes take (scopes invoke ⟨0,Steps.one read⟩))

private theorem invoke (id : Nat) (c : Costs) (n : UInt256) (live : s.isDone = false) (top : s.callStack = [])
    (found : d.functions.find? (·.name == id) = some (declaration id c)) :
    Silent d (machine s y (waiting id::b) (.values [.uint n]))
      (machine s (params n s.returnData) (.restore y::b) (.eval (declaration id c).body)) := by
  let bs := contents s.returnData
  have collect : d.step (machine s y (waiting id::b) (.values [.uint n])) =
      some (machine s y b (.args (.fn id) [.uint n] [data]),[]) := by rw [step_live live]; rfl
  have call : d.step (machine s y b (.args (.fn id) [bs,.uint n] [])) =
      some (machine s (params n s.returnData) (.restore y::b) (.eval (declaration id c).body),[]) := by
    rw [step_live live]
    change (do
      let f ← d.functions.find? (fun (f : Func) => f.name == id)
      guard (f.params.length == 2)
      let args := (f.params.map Prod.fst).zip [Scalar.uint n,bs]
      some (machine s args (.restore y::b) (.eval f.body),[])) = _
    rw [found]; rfl
  exact (Silent.one collect).then ((argument live _ _ _ (reply live top)).then (.one call))

/-- A successful read supplies the length to the new helper. Paying the
    contextual fees preserves the reply, so the captured bytes agree with
    the old, later read. A failed payment halts at the same checkpoint. -/
theorem share (p : Site) (id : Nat) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (bill : p.front.all q.keepFee = true)
    (found : q.table.find? (·.name == id) = some (declaration id p.costs)) (u v : Expr) :
    Fragment q (next q p) (source p) (replacement p id) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    let first := Meters p.front size
    let left := machine s x (.bind [some p.n] (exit p)::a) (.eval first)
    let right := machine s y (waiting id::pending p::b) (.eval first)
    have start : d.step (machine s x a (.eval (source p))) = some (left,[]) := by
      rw [step_live live]; rfl
    have begin : Segment (language d') (Prepared s y b (replacement p id) pre) [] right :=
      enter p id live pre
    have same : Pair d d' (Resume q (next q p) x y a b u v) left right := by
      apply firstPrices live agree bill
      intro t running
      apply observeSize running
      intro z n ok top
      have old := letStep (d := d) (x := x) (n := p.n) (a := a) (v := exit p) ok (.uint n)
      have new := invoke (d := d') (y := y) (b := pending p::b)
        id p.costs n ok top (by rw [← table]; exact found)
      apply before (.one old) new
      have read : Operand.resolve ((p.n,Scalar.uint n)::x) (.var p.n) = some n.toNat := by
        simp [Operand.resolve,List.lookup,Scalar.numeric]
      have arg : Operand.resolve (params n z.returnData) (.var 0) = some n.toNat := rfl
      apply runFees ok (feesMatch p.costs read arg)
      intro st alive bytes stack
      rw [← bytes]
      exact finish p n alive (stack.trans top) active clean
    obtain ⟨_,_,⟨_,xs⟩,⟨n,ys⟩,result⟩ := same
    obtain ⟨m,init⟩ := begin
    exact ⟨_,_,⟨_,Steps.cons start xs⟩,⟨n+m,by simpa only [Nat.add_succ,List.nil_append] using init.append ys⟩,result⟩

end Forwarded
end Decompiler.High.Outline
