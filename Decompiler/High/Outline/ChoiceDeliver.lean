import Decompiler.High.Outline.ChoiceArm

/-!
An effect-only choice needs no new caller binding. A tuple-producing
choice has a private, final result naming the image. Its other results
stay in the original order. Both arms use the same caller continuation.
-/
namespace Decompiler.High.Outline.ImageChoice
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open private covered mem_hide from Decompiler.High.Outline.Results
open private bindResult storeImage returned from Decompiler.High.Outline.Return

inductive Destination where
  | update
  | values (ids : List Nat) (tmp : Nat) (nonempty : ids ≠ []) (separate : tmp ∉ ids)
  | nested (ids : List Nat) (tmp : Nat) (nonempty : ids ≠ []) (separate : tmp ∉ ids) (distinct : ids.Nodup)

namespace Destination

def count : Destination → Nat
  | .update => 0
  | .values ns .. | .nested ns .. => ns.length

def next (q : Scope) : Destination → Scope
  | .update => q
  | .values ns tmp .. => ScopeAfter q (tmp::ns) ns
  | .nested ns .. => ScopeAfter q ns ns

def source (out : Destination) (e u : Expr) : Expr :=
  match out with
  | .update => .seq e u
  | .values ns .. | .nested ns .. => .bind false (ns.map some) e u

def install (out : Destination) (e v : Expr) : Expr :=
  match out with
  | .update => .seq (.setBuffer e) v
  | .values ns tmp .. =>
    .bind false ((ns ++ [tmp]).map some) e (.seq (.setBuffer (.var tmp)) v)
  | .nested ns tmp .. =>
    .bind false (ns.map some) (.bind false ((ns ++ [tmp]).map some) e
      (.seq (.setBuffer (.var tmp)) (yieldValues ns))) v

def left (out : Destination) (u : Expr) (a : List Kont) : List Kont :=
  match out with
  | .update => .next u::a
  | .values ns .. | .nested ns .. => .bind (ns.map some) u::a

def right (out : Destination) (v : Expr) (b : List Kont) : List Kont :=
  match out with
  | .update => .setBuffer::.next v::b
  | .values ns tmp .. => .bind ((ns ++ [tmp]).map some) (.seq (.setBuffer (.var tmp)) v)::b
  | .nested ns tmp .. =>
    .bind ((ns ++ [tmp]).map some) (.seq (.setBuffer (.var tmp)) (yieldValues ns))::
      .bind (ns.map some) v::b

variable {d d' : Document} {s : State} {q : Scope} {x y z : Locals} {m : ByteArray}
  {a b : List Kont} {u v : Expr} {ns : List Nat} {tmp : Nat}

theorem enter {i fees args} (out : Destination) (live : s.isDone = false) (pre : Bool) :
    Segment (language d) (Prepared s y b (out.install (call i fees .buffer args) v) pre) []
      (machine s y (gather i args (out.right v b)) (.eval (Meters fees .buffer))) := by
  cases out with
  | update => exact enterImage live pre
  | values => exact Outline.enter live pre
  | nested ids tmp _ _ _ =>
    let finish := Expr.seq (.setBuffer (.var tmp)) (yieldValues ids)
    let ks := Kont.bind (ids.map some) v::b
    let inner := Expr.bind false ((ids ++ [tmp]).map some) (call i fees .buffer args) finish
    have path := Outline.enter (d := d) (i := i) (y := y) (b := ks) (head := .buffer)
      (prices := fees) (ids := (ids ++ [tmp]).map some) (ns := args) (v := finish) live false
    cases pre with
    | true => exact path
    | false =>
      have openInner : d.step (machine s y b (.eval (.bind false (ids.map some) inner v))) =
          some (machine s y ks (.eval inner),[]) := by rw [step_live live]; rfl
      exact scopes openInner path

/-- Release just the selected arm's private locals. The result values
    survive and are delivered to the caller's actual tuple binding. -/
private theorem leave (live : s.isDone = false) (xs : Locals) (vs : List Scalar) :
    Silent d (machine s (xs++x) (popMany xs a) (.values vs))
      (machine s x a (.values vs)) := by
  induction xs with
  | nil => exact ⟨0,.nil _⟩
  | cons head tail ih =>
    apply Silent.then _ ih
    apply Silent.one
    rw [step_live live]
    rfl

private theorem frame {xs : Locals} (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (bound : xs.map Prod.fst = ns) (nonempty : ns ≠ []) (extra : Scalar) :
    Extension q (ScopeAfter q (tmp::ns) ns) xs (xs ++ [(tmp,extra)]) := by
  refine ⟨rfl,Nat.le_max_left ..,?_,?_,fun h => nonempty (by simp [← bound,h]),?_⟩
  · intro n mem
    apply covered q
    simp [bound] at mem
    exact List.mem_cons_of_mem _ mem
  · intro n mem
    apply covered q
    simpa [bound,or_comm] using mem
  intro old new h n
  simp only [ScopeAfter,LocalTable.get?_empty]
  intro ok
  have visible : (n ∈ q.names ∧ n ∉ tmp::ns) ∨ n ∈ ns := by
    simp only [Scope.visible] at ok
    change (if q.tracks then _ else _) = true at ok
    simpa [Scope.tracks_table active,mem_hide] using ok
  rcases visible with ⟨here,miss⟩|member
  · have prior := h n
    have free : q.visible n = true := by simp [Scope.visible,Scope.tracks_table active,here]
    have oldMiss : n ∉ xs.map Prod.fst := by
      rw [bound]; exact fun mem => miss (List.mem_cons_of_mem _ mem)
    have newMiss : n ∉ (xs ++ [(tmp,extra)]).map Prod.fst := by simpa [bound,or_comm] using miss
    rw [outside oldMiss,outside newMiss]
    rw [LocalTable.get?_of_isEmpty _ n clean] at prior
    exact prior free
  · rw [← bound] at member
    have present : xs.lookup n ≠ none := by
      obtain ⟨item,found,rfl⟩ := List.mem_map.mp member
      exact fun eq => by simpa using List.lookup_eq_none_iff.mp eq item found
    cases hit : xs.lookup n with
    | none => contradiction
    | some w => simp [List.lookup_append,hit]

theorem updateDone (live : s.isDone = false) (xs : Locals) (cnt : Nat) :
    Pair d d' (Resume q q x y a b u v)
      (machine (withMemory s m) (xs++x) (popMany xs (.next u::a)) (.values [.unit]))
      (machine s z (List.replicate cnt (.pop 1) ++ .restore y::.setBuffer::.next v::b)
        (.values [contents m])) := by
  have store : d'.step (machine s y (.setBuffer::.next v::b) (.values [contents m])) =
      some (machine (withMemory s m) y (.next v::b) (.values [.unit]),[]) := by
    rw [step_live live]
    change some (machine (withMemory s ⟨m.data.toList.toArray⟩) y (.next v::b) (.values [.unit]),[]) = _
    simp
  have active : (withMemory s m).isDone = false := live
  have follow (doc : Document) (env ks e) :
      doc.step (machine (withMemory s m) env (.next e::ks) (.values [.unit])) =
        some (machine (withMemory s m) env ks (.eval e),[]) := by rw [step_live active]; rfl
  exact ⟨_,_,(leave active xs _).then (.one (follow d x a u)),
    (returnFrom live _ cnt).then ((Silent.one store).then (.one (follow d' y b v))),
    active,active,.success (.nextExpr (.same q))⟩

theorem valuesDone (live : s.isDone = false) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (nonempty : ns ≠ []) (separate : tmp ∉ ns) (xs : Locals) (cnt : Nat)
    (vs : List Scalar) (width : ns.length = vs.length) :
    Pair d d' (Resume q (ScopeAfter q (tmp::ns) ns) x y a b u v)
      (machine (withMemory s m) (xs++x) (popMany xs (.bind (ns.map some) u::a)) (.values vs))
      (machine s z (List.replicate cnt (.pop 1) ++ .restore y::
        .bind ((ns ++ [tmp]).map some) (.seq (.setBuffer (.var tmp)) v)::b) (.values (vs++[contents m]))) := by
  let lhs := ns.zip vs
  let rhs := lhs ++ [(tmp,contents m)]
  have keys : lhs.map Prod.fst = ns := zip_keys ns vs width
  have bound : (rhs++y).lookup tmp = some (contents m) := by
    rw [show rhs = lhs ++ [(tmp,contents m)] from rfl,List.append_assoc,
      outside (show tmp ∉ lhs.map Prod.fst by rw [keys]; exact separate)]
    simp
  have ext : Extension q (ScopeAfter q (tmp::ns) ns) lhs rhs :=
    frame active clean keys nonempty _
  have running : (withMemory s m).isDone = false := live
  have left := bindResult (d := d) (b := a) (y := x) (v := u) running width nonempty
  have right := bindResult (d := d') (b := b) (y := y) (v := .seq (.setBuffer (.var tmp)) v)
    (ids := ns ++ [tmp]) (vs := vs ++ [contents m]) live (by simp [width]) (by simp)
  have zipped : (ns ++ [tmp]).zip (vs ++ [contents m]) = rhs := by
    rw [List.zip_append width]; rfl
  rw [zipped] at right
  have l : popBlock lhs a = .pop lhs.length::a := by simp [popBlock,ext.nonempty]
  have r : popBlock rhs b = .pop rhs.length::b := by simp [popBlock,rhs]
  rw [show popBlock (ns.zip vs) a = _ from l] at left
  rw [r] at right
  have install := storeImage (d := d') (b := .pop rhs.length::b) (v := v) live bound
  exact ⟨_,_,(leave running xs _).then (.one left),
    (returnFrom live _ cnt).then ((Silent.one right).then install),
    running,running,.success (.grouped ext)⟩

private theorem skipOther {i : Nat} {w : Scalar} (fresh : i ∉ ns) :
    select ((i,w)::x) ns = select x ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.mem_cons,not_or] at fresh
    rw [select_cons,select_cons,ih fresh.2,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm fresh.1)]

private theorem reload {vs : List Scalar} (distinct : ns.Nodup) (size : ns.length = vs.length) :
    select (ns.zip vs ++ x) ns = some vs := by
  induction ns generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons n ns ih =>
    cases vs with
    | nil => contradiction
    | cons w vs =>
      obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
      rw [select_cons,List.zip_cons_cons,List.cons_append,skipOther fresh,ih unique (Nat.succ.inj size)]
      simp

/-- An inner binding is sufficient if no private name is available in
    the caller. Store the image, read the other results in order and
    pop the entire inner scope before touching the caller's names. -/
private theorem scopedReturn {vs : List Scalar} (live : s.isDone = false)
    (separate : tmp ∉ ns) (distinct : ns.Nodup) (size : ns.length = vs.length) :
    Silent d (machine s y (.bind ((ns++[tmp]).map some)
        (.seq (.setBuffer (.var tmp)) (yieldValues ns))::b) (.values (vs++[contents m])))
      (machine (withMemory s m) y b (.values vs)) := by
  let xs := ns.zip vs
  let localEnv := xs ++ [(tmp,contents m)]
  let value := Expr.seq (.setBuffer (.var tmp)) (yieldValues ns)
  let frame := Kont.pop localEnv.length::b
  have start := bindResult (d := d) (b := b) (y := y) (v := value)
    (ids := ns++[tmp]) (vs := vs++[contents m]) live (by simp [size]) (by simp)
  have shape : (ns++[tmp]).zip (vs++[contents m]) = localEnv := by
    rw [List.zip_append size]; rfl
  have pop : popBlock localEnv b = frame := by simp [frame,popBlock,localEnv]
  rw [shape,pop] at start
  have keys : xs.map Prod.fst = ns := zip_keys ns vs size
  have present : (localEnv++y).lookup tmp = some (contents m) := by
    rw [show localEnv = xs ++ [(tmp,contents m)] from rfl,List.append_assoc,
      outside (show tmp ∉ xs.map Prod.fst by rw [keys]; exact separate)]
    simp
  have read : select (localEnv++y) ns = some vs := by
    rw [show localEnv = xs ++ [(tmp,contents m)] from rfl,List.append_assoc]
    exact reload distinct size
  have running : (withMemory s m).isDone = false := live
  apply (Silent.one start).then
  apply (storeImage (v := yieldValues ns) live present).then
  apply (returned running read).then
  exact .one (Selection.pop running y localEnv b vs)

theorem scopedDone (live : s.isDone = false) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (nonempty : ns ≠ []) (separate : tmp ∉ ns) (distinct : ns.Nodup)
    (xs : Locals) (cnt : Nat) (vs : List Scalar) (size : ns.length = vs.length) :
    Pair d d' (Resume q (ScopeAfter q ns ns) x y a b u v)
      (machine (withMemory s m) (xs++x) (popMany xs (.bind (ns.map some) u::a)) (.values vs))
      (machine s z (List.replicate cnt (.pop 1) ++ .restore y::
        .bind ((ns++[tmp]).map some) (.seq (.setBuffer (.var tmp)) (yieldValues ns))::
        .bind (ns.map some) v::b) (.values (vs++[contents m]))) := by
  let add := ns.zip vs
  have keys : add.map Prod.fst = ns := zip_keys ns vs size
  have ext : Extension q (ScopeAfter q ns ns) add add := by
    refine restored (Scope.tracks_table active) clean keys (fun _ h => keys ▸ h) ?_ nonempty
    intro n mem
    rw [← keys] at mem
    obtain ⟨item,found,rfl⟩ := List.mem_map.mp mem
    cases hit : add.lookup item.1 with
    | none => simpa using List.lookup_eq_none_iff.mp hit item found
    | some w => exact ⟨w,rfl,rfl⟩
  have running : (withMemory s m).isDone = false := live
  have l := bindResult (d := d) (b := a) (y := x) (v := u) running size nonempty
  have r := bindResult (d := d') (b := b) (y := y) (v := v) running size nonempty
  have pop (ks : List Kont) : popBlock (ns.zip vs) ks = .pop add.length::ks := by
    simp [popBlock,show ns.zip vs = add from rfl,ext.nonempty]
  rw [pop] at l r
  exact ⟨_,_,(leave running xs _).then (.one l),
    (returnFrom live _ cnt).then ((scopedReturn live separate distinct size).then (.one r)),
    running,running,.success (.grouped ext)⟩

end Destination
end Decompiler.High.Outline.ImageChoice
