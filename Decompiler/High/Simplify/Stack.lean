import Decompiler.High.Simplify.Code

/-!
Correspondence of the two continuation stacks, including user-visible
mutation. A dropped let has a pop frame on only the old machine. A
simultaneous mutable tuple introduces the same set of named entries on
both sides. Assignments may target an outer register through both kinds
of frames.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow

/- Characterize the fixed language's private update function by the
   public transition and the two lookup equations. -/
structure Update where
  run : Nat → Scalar → Locals → Option Locals
  step : ∀ d s env ks id v, transition d (machine s env (.assign id::ks) (.values [v])) =
    (run id v env).bind (fun after => some (machine s after ks (.values [.unit]),[]))
  nil : ∀ id v, run id v [] = none
  cons : ∀ id v k old rest, run id v ((k,old)::rest) =
    if id == k then some ((k,v)::rest) else (do return (k,old)::(← run id v rest))

def update : Update := by
  refine ⟨?fn,?step,?nil,?cons⟩
  case step => intros; rfl
  case nil => intros; rfl
  case cons => intros; rfl

private theorem otherNames {n v env after} (write : update.run n v env = some after)
    {m} (diff : m ≠ n) : env.lookup m = after.lookup m := by
  induction env generalizing after with
  | nil => rw [update.nil] at write; contradiction
  | cons x xs ih =>
    obtain ⟨k,y⟩ := x
    rw [update.cons] at write
    split at write
    · rename_i eq
      obtain rfl := eq_of_beq eq
      cases write
      simp [List.lookup,beq_eq_false_iff_ne.mpr diff]
    · cases sub : update.run n v xs with
      | none => simp [sub] at write
      | some rest =>
        simp [sub] at write
        subst after
        simp [List.lookup,ih sub]

private theorem writePrefix {n v tail after} (xs : Locals)
    (write : update.run n v (xs++tail) = some after) :
    (∃ ys : Locals, ys.map Prod.fst = xs.map Prod.fst ∧ after = ys ++ tail ∧
      ∀ env, update.run n v (xs++env) = some (ys++env)) ∨
    (∃ rest, update.run n v tail = some rest ∧ after = xs ++ rest ∧
      ∀ env more, update.run n v env = some more → update.run n v (xs++env) = some (xs++more)) := by
  induction xs generalizing after with
  | nil => exact .inr ⟨_,write,rfl,fun _ _ eq => eq⟩
  | cons x xs ih =>
    obtain ⟨k,y⟩ := x
    rw [List.cons_append,update.cons] at write
    split at write
    · rename_i eq
      cases write
      exact .inl ⟨(k,v)::xs,rfl,rfl,fun env => by rw [List.cons_append,update.cons,ite_eq_left eq]; rfl⟩
    · rename_i diff
      cases sub : update.run n v (xs++tail) with
      | none => simp [sub] at write
      | some rest =>
        simp [sub] at write
        subst after
        rcases ih sub with ⟨ys,shape,rfl,f⟩|⟨more,next,rfl,g⟩
        · refine .inl ⟨(k,y)::ys,by simp [shape],rfl,?_⟩
          intro e
          rw [List.cons_append,update.cons,ite_eq_right diff,f]; rfl
        · refine .inr ⟨more,next,rfl,?_⟩
          intro e result h
          rw [List.cons_append,update.cons,ite_eq_right diff,g e result h]; rfl

inductive Direct : Target → Prop where
  | tuple : Direct .tuple
  | prim {op fs} : Direct (.prim op fs)

inductive Frame (q : Scope) : Kont → Kont → Prop where
  | bind {ns a b} : q.clear ns = true → Code (q.extend (ns.filterMap id)) a b → Frame q (.bind ns a) (.bind ns b)
  | bindFlag {flag n a b} : q.limit ≤ flag → q.limit ≤ n → Code (q.withFlag flag n) a b →
      Frame q (.bind [some flag,none] (.bind false [some n] (flagWord flag) a))
        (.bind [some flag,none] b)
  | dropResult {n u v} : q = {} → Code (Scope.hide n) u v →
      Frame q (.bind [some n] u) (.next v)
  | assign {n} : q.limit ≤ n → Frame q (.assign n) (.assign n)
  | setBuffer : Frame q .setBuffer .setBuffer
  | next {a b} : Code q a b → Frame q (.next a) (.next b)
  | choose {a b u v} : Code q a b → Code q u v → Frame q (.choose a u) (.choose b v)
  | collect {t rev es es'} : Direct t → Codes q es es' →
      Frame q (.collect t rev es) (.collect t rev es')
  | leave : Frame q .leave .leave
  | loop {a b} : Code q a b →
      Frame q (.boundary (.repeatBody a)) (.boundary (.repeatBody b))

/-- The passing arm of a short-circuit test returns a Boolean where the
    original branch returned unit. Pair the choice with its consumer so
    neither result can ever be used by a different continuation. -/
def guardChoice (pass : Bool) (skip : Scalar) (exit : Expr) : Kont :=
  if pass then .choose (.literal skip) exit else .choose exit (.literal skip)

/-- The original arm returns all its slots to the old binding.
    Its new continuation receives exactly the selected slots. -/
inductive ResultFrame (o : Omissions) : Kept → Kont → Kont → Prop where
  | gone {ns : List (Option Nat)} {u v} : ns.filterMap id ≠ [] →
      Code (o.hide (ns.filterMap id)).scope u v →
      ResultFrame o .neither (.bind ns u) (.next v)
  | part {n m first u v} : Code (o.single n m first).scope u v →
      ResultFrame o (.one first) (.bind [some n,some m] u) (.bind [some (Kept.select first n m)] v)

structure Pending where
  outer : Omissions
  kind : Kept
  fromFrame : Kont
  toFrame : Kont
  valid : ResultFrame outer kind fromFrame toFrame
  pops : List Nat := []

def Pending.left (p : Pending) (a : List Kont) :=
  p.pops.map Kont.pop ++ p.fromFrame::a

def Pending.right (p : Pending) (b : List Kont) :=
  p.pops.map Kont.pop ++ p.toFrame::b

def Pending.enter (p : Pending) (k : Nat) : Pending :=
  {p with pops := k::p.pops}

/-- A nonlocal transfer leaves both arms without binding a result. -/
inductive Landing : Kept → Control → Control → Prop where
  | gone (vs) : Landing .neither (.values vs) (.values [.unit])
  | part (first : Bool) (x y) : Landing (.one first) (.values [x,y]) (.values [Kept.select first x y])
  | escape (k : Kept) (vs) : Landing k (.transfer vs) (.transfer vs)

inductive Leading (q : Scope) (keep : Kept) : Kont → Kont → Prop where
  | bind {ns u v} : Finish q keep u v → Leading q keep (.bind ns u) (.bind ns v)
  | choose {u v a b} : Finish q keep u v → Finish q keep a b → Leading q keep (.choose u a) (.choose v b)
  | next {u v} : Finish q keep u v → Leading q keep (.next u) (.next v)

inductive Stacks (decls : List Func) : Scope → Locals → Locals → List Kont → List Kont → Prop where
  | empty {checkNames} : Stacks decls {table := decls,checkNames} [] [] [] []
  | push {q x y a b k l} : Stacks decls q x y a b → Frame q k l →
      Stacks decls q x y (k::a) (l::b)
  | leading {x y a b k l} (p : Pending) (front : Locals) :
      Stacks decls p.outer.scope x y a b → front.length = p.pops.sum → Leading p.outer.scope p.kind k l →
      Stacks decls p.outer.scope (front++x) (front++y) (k::p.left a) (l::p.right b)
  | guard {q x y a b e e' u v} (pass : Bool) :
      Stacks decls q x y a b → Code q e e' → Code q u v →
      Stacks decls q x y (guardChoice pass .unit e:: .next u::a)
        (guardChoice pass (.boolean pass) e':: .next v::b)
  /-- Only the counter is mutable across the back edge. The suspended
      source result never escapes to the target. -/
  | counter {p : Counter} {n x y a b u v} (w : Scalar) :
      Stacks decls {} x y a b → p.Checked → Code p.scope p.body p.body →
      Code (Scope.hide n) u v →
      Stacks decls {} ((p.index,w)::x) ((p.index,w)::y)
        (p.frame p.original (.pop 1::.bind [some n] u::a))
        (p.advanceFrame (.pop 1::.next v::b))
  | block {q x y a b} (xs : Locals) : Stacks decls q x y a b → (∀ n ∈ xs.map Prod.fst, q.limit ≤ n) →
      Stacks decls (q.extend (xs.map Prod.fst)) (xs++x) (xs++y) (.pop xs.length::a) (.pop xs.length::b)
  | remove {q : Scope} {x y a b n v e} :
      Stacks decls q x y a b → q.limit ≤ n → simple n e = true → compute y e = some v →
      Stacks decls (q.define n e) ((n,v)::x) y (.pop 1::a) b

  /-- A tuple hidden by fusion still has a single source pop. -/
  | hidden {q next x y a b xs} : Stacks decls q x y a b → Extension q next xs [] →
      Stacks decls next (xs++x) y (.pop xs.length::a) b
  | fragment {q next x y a b xs ys} : Stacks decls q x y a b → Extension q next xs ys →
      Stacks decls next (xs++x) (ys++y) (popMany xs a) (popBlock ys b)
  | grouped {q next x y a b xs ys} : Stacks decls q x y a b → Extension q next xs ys →
      Stacks decls next (xs++x) (ys++y) (.pop xs.length::a) (.pop ys.length::b)
  /-- Two nested immutable blocks share a single target tuple binding. -/
  | twoBlocks {q next x y a b xs ys} (n m : Nat) :
      Stacks decls q x y a b → Extension q next xs ys → xs.length = n + m →
      Stacks decls next (xs++x) (ys++y) (.pop n:: .pop m::a) (.pop ys.length::b)

namespace Stacks
variable {decls : List Func} {q : Scope} {x y : Locals} {a b : List Kont}

theorem retainBlocks {xs ys left right} (stack : Stacks decls {} x y a b)
    (path : LocalScopes x y a b xs ys left right) : Stacks decls {} xs ys left right := by
  induction path with
  | base => exact stack
  | push vs _ ih => exact .block vs ih (fun _ _ => Nat.zero_le _)

theorem library (stack : Stacks decls q x y a b) : q.table = decls := by
  induction stack with
  | empty => rfl
  | counter _ _ _ _ _ ih | leading _ _ _ _ _ ih => exact ih
  | push _ _ ih | guard _ _ _ _ ih | remove _ _ _ _ ih => exact ih
  | block xs _ _ ih => exact (Scope.extend_table ..).trans ih
  | hidden _ valid ih | fragment _ valid ih | grouped _ valid ih | twoBlocks _ _ _ valid _ ih =>
    exact valid.table.trans ih

theorem agree (stack : Stacks decls q x y a b) : q.agree x y := by
  induction stack with
  | empty => exact Scope.start _ _
  | leading _ xs _ _ _ ih => exact Omissions.prepend ih xs
  | @counter p _ _ _ _ _ _ _ w _ _ _ _ ih =>
    exact ih.push [(p.index,w)] (fun _ _ => Nat.zero_le _)
  | push _ _ ih | guard _ _ _ _ ih => exact ih
  | block xs _ safe ih => exact ih.push xs safe
  | remove _ safe simple read ih => exact ih.define safe simple read
  | hidden _ valid ih | fragment _ valid ih | grouped _ valid ih | twoBlocks _ _ _ valid _ ih =>
    exact valid.agrees _ _ ih

private theorem untouched (n : Nat) (v : Scalar) (xs env : Locals)
    (absent : n ∉ xs.map Prod.fst) : update.run n v (xs ++ env) =
      (update.run n v env).map (xs ++ ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k,w⟩ := x
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    rw [List.cons_append,update.cons,ite_eq_right (mt eq_of_beq absent.1),ih absent.2]
    cases update.run n v env <;> rfl

theorem assign {n v next} (stack : Stacks decls q x y a b) (safe : q.limit ≤ n)
    (write : update.run n v x = some next) :
    ∃ after, update.run n v y = some after ∧ Stacks decls q next after a b := by
  induction stack generalizing next with
  | empty => rw [update.nil] at write; contradiction
  | push _ pair ih =>
    obtain ⟨after,put,rest⟩ := ih safe write
    exact ⟨after,put,.push rest pair⟩
  | leading p xs prev len step ih =>
    rcases writePrefix xs write with ⟨ys,same,rfl,put⟩|⟨rest,next,rfl,f⟩
    · have size : ys.length = xs.length := by simpa using congrArg List.length same
      exact ⟨_,put _,.leading p ys prev (size.trans len) step⟩
    · obtain ⟨_,put,h⟩ := ih safe next
      exact ⟨_,f _ _ put,.leading p xs h len step⟩
  | guard pass _ arm body ih =>
    obtain ⟨after,put,rest⟩ := ih safe write
    exact ⟨after,put,.guard pass rest arm body⟩
  | @counter p _ left _ _ _ _ _ w bottom gate body tail ih =>
    rw [update.cons] at write
    cases hit : n == p.index with
    | true =>
      rw [hit,ite_eq_left rfl] at write
      cases write
      refine ⟨_,?_,.counter v bottom gate body tail⟩
      rw [update.cons,hit,ite_eq_left rfl]
    | false =>
      rw [hit,ite_eq_right (by decide)] at write
      cases old : update.run n v left with
      | none => simp [old] at write
      | some xs =>
        simp [old] at write
        subst next
        obtain ⟨ys,put,more⟩ := ih safe old
        refine ⟨(p.index,w)::ys,?_,.counter w more gate body tail⟩
        simp [update.cons,hit,put]
  | block xs _ bound ih =>
    rw [Scope.extend_limit] at safe
    rcases writePrefix xs write with ⟨ys,same,rfl,put⟩|⟨rest,next,rfl,f⟩
    · have len : xs.length = ys.length := by simpa using congrArg List.length same.symm
      refine ⟨_,put _,?_⟩
      rw [len,← same]
      exact .block ys (by assumption) (by rw [same]; exact bound)
    · obtain ⟨_,put,h⟩ := ih safe next
      exact ⟨_,f _ _ put,.block xs h bound⟩
  | @remove prev old new ks ls id val e _ fresh pure read ih =>
    have gt : id < n := safe
    rw [update.cons,ite_eq_right (mt eq_of_beq (Nat.ne_of_gt gt))] at write
    cases sub : update.run n v old with
    | none => simp [sub] at write
    | some rest =>
      simp [sub] at write
      subst next
      obtain ⟨after,put,rel⟩ := ih (by omega) sub
      have keep := compute_congr (fun k (less : k < id) =>
        otherNames put (show k ≠ n by omega)) _ pure
      exact ⟨after,put,.remove rel fresh pure (keep.symm.trans read)⟩

  | @hidden prev current old new ks ls xs _ ext ih
  | @fragment prev current old new ks ls xs ys _ ext ih
  | @grouped prev current old new ks ls xs ys _ ext ih
  | @twoBlocks prev current old new ks ls xs ys i j _ ext len ih =>
    have absent (zs : Locals) (low : ∀ z ∈ zs.map Prod.fst, z < current.limit) :
        n ∉ zs.map Prod.fst := fun hit => Nat.not_lt.mpr safe (low n hit)
    rw [untouched n v xs old (absent xs ext.left)] at write
    obtain ⟨rest,put,rfl⟩ := Option.map_eq_some_iff.mp write
    obtain ⟨after,changed,stack⟩ := ih (Nat.le_trans ext.grows safe) put
    first
    | exact ⟨after,changed,.hidden stack ext⟩
    | refine ⟨ys ++ after,?_,?_⟩
      · rw [untouched n v ys new (absent ys ext.right),changed]; rfl
      · first
        | exact .fragment stack ext
        | exact .grouped stack ext
        | exact .twoBlocks i j stack ext len

end Stacks
end Decompiler.High.Simplify
