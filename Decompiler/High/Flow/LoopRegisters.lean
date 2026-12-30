import Decompiler.High.Flow.LoopValues

namespace Decompiler.High.Flow.Loops
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

/-- Characterize the local updater through the public transition law. The
    two list equations below are checked against the actual assignment step. -/
private structure Updater where
  run : Nat → Scalar → Locals → Option Locals
  step : ∀ d s env ks id v, transition d (machine s env (.assign id::ks) (.values [v])) =
    (run id v env).bind (fun after => some (machine s after ks (.values [.unit]),[]))
  nil : ∀ id v, run id v [] = none
  cons : ∀ id v k old rest, run id v ((k,old)::rest) =
    if id == k then some ((k,v)::rest) else (do return (k,old)::(← run id v rest))

private def updater : Updater := by
  refine ⟨?update,?call,?nil,?cons⟩
  case call => intro d s env ks n v; rfl
  case nil => intros; rfl
  case cons => intros; rfl

private abbrev put := updater.run

private theorem putAt (pre : Locals) (n : Nat) (old newValue : Scalar) (tail : Locals)
    (unshadowed : n ∉ pre.map Prod.fst) :
    put n newValue (pre++(n,old)::tail) = some (pre++(n,newValue)::tail) := by
  induction pre with
  | nil => simp [put,updater.cons]
  | cons head pre ih =>
    obtain ⟨id,value⟩ := head
    have ne : n ≠ id := by rintro rfl; simp at unshadowed
    have absent : n ∉ pre.map Prod.fst := fun h => unshadowed (List.mem_cons_of_mem _ h)
    simp only [List.cons_append,put,updater.cons,show (n == id) = false from beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false,ih absent]
    rfl

private theorem putStep {d : Document} {src s env ks n v next} (r : Ready src s) (ok : put n v env = some next) :
    d.step (machine s env (.assign n::ks) (.values [v])) = some (machine s next ks (.values [.unit]),[]) := by
  apply liveStep r
  change updater.run n v env = some next at ok
  rw [updater.step,ok]; rfl

/-- A parallel copy can finish in a normal continuation or at an
    ordinary loop backedge. The final operation runs after all writes. -/
def updatesThen (after : Expr) : List Nat → List Nat → Expr
  | n::ns,t::ts => .seq (.assign n (.var t)) (updatesThen after ns ts)
  | _,_ => after

abbrev updates := updatesThen .nextIter

theorem readAt {env : Locals} {n v} (unique : (env.map Prod.fst).Nodup)
    (mem : (n,v) ∈ env) : env.lookup n = some v := by
  induction env with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨id,val⟩ := pair
    rcases List.mem_cons.mp mem with eq|later
    · cases eq; simp
    · have has := List.mem_map_of_mem (f := Prod.fst) later
      have ne : n ≠ id := by rintro rfl; exact (List.nodup_cons.mp unique).1 has
      simp [List.lookup,show (n == id) = false from beq_eq_false_iff_ne.mpr ne,ih (List.nodup_cons.mp unique).2 later]

theorem keys {ids ws} (len : ids.length = ws.length) : (locals ids ws).map Prod.fst = ids := by
  induction ids generalizing ws with
  | nil => rfl
  | cons n ns ih =>
    rcases ws with _|⟨x,xs⟩ <;> simp_all [locals]

theorem readTail {env tail : Locals} {n v} (h : env.lookup n = some v) :
    (env++tail).lookup n = some v := by rw [List.lookup_append,h]; rfl

theorem boundLookup {ids words} (same : ids.length = words.length) (unique : ids.Nodup)
    (outer : Locals) {id value} (mem : (id,Scalar.uint value) ∈ locals ids words) :
    (locals ids words++outer).lookup id = some (.uint value) :=
  readTail (readAt (by simpa only [keys same] using unique) mem)

theorem writeWords {d src s} (r : Ready src s) (after : Expr) (ks : List Kont) (outer : Locals)
    (ids : List Nat) : ∀ (temps : List Nat) (old new : List UInt256) (pre : Locals),
    ids.length = temps.length → ids.length = old.length → ids.length = new.length →
    ids.Nodup → (∀ n ∈ ids, n ∉ pre.map Prod.fst) →
    (∀ t v, (t,.uint v) ∈ locals temps new → pre.lookup t = some (.uint v)) →
    Silent d (machine s (pre++(locals ids old++outer)) ks (.eval (updatesThen after ids temps)))
      (machine s (pre++(locals ids new++outer)) ks (.eval after)) := by
  induction ids with
  | nil =>
    intro temps old new pre ht ho hn _ _ _
    obtain rfl : temps=[] := List.length_eq_zero_iff.mp ht.symm
    exact ⟨0,.nil _⟩
  | cons id ids ih =>
    intro temps old new pre ht ho hn unique free reads
    rcases temps with _|⟨t,ts⟩
    · simp at ht
    rcases old with _|⟨o,os⟩
    · simp at ho
    rcases new with _|⟨v,vs⟩
    · simp at hn
    let tailEnv := locals ids os++outer
    let entry := pre++(id,.uint o)::tailEnv
    let modified := pre++(id,.uint v)::tailEnv
    let next := updatesThen after ids ts
    let assign := Expr.assign id (.var t)
    have read : entry.lookup t = some (.uint v) :=
      readTail (reads t v (List.mem_cons_self ..))
    have set := putAt pre id (.uint o) (.uint v) tailEnv (free id (List.mem_cons_self ..))
    have a : d.step (machine s entry ks (.eval (.seq assign next))) =
        some (machine s entry (.next next::ks) (.eval assign),[]) := liveStep r rfl
    have b : d.step (machine s entry (.next next::ks) (.eval assign)) =
        some (machine s entry (.assign id::.next next::ks) (.eval (.var t)),[]) := liveStep r rfl
    have c : d.step (machine s entry (.assign id::.next next::ks) (.eval (.var t))) =
        some (machine s entry (.assign id::.next next::ks) (.values [.uint v]),[]) := by
      apply liveStep r
      change (do let val ← entry.lookup t; some (machine s entry _ (.values [val]),[])) = _
      rw [read]; rfl
    have e := putStep (d := d) (ks := .next next::ks) r set
    have f : d.step (machine s modified (.next next::ks) (.values [.unit])) =
        some (machine s modified ks (.eval next),[]) := liveStep r rfl
    let pre' := pre++[(id,Scalar.uint v)]
    have available : ∀ n ∈ ids, n ∉ pre'.map Prod.fst := by
      intro n mem
      have notSeen := free n (List.mem_cons_of_mem _ mem)
      have other : n ≠ id := by rintro rfl; exact (List.nodup_cons.mp unique).1 mem
      simp [pre',notSeen,other]
    have retained : ∀ k value, (k,Scalar.uint value) ∈ locals ts vs → pre'.lookup k = some (.uint value) :=
      fun k value mem => readTail (reads k value (List.mem_cons_of_mem _ mem))
    have endAt := ih ts os vs pre' (Nat.succ.inj ht) (Nat.succ.inj ho) (Nat.succ.inj hn)
      (List.nodup_cons.mp unique).2 available retained
    have start := (Silent.one a).then ((Silent.one b).then ((Silent.one c).then ((Silent.one e).then (Silent.one f))))
    apply start.then
    simpa [pre',modified,tailEnv,next,locals,List.append_assoc] using endAt

theorem updateAll {d src s} (r : Ready src s) (ks : List Kont) (outer : Locals)
    (ids temps : List Nat) (old new : List UInt256) (ht : ids.length = temps.length)
    (ho : ids.length = old.length) (hn : ids.length = new.length)
    (unique : ids.Nodup) (uniqueTemps : temps.Nodup) (apart : ∀ id ∈ ids, id ∉ temps) :
    Silent d (machine s (locals temps new++(locals ids old++outer)) ks (.eval (updates ids temps)))
      (machine s (locals temps new++(locals ids new++outer)) ks (.eval .nextIter)) := by
  have shape := keys (ht.symm.trans hn)
  exact writeWords r .nextIter ks outer ids temps old new _ ht ho hn unique (by simpa [shape] using apart)
    (fun k v mem => readAt (by simpa [shape] using uniqueTemps) mem)

/-- An assignment to the tag leaves the other registers intact, even
    when the vector of temporary values is still in scope. -/
theorem writeTag {d : Document} {src s} (r : Ready src s) (ks : List Kont) (pre tail : Locals)
    (old next : UInt256) (fresh : 0 ∉ pre.map Prod.fst) :
    d.step (machine s (pre++(0,.uint old)::tail) (.assign 0::ks) (.values [.uint next])) =
      some (machine s (pre++(0,.uint next)::tail) ks (.values [.unit]),[]) :=
  putStep r (putAt pre 0 (.uint old) (.uint next) tail fresh)

end Decompiler.High.Flow.Loops
