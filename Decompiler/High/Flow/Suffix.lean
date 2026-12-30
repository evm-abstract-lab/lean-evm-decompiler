import Decompiler.High.Flow.Series

/-!
Reuse a checked block across callers that differ only in a suffix of
captured labels. An exit using the weakened layout must accept the
entire suffix supplied by this caller. The checked weak block must restore
the captured registers at every exit or halt without returning.
-/
namespace Decompiler.High.Flow.Routes.Suffix
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured Loops
open private Decompiler.High.Flow.Routes.Series.relax Decompiler.High.Flow.Routes.Series.relax_read
  from Decompiler.High.Flow.Series
open private Decompiler.High.Flow.Loops.reverseInputs from Decompiler.High.Flow.LoopValues
open private Decompiler.High.Flow.spend from Decompiler.High.Flow.Engine

private def variableSlot : Parameter → Bool
  | .exactWord _ => false
  | _ => true

private theorem whole {fs : List Parameter} {vs : List UInt256} (keep : fs.all variableSlot = true)
    (ok : Port.accepts fs vs) : Route.project fs vs = vs ∧ vs.length = fs.length := by
  induction fs generalizing vs with
  | nil => cases vs <;> simp_all [Port.accepts,Route.project]
  | cons f fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [List.all_cons,Bool.and_eq_true] at keep
      obtain ⟨whole,size⟩ := ih keep.2 ok.2
      have yes := keep.1
      cases f <;> simp_all [Route.project,variableSlot]

private theorem refineTail {active loose precise : List Parameter} {vs : List UInt256}
    (ok : Port.accepts (active++loose) vs)
    (tail : Port.accepts precise (vs.drop active.length)) : Port.accepts (active++precise) vs := by
  induction active generalizing vs with
  | nil => exact tail
  | cons f fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact ⟨ok.1,ih ok.2 tail⟩

private def generalizeRoute (args : List Arg) (q : Route) : Option Route := do
  let n := q.fixed.length-args.length
  if q.fixed.all variableSlot && fitsLayout (q.fixed.drop n) args then
    some {q with fixed := q.fixed.take n ++ List.replicate args.length .any}
  else none

/-- Registers carried by the caller were never constants in the tuple.
    Their retained values therefore determine exactly the dropped suffix
    of this checked exit, including each label constraint. -/
private theorem recoverRoute (q p : Route) (args : List Arg) (made : generalizeRoute args q = some p)
    {env xs vs} (input : arguments env args = some xs) (out : Port.accepts p.fixed vs)
    (stored : (p.ordered vs).take args.length = xs.reverse) :
    Port.accepts q.fixed vs ∧ q.ordered vs = p.ordered vs ∧ q.tag = p.tag ∧
    q.pc = p.pc ∧ q.padding = p.padding ∧ q.cells = p.cells := by
  simp only [generalizeRoute] at made
  split at made <;> try contradiction
  rename_i pass
  rw [Bool.and_eq_true] at pass
  obtain ⟨all,fits⟩ := pass
  cases made
  let n := q.fixed.length-args.length
  let active := q.fixed.take n
  let loose := List.replicate args.length Parameter.any
  have plain : (active ++ loose).all variableSlot = true := by
    apply List.all_eq_true.mpr
    intro f found
    rcases List.mem_append.mp found with h|h
    · exact List.all_eq_true.mp all _ (List.mem_of_mem_take h)
    · have eq := (List.mem_replicate.mp h).2
      subst f
      rfl
  obtain ⟨identity,size⟩ := whole plain out
  change (Route.project (active++loose) vs).reverse.take args.length = xs.reverse at stored
  rw [identity,List.take_reverse] at stored
  have k : vs.length-args.length = active.length := by
    simp [size,loose]
  rw [k] at stored
  have tail := fitsLayout_words fits input
  rw [← List.reverse_inj.mp stored] at tail
  have strong : Port.accepts q.fixed vs := by
    have yes : Port.accepts (active ++ q.fixed.drop n) vs := refineTail out tail
    simpa [active] using yes
  exact ⟨strong,by
    change (Route.project q.fixed vs).reverse = (Route.project (active++loose) vs).reverse
    rw [(whole all strong).1,identity],rfl,rfl,rfl,rfl⟩

/-- The original interfaces remain available, including tags for
    inactive arms of a shared jump. A generalized interface must be
    acceptable to this caller after restoring the retained suffix. -/
private def routes (h : Port) (args : List Arg) :=
  (h.routes.filterMap (generalizeRoute args)).eraseDups ++ h.routes

/-- The actual caller supplies a stronger capture. The weaker body
    preserves the same register names, which stay stable across every
    fresh binding. Restore the original target and prove its layout
    separately for every outgoing transfer. -/
private def lift {src pc} {h : Port} (head held : List Arg)
    (same : h.saved.args = (held.map Decompiler.High.Flow.Routes.Series.relax).reverse)
    (hidden : h.exit = none) (active : routes h held ≠ [])
    (b : Region src pc (head ++ held.map Decompiler.High.Flow.Routes.Series.relax)
        (some (Port.many h.toOutlet (routes h held)))) :
    Region src pc (head ++ held) (some h) where
  body := b.body
  closes := by
    intro d s env ks vs ready read sc valid
    rw [arguments_append] at read
    cases pre : arguments env head <;> simp [pre] at read
    cases suffix : arguments env held <;> simp [suffix] at read
    rename_i xs ys
    subst vs
    have old := Decompiler.High.Flow.Routes.Series.relax_read suffix
    have saved : arguments env h.saved.args = some ys.reverse := by
      rw [same]
      exact Decompiler.High.Flow.Loops.reverseInputs old
    let weak := Port.many h.toOutlet (routes h held)
    let inner : Scope src (some weak) d := {
      cut := sc.cut
      values := sc.values
      valid := fun e st => sc.valid e st ∧ Stable h.saved.limit env e
      extend := by
        intro added current stack ok safe
        have below : ∀ n ∈ added.map Prod.fst, h.saved.limit ≤ n :=
          fun n mem => Nat.le_trans weak.own (safe n mem)
        refine ⟨sc.extend _ _ _ ok.1 ?_,ok.2.extend added below⟩
        intro n mem
        simpa [floor,hidden] using below n mem
      arrive := by intro p eq; cases eq; intro none; exact (active none).elim
      forward := by
        intro p eq r member t current stack words live fits cells restore ok
        cases eq
        by_cases direct : r ∈ h.routes
        · exact sc.forward h rfl r direct t current stack words live fits cells restore ok.1
        have use : r ∈ (h.routes.filterMap (generalizeRoute held)).eraseDups :=
          (List.mem_append.mp member).resolve_right direct
        obtain ⟨q,mem,produced⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp use)
        have restored : arguments current h.saved.args = some ys.reverse :=
          (ok.2 h.saved (Nat.le_refl _)).trans saved
        have eq := Option.some.inj (restore.symm.trans restored)
        change (r.ordered words).take h.saved.args.length = ys.reverse at eq
        rw [same,List.length_reverse,List.length_map] at eq
        obtain ⟨allowed,order,tag,site,pad,fields⟩ := recoverRoute q r held produced suffix fits eq
        have kept : arguments current h.saved.args = some ((q.ordered words).take h.saved.args.length) := by
          rw [order]
          exact restore
        have result := sc.forward h rfl q mem t current stack words live allowed (fields ▸ cells) kept ok.1
        simpa only [weak,Port.many,site,Route.send,order,tag,pad] using result
      leave := by intro q impossible; contradiction }
    apply b.closes d s env ks (xs++ys) ready _ inner ⟨valid,.refl⟩
    rw [arguments_append,pre,old]
    rfl


private structure Key where
  pc : UInt256
  words : List Arg
  out : Outlet
  exits : List Route
  deriving DecidableEq

private def Key.port (key : Key) := Port.many key.out key.exits

private abbrev Piece (src : ByteArray) (key : Key) :=
  Block src key.pc key.words (some key.port)

structure Entry (src : ByteArray) where
  private key : Key
  private block : Piece src key

private def reuse {src} (key : Key) : List (Entry src) → Option (Piece src key)
  | [] => none
  | saved::more => if eq : saved.key = key then some (eq ▸ saved.block) else reuse key more

private def emit {src} (graph : SourceInfo src) (cache : List (Entry src)) (key : Key)
    (fresh budget : Nat) : Attempt (Piece src key × List (Entry src)) := do
  if let some piece := reuse key cache then return (piece,cache)
  let b ← compileAt graph {} (some key.port) [] key.pc key.words fresh budget
  return (b,⟨key,b⟩::cache.take 15)

/-- Check a prefix at most once for callers with matching active words
    and terminal interfaces. Charge the scan separately from the checked
    instructions of a new prefix. Every hit proves its own stronger exit
    requirements against the captured registers of the current caller. -/
def compile {src} (graph : SourceInfo src) (cache : List (Entry src))
    (h : Port) (pc : UInt256) (slots : List Arg) (fresh budget : Nat) :
    Attempt (Block src pc slots (some h) × List (Entry src)) := do
  let k := h.saved.args.length
  let n := slots.length-k
  let head := slots.take n
  let tail := slots.drop n
  if !h.routes.isEmpty && k > 0 then
    let work := h.routes.foldl (fun cost q => cost + 1 + q.fixed.length/16) (1+slots.length/16)
    Decompiler.High.Flow.spend pc work
    if ok : h.saved.args = (tail.map Decompiler.High.Flow.Routes.Series.relax).reverse ∧
        h.exit = none ∧ routes h tail ≠ [] then
      let key := Key.mk pc (head ++ tail.map Decompiler.High.Flow.Routes.Series.relax) h.toOutlet (routes h tail)
      let (b,entries) ← emit graph cache key fresh budget
      let region := lift head tail ok.1 ok.2.1 ok.2.2 b.region
      have eq : head ++ tail = slots := List.take_append_drop n slots
      return (⟨eq ▸ region,b.sites⟩,entries)
  let b ← compileAt graph {} (some h) [] pc slots fresh budget
  return (b,cache)

end Decompiler.High.Flow.Routes.Suffix
