import Decompiler.High.Flow.IndexCases
import Decompiler.High.Flow.Join

/-!
Multi-entry loops for regions whose unfolding would duplicate a large
continuation. Each label denotes a checked body beginning just after a
physical JUMPDEST. No instruction is looked up at run time. An edge
passes a tag and a tuple of simultaneous word values, subject to the
destination constraints. The dispatcher never decides EVM jump validity.
-/
namespace Decompiler.High.Flow.Routes
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)
open Loops

structure Group where
  width : Nat
  entries : List Route
  active : entries ≠ []
  sizes : ∀ r ∈ entries, Route.arity r.fixed + r.padding = width ∧ r.fixed.length ≤ 1024

def Group.port (g : Group) : Port :=
  Port.many ⟨0,List.replicate (g.width+1) .any,.empty⟩ g.entries

private theorem parameterCount (n : Nat) : Route.arity (List.replicate n .any) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,Route.arity,ih]

def Group.layout (g : Group) : Layout g.port := by
  let n := g.width+1
  let names := List.range' 0 n
  let temps := List.range' n n
  have apart : ∀ i ∈ names, i ∉ temps := by
    intro i left right
    have lt := (List.mem_range'_1.mp left).2
    have le := (List.mem_range'_1.mp right).1
    omega
  exact ⟨names,temps,by simp [names,n,port,Port.many,parameterCount],by simp [names,temps],
    List.nodup_range' 1,List.nodup_range' 1,apart,0,fun _ _ => Nat.zero_le _⟩

theorem Group.length (g : Group) : g.layout.names.length = g.width+1 := by
  simp [layout]

theorem Group.filled {g : Group} {r vs} (mem : r ∈ g.entries) (accepts : Port.accepts r.fixed vs) :
    g.layout.names.length = (r.send vs).length := by
  simp only [Group.length,Route.send,Route.ordered,List.drop_zero,List.length_cons,List.length_append,
    List.length_replicate,List.length_reverse]
  rw [projected_length accepts,(g.sizes r mem).1]

def incoming (r : Route) (vs spare : List UInt256) :=
  r.tag :: (r.ordered vs ++ spare)

theorem Group.length_incoming {g : Group} {r vs spare} (mem : r ∈ g.entries)
    (valid : Port.accepts r.fixed vs) (size : (spare : List UInt256).length = r.padding) :
    g.layout.names.length = (incoming r vs spare).length := by
  simp only [Group.length,incoming,Route.ordered,List.length_cons,List.length_append,size,List.length_reverse]
  rw [projected_length valid,(g.sizes r mem).1]

def parameters (r : Route) := slotNames (List.range' 1 (Route.arity r.fixed)).reverse r.fixed

/-- Neither padding nor the control tag is an operand in the selected
    region. Fixed labels are recovered as the original literals. -/
private theorem read {g : Group} {r vs} (mem : r ∈ g.entries) (accepts : Port.accepts r.fixed vs)
    {spare : List UInt256} (size : spare.length = r.padding) (outer : Locals) :
    arguments (locals g.layout.names (incoming r vs spare) ++ outer) (parameters r) = some vs := by
  have len : (List.range' 1 (Route.arity r.fixed)).length = (Route.project r.fixed vs).length := by
    rw [List.length_range',projected_length accepts]
  apply slotWords (ns := (List.range' 1 (Route.arity r.fixed)).reverse) (by simp) accepts
  intro id v found
  apply boundLookup (Group.length_incoming mem accepts size) g.layout.distinct outer
  change (id,Scalar.uint v) ∈ (List.range' 0 (g.width+1)).zip
    ((r.tag::(r.ordered vs ++ spare)).map Scalar.uint)
  rw [List.range'_succ,List.map_cons,List.zip_cons_cons]
  apply List.mem_cons_of_mem
  have aligned : (List.range' 1 (Route.arity r.fixed)).length =
      ((r.ordered vs).map Scalar.uint).length := by
    simp only [List.length_map,Route.ordered,List.length_reverse,len]
  rw [← (g.sizes r mem).1, ← List.range'_append_1,List.map_append,List.zip_append aligned]
  apply List.mem_append_left
  rw [← List.mem_reverse]
  unfold locals at found
  unfold List.zip
  rw [List.reverse_zipWith aligned,Route.ordered,← List.map_reverse,List.reverse_reverse]
  exact found

/-- The first registers retain the same values at *all* successors.
    Registers above the window are unused by every successor. The arm
    writes just the tag and the interval in between. -/
structure Window (g : Group) where
  width : Nat
  fits : width ≤ g.width
  keep : Nat
  within : keep ≤ width
  entries : List Route
  active : entries ≠ []
  covered : ∀ r ∈ entries, keep ≤ Route.arity r.fixed ∧ Route.arity r.fixed + r.padding = width ∧
    {r with padding := r.padding + (g.width-width)} ∈ g.entries

namespace Window

variable {g : Group}

def select (rs : List {r : Route // r ∈ g.entries}) (keep : Nat := 0) : Option (Window g) := do
  let width := rs.foldl (fun n r => max n (Route.arity r.val.fixed)) 0
  if ok : rs ≠ [] ∧ width ≤ g.width ∧ keep ≤ width ∧
      (∀ r ∈ rs, keep ≤ Route.arity r.val.fixed ∧ Route.arity r.val.fixed ≤ width) then
    let entries := rs.map fun r => {r.val with padding := width - Route.arity r.val.fixed}
    return ⟨width,ok.2.1,keep,ok.2.2.1,entries,fun h => ok.1 (List.map_eq_nil_iff.mp h),by
      intro r mem
      obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
      have full := (g.sizes x.val x.property).1
      obtain ⟨start,small⟩ := ok.2.2.2 _ hit
      have fits := ok.2.1
      have eq : width - Route.arity x.val.fixed + (g.width-width) = x.val.padding := by omega
      exact ⟨start,Nat.add_sub_of_le small,by simp only [eq]; exact x.property⟩⟩
  else none

def held (w : Window g) := List.range' 1 w.keep
def changed (w : Window g) := List.range' (1+w.keep) (w.width-w.keep)
def saved (w : Window g) : Saved := by
  refine ⟨w.held.map Arg.local,1+w.keep,?_⟩
  intro a mem n found
  obtain ⟨k,hit,rfl⟩ := List.mem_map.mp mem
  have same : k = n := Option.some.inj found
  subst n
  exact (List.mem_range'_1.mp hit).2

def port (w : Window g) :=
  Port.many ⟨0,List.replicate (w.width-w.keep+1) .any,w.saved⟩ w.entries

theorem saved_count (w : Window g) : w.port.saved.args.length = w.keep := by
  simp [port,Port.many,saved,held]

def layout (w : Window g) : Layout w.port := by
  let names := 0::w.changed
  let temps := List.range' (g.width+1) (w.width-w.keep+1)
  have small (i : Nat) (h : i ∈ names) : i ≤ w.width := by
    rcases List.mem_cons.mp h with rfl|mem
    · exact Nat.zero_le _
    · have x := (List.mem_range'_1.mp mem).2
      have y := w.within
      omega
  have apart : ∀ i ∈ names, i ∉ temps := by
    intro i left right
    have lt := small i left
    have le := (List.mem_range'_1.mp right).1
    have fit := w.fits
    omega
  have unique : names.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_range' 1⟩
    intro hit
    have no := (List.mem_range'_1.mp hit).1
    omega
  exact ⟨names,temps,by simp [names,changed,port,Port.many,parameterCount],
    by simp [names,changed,temps],unique,List.nodup_range' 1,apart,0,fun _ _ => Nat.zero_le _⟩

theorem length (w : Window g) : w.layout.names.length = w.width-w.keep+1 := by
  simp [layout,changed]

def temps (w : Window g) := List.range' (g.width+2) (w.width-w.keep)

/-- The tag is assigned last, so the changed words still form a
    contiguous assignment. All arms share one loop continuation. -/
def commit (w : Window g) : Expr :=
  updatesThen (.assign 0 (.var (g.width+1))) w.changed w.temps

def wrap (w : Window g) (e : Expr) : Expr :=
  if w.width = w.keep then .assign 0 e
  else .bind false (w.layout.temps.map some) e w.commit

def latch (w : Window g) : Kont :=
  if w.width = w.keep then .assign 0
  else .bind (w.layout.temps.map some) w.commit

end Window

inductive Code (src : ByteArray) (g : Group) (r : Route) where
  | terminal (t : Framed src (r.pc+1) (parameters r) none r.cells)
  | dispatch (w : Window g) (t : Framed src (r.pc+1) (parameters r) (some w.port) r.cells)

def Code.body {src g r} : Code src g r → Expr
  | .terminal t => t.body
  | .dispatch w t => w.wrap t.body

structure Arm (src : ByteArray) (g : Group) where
  entry : Route
  site : Valid src entry.pc .JUMPDEST none
  body : Code src g entry

variable {src : ByteArray} {g : Group}

/-- Groups of sorted tag tests keep nesting shallow without paying
    for a linear walk through every unrelated context at run time.
    The producer checks the lookup for each actual interface. -/
inductive Test where
  | eq (pivot : UInt256)
  | lt (pivot : UInt256)

def Test.run (value : UInt256) : Test → Bool
  | .eq v => value == v
  | .lt v => decide (value < v)

def Test.term : Test → Expr
  | .eq v => IndexCases.test (.var 0) v
  | .lt v => .apply "<" [] [.var 0,.literal (.uint v)]

private theorem Test.evaluation {doc src s} {env : Locals} {tag} (t : Test)
    (ready : Ready src s) (known : env.lookup 0 = some (Scalar.uint tag)) :
    Bytes.Eval doc s env t.term (.boolean (t.run tag)) := by
  have read : Arg.word env (.local 0) = some tag := by simp [Arg.word,known]
  have atZero : Bytes.Eval doc s env (.var 0) (.uint tag) := Bytes.word ready read
  have lit (n : UInt256) : Bytes.Eval doc s env (.literal (.uint n)) (.uint n) :=
    fun _ => Silent.one (liveStep ready rfl)
  cases t with
  | eq v => exact Bytes.binary ready atZero (lit v) (name := "==") rfl
  | lt v => exact Bytes.binary ready atZero (lit v) (name := "<") rfl

inductive Dispatch (α : Type) where
  | body (item : α)
  | branch (test : Test) (yes no : Dispatch α)

namespace Dispatch

def map {α β} (f : α → β) : Dispatch α → Dispatch β
  | .body a => .body (f a)
  | .branch test yes no => .branch test (yes.map f) (no.map f)

def pick {α} (tag : UInt256) : Dispatch α → α
  | .body a => a
  | .branch t yes no => if t.run tag then yes.pick tag else no.pick tag

def depth {α} : Dispatch α → Nat
  | .body _ => 0
  | .branch _ a b => 1 + max a.depth b.depth

def emit : Dispatch (Arm src g) → Expr
  | .body a => a.body.body
  | .branch t yes no => .branch t.term yes.emit no.emit

theorem select {doc s} {env : Locals} {ks tag} (ready : Ready src s)
    (known : env.lookup 0 = some (Scalar.uint tag)) (tree : Dispatch (Arm src g)) :
    Silent doc (machine s env ks (.eval tree.emit))
      (machine s env ks (.eval (tree.pick tag).body.body)) := by
  induction tree with
  | body a => exact ⟨0,.nil _⟩
  | branch t yes no left right =>
    let k := Kont.choose yes.emit no.emit
    have enter : doc.step (machine s env ks (.eval (Expr.branch t.term yes.emit no.emit))) =
        some (machine s env (k::ks) (.eval t.term),[]) := liveStep ready rfl
    have take : doc.step (machine s env (k::ks) (.values [.boolean (t.run tag)])) =
        some (machine s env ks (.eval (if t.run tag then yes.emit else no.emit)),[]) :=
      liveStep ready rfl
    apply (Silent.one enter).then
    apply (Test.evaluation t ready known _).then
    apply (Silent.one take).then
    rw [pick]
    cases h : t.run tag
    · exact right
    · exact left

end Dispatch

def choose (arms : Dispatch (Arm src g)) := arms.emit

/-- Different constraints can describe the same physical stack. Preserve
    the label, tag, full source height and register padding on every use. -/
def entryShape (r : Route) := (r.pc,r.tag,r.fixed.length,r.padding)

structure Menu (src : ByteArray) (g : Group) where
  arms : Dispatch (Arm src g)
  /-- Different refinements of the same register tuple may use a single
      arm only if its exact expression is checked at every interface. -/
  complete : ∀ r ∈ g.entries, entryShape (arms.pick r.tag).entry = entryShape r ∧
    ∃ code : Code src g r, (arms.pick r.tag).body.body = code.body

/-- The original one-tag-per-entry menu is a special case. -/
def Menu.distinct (arms : Dispatch (Arm src g))
    (full : ∀ r ∈ g.entries, (arms.pick r.tag).entry = r) : Menu src g where
  arms := arms
  complete := by
    intro r mem
    have same := full r mem
    generalize arms.pick r.tag = arm at same ⊢
    cases same
    exact ⟨rfl,arm.body,rfl⟩

theorem Menu.pick {doc s ks vs r} (menu : Menu src g) (ready : Ready src s)
    (mem : r ∈ g.entries) (valid : Port.accepts r.fixed vs) {spare : List UInt256}
    (size : spare.length = r.padding) (outer : Locals) :
    let env := locals g.layout.names (incoming r vs spare) ++ outer
    ∃ (body : Code src g r),
      Valid src r.pc .JUMPDEST none ∧ arguments env (parameters r) = some vs ∧
      Silent doc (machine s env ks (.eval (choose menu.arms))) (machine s env ks (.eval body.body)) := by
  let env := locals g.layout.names (incoming r vs spare) ++ outer
  have found : env.lookup 0 = some (.uint r.tag) := by
    apply boundLookup (Group.length_incoming mem valid size) g.layout.distinct outer
    change (0,Scalar.uint r.tag) ∈ (List.range' 0 (g.width+1)).zip ((r.tag::_).map Scalar.uint)
    rw [List.range'_succ,List.map_cons,List.zip_cons_cons]
    exact List.mem_cons_self ..
  have steps := Dispatch.select (doc := doc) (ks := ks) ready found menu.arms
  obtain ⟨shape,body,eq⟩ := menu.complete r mem
  have address : (menu.arms.pick r.tag).entry.pc = r.pc := congrArg Prod.fst shape
  have site : Valid src r.pc .JUMPDEST none := address ▸ (menu.arms.pick r.tag).site
  rw [eq] at steps
  exact ⟨body,site,read mem valid size outer,steps⟩

end Decompiler.High.Flow.Routes
