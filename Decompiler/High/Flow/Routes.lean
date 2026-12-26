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
  simp only [Group.length,Route.send,List.length_cons,List.length_append,List.length_replicate]
  rw [projected_length accepts,(g.sizes r mem).1]

def incoming (r : Route) (vs spare : List UInt256) :=
  r.tag :: (Route.project r.fixed vs ++ spare)

theorem Group.length_incoming {g : Group} {r vs spare} (mem : r ∈ g.entries)
    (valid : Port.accepts r.fixed vs) (size : (spare : List UInt256).length = r.padding) :
    g.layout.names.length = (incoming r vs spare).length := by
  simp only [Group.length,incoming,List.length_cons,List.length_append,size]
  rw [projected_length valid,(g.sizes r mem).1]

def parameters (r : Route) := slotNames (List.range' 1 (Route.arity r.fixed)) r.fixed

/-- Neither padding nor the control tag is an operand in the selected
    region. Fixed labels are recovered as the original literals. -/
private theorem read {g : Group} {r vs} (mem : r ∈ g.entries) (accepts : Port.accepts r.fixed vs)
    {spare : List UInt256} (size : spare.length = r.padding) (outer : Locals) :
    arguments (locals g.layout.names (incoming r vs spare) ++ outer) (parameters r) = some vs := by
  have len : (List.range' 1 (Route.arity r.fixed)).length = (Route.project r.fixed vs).length := by
    rw [List.length_range',projected_length accepts]
  apply slotWords (ns := List.range' 1 (Route.arity r.fixed)) (by simp) accepts
  intro id v found
  apply boundLookup (Group.length_incoming mem accepts size) g.layout.distinct outer
  change (id,Scalar.uint v) ∈ (List.range' 0 (g.width+1)).zip
    ((r.tag::(Route.project r.fixed vs ++ spare)).map Scalar.uint)
  rw [List.range'_succ,List.map_cons,List.zip_cons_cons]
  apply List.mem_cons_of_mem
  rw [← (g.sizes r mem).1, ← List.range'_append_1,List.map_append,
    List.zip_append (len.trans (List.length_map (f := Scalar.uint)).symm)]
  exact List.mem_append_left _ found

/-- One arm only has to transfer the prefix used by its own successors.
    The omitted part has no source operand at any of those destinations. -/
structure Window (g : Group) where
  width : Nat
  fits : width ≤ g.width
  entries : List Route
  active : entries ≠ []
  covered : ∀ r ∈ entries, Route.arity r.fixed + r.padding = width ∧
    {r with padding := r.padding + (g.width-width)} ∈ g.entries

namespace Window

variable {g : Group}

def select (rs : List {r : Route // r ∈ g.entries}) : Option (Window g) := do
  let width := rs.foldl (fun n r => max n (Route.arity r.val.fixed)) 0
  if ok : rs ≠ [] ∧ width ≤ g.width ∧ (∀ r ∈ rs, Route.arity r.val.fixed ≤ width) then
    let entries := rs.map fun r => {r.val with padding := width - Route.arity r.val.fixed}
    return ⟨width,ok.2.1,entries,fun h => ok.1 (List.map_eq_nil_iff.mp h),by
      intro r mem
      obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
      have full := (g.sizes x.val x.property).1
      have small := ok.2.2 _ hit
      have fits := ok.2.1
      have eq : width - Route.arity x.val.fixed + (g.width-width) = x.val.padding := by omega
      exact ⟨Nat.add_sub_of_le small,by simp only [eq]; exact x.property⟩⟩
  else none

def port (w : Window g) := Port.many ⟨0,List.replicate (w.width+1) .any,.empty⟩ w.entries

def layout (w : Window g) : Layout w.port := by
  let n := w.width+1
  let names := List.range' 0 n
  let temps := List.range' (g.width+1) n
  have apart : ∀ i ∈ names, i ∉ temps := by
    intro i left right
    have lt := (List.mem_range'_1.mp left).2
    have le := (List.mem_range'_1.mp right).1
    have fit := w.fits
    omega
  exact ⟨names,temps,by simp [names,n,port,Port.many,parameterCount],by simp [names,temps],
    List.nodup_range' 1,List.nodup_range' 1,apart,0,fun _ _ => Nat.zero_le _⟩

theorem length (w : Window g) : w.layout.names.length = w.width+1 := by simp [layout]

def wrap (w : Window g) (e : Expr) : Expr :=
  .bind false (w.layout.temps.map some) e (updates w.layout.names w.layout.temps)

def latch (w : Window g) : Kont :=
  .bind (w.layout.temps.map some) (updates w.layout.names w.layout.temps)

end Window

inductive Code (src : ByteArray) (g : Group) (r : Route) where
  | terminal (t : Region src (r.pc+1) (parameters r) none)
  | dispatch (w : Window g) (t : Region src (r.pc+1) (parameters r) (some w.port))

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

structure Menu (src : ByteArray) (g : Group) where
  arms : Dispatch (Arm src g)
  complete : ∀ r ∈ g.entries, (arms.pick r.tag).entry = r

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
  have same := menu.complete r mem
  generalize menu.arms.pick r.tag = arm at steps same
  cases same
  exact ⟨arm.body,arm.site,read mem valid size outer,steps⟩

end Decompiler.High.Flow.Routes
