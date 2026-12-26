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
  distinct : (entries.map Route.tag).Nodup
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

def parameters (r : Route) := slotNames (List.range' 1 (Route.arity r.fixed)) r.fixed

/-- Neither padding nor the control tag is an operand in the selected
    region. Fixed labels are recovered as the original literals. -/
private theorem read {g : Group} {r vs} (mem : r ∈ g.entries) (accepts : Port.accepts r.fixed vs)
    (outer : Locals) :
    arguments (locals g.layout.names (r.send vs) ++ outer) (parameters r) = some vs := by
  have len : (List.range' 1 (Route.arity r.fixed)).length = (Route.project r.fixed vs).length := by
    rw [List.length_range',projected_length accepts]
  apply slotWords (ns := List.range' 1 (Route.arity r.fixed)) (by simp) accepts
  intro id v found
  apply boundLookup (Group.filled mem accepts) g.layout.distinct outer
  change (id,Scalar.uint v) ∈ (List.range' 0 (g.width+1)).zip
    ((r.tag::(Route.project r.fixed vs ++ List.replicate r.padding 0)).map Scalar.uint)
  rw [List.range'_succ,List.map_cons,List.zip_cons_cons]
  apply List.mem_cons_of_mem
  rw [← (g.sizes r mem).1, ← List.range'_append_1,List.map_append,
    List.zip_append (len.trans (List.length_map (f := Scalar.uint)).symm)]
  exact List.mem_append_left _ found

structure Arm (src : ByteArray) (g : Group) where
  entry : Route
  site : Valid src entry.pc .JUMPDEST none
  body : Region src (entry.pc+1) (parameters entry) (some g.port)

variable {src : ByteArray} {g : Group}

def choose : List (Arm src g) → Expr
  | [] => .literal .unit
  | [a] => a.body.body
  | a::t => .branch (IndexCases.test (.var 0) a.entry.tag) a.body.body (choose t)

structure Menu (src : ByteArray) (g : Group) where
  arms : List (Arm src g)
  complete : arms.map Arm.entry = g.entries

private theorem select {doc s} {env : Locals} {ks tag} (ready : Ready src s)
    (known : env.lookup 0 = some (Scalar.uint tag))
    (arms : List (Arm src g)) (hit : ∃ r ∈ arms, r.entry.tag = tag) :
    ∃ r ∈ arms, r.entry.tag = tag ∧
      Silent doc (machine s env ks (.eval (choose arms))) (machine s env ks (.eval r.body.body)) := by
  induction arms with
  | nil => obtain ⟨_,mem,_⟩ := hit; contradiction
  | cons a arms ih =>
    cases arms with
    | nil =>
      obtain ⟨r,mem,h⟩ := hit
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨r,by simp,h,0,.nil _⟩
    | cons b rest =>
      have read : Arg.word env (.local 0) = some tag := by simp [Arg.word,known]
      have pick := IndexCases.select (doc := doc) (ks := ks) ready (Bytes.word ready read)
        a.entry.tag a.body.body (choose (b::rest))
      by_cases eq : tag = a.entry.tag
      · rw [if_pos eq] at pick
        exact ⟨a,List.mem_cons_self ..,eq.symm,pick⟩
      · rw [if_neg eq] at pick
        obtain ⟨r,mem,h⟩ := hit
        have passed : r ∈ b::rest := (List.mem_cons.mp mem).resolve_left
          (by intro same; subst r; exact eq h.symm)
        obtain ⟨k,member,correct,steps⟩ := ih ⟨r,passed,h⟩
        exact ⟨k,List.mem_cons_of_mem _ member,correct,pick.then steps⟩

private theorem unique {rs : List Route} {a b : Route} (keys : (rs.map Route.tag).Nodup)
    (left : a ∈ rs) (right : b ∈ rs) (same : a.tag = b.tag) : a = b := by
  induction rs with
  | nil => contradiction
  | cons first rest ih =>
    obtain ⟨new,done⟩ := List.nodup_cons.mp keys
    rcases List.mem_cons.mp left with rfl|ha <;> rcases List.mem_cons.mp right with rfl|hb
    · rfl
    · exact False.elim (new (List.mem_map.mpr ⟨_,hb,same.symm⟩))
    · exact False.elim (new (List.mem_map.mpr ⟨_,ha,same⟩))
    · exact ih done ha hb

theorem Menu.pick {doc s ks vs r} (menu : Menu src g) (ready : Ready src s)
    (mem : r ∈ g.entries) (valid : Port.accepts r.fixed vs) (outer : Locals) :
    let env := locals g.layout.names (r.send vs) ++ outer
    ∃ (body : Region src (r.pc+1) (parameters r) (some g.port)),
      Valid src r.pc .JUMPDEST none ∧ arguments env (parameters r) = some vs ∧
      Silent doc (machine s env ks (.eval (choose menu.arms))) (machine s env ks (.eval body.body)) := by
  let env := locals g.layout.names (r.send vs) ++ outer
  have found : env.lookup 0 = some (.uint r.tag) := by
    apply boundLookup (Group.filled mem valid) g.layout.distinct outer
    change (0,Scalar.uint r.tag) ∈ (List.range' 0 (g.width+1)).zip ((r.tag::_).map Scalar.uint)
    rw [List.range'_succ,List.map_cons,List.zip_cons_cons]
    exact List.mem_cons_self ..
  obtain ⟨arm,hit,eq⟩ := List.mem_map.mp (menu.complete.symm ▸ mem)
  obtain ⟨a,h,tag,steps⟩ := select (doc := doc) (ks := ks) ready found menu.arms
    ⟨arm,hit,congrArg Route.tag eq⟩
  have same : a.entry = r := unique g.distinct
    (by rw [← menu.complete]; exact List.mem_map_of_mem h) mem tag
  cases same
  exact ⟨a.body,a.site,read mem valid outer,steps⟩

end Decompiler.High.Flow.Routes
