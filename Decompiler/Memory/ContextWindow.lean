import Decompiler.Memory.ResidualControlFacts

namespace Decompiler.MemoryPresentation.ContextWindow

/-- The indices all belong to the same checked source graph. A missing cursor
    requests all contexts of the physical PC. An empty set never proves bytes. -/
structure Cursor where
  pc : Nat
  nodes : List Nat
  deriving Inhabited

structure Table where
  pcs : Array Nat
  atPC : Std.HashMap Nat (List Nat)
  children : Array (List Nat)
  source : ByteArray
  messages : Std.HashMap Nat (Std.HashMap Nat String)
  ranges : Std.HashMap Nat (Std.HashMap Nat (Nat × Nat))
  deriving Inhabited

def Table.covers (t : Table) (graph : ResidualControl.Data) : Bool :=
  (List.range graph.keys.size).all fun dst =>
    (t.atPC.getD (t.pcs[dst]?.getD 0) []).contains dst &&
      (graph.parents[dst]?.getD []).all fun src => (t.children[src]?.getD []).contains dst

theorem Table.covered (t : Table) {graph : ResidualControl.Data}
    (valid : t.covers graph = true) {dst : Nat} (inside : dst < graph.keys.size) :
    dst ∈ t.atPC.getD (t.pcs[dst]?.getD 0) [] ∧
      ∀ src ∈ graph.parents[dst]?.getD [], dst ∈ t.children[src]?.getD [] := by
  have entry := List.all_eq_true.mp valid dst (List.mem_range.mpr inside)
  simpa only [Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] using entry

def ofGraph (source : ByteArray) (graph : ResidualControl.Data)
    (messages : Std.HashMap Nat (Std.HashMap Nat String)) (ranges : Std.HashMap Nat (Std.HashMap Nat (Nat × Nat))) (trackWords := false) : Option { t : Table // t.covers graph = true ∧ t.pcs = graph.keys.map Prod.fst } := Id.run do
  if messages.isEmpty && ranges.isEmpty && !trackWords then return none
  let mut atPC := {}
  let mut children := Array.replicate graph.keys.size ([] : List Nat)
  for (key,index) in graph.keys.toList.zipIdx do
    atPC := atPC.insert key.1 (index :: atPC.getD key.1 [])
    for parent in graph.parents[index]?.getD [] do
      children := children.modify parent (index :: ·)
  let result : Table := ⟨graph.keys.map Prod.fst,atPC,children,source,messages,ranges⟩
  if valid : result.covers graph = true then return some ⟨result,valid,rfl⟩
  return none

def Table.nodesAt (t : Table) (cursor : Option Cursor) (pc : Nat) : List Nat :=
  match cursor with
  | some c => if c.pc == pc then c.nodes else t.atPC.getD pc []
  | none => t.atPC.getD pc []

/-- Exact image restricted to the physical edge taken by this particular
    printed arm. Different helper callers remain different graph nodes. -/
def Table.step (t : Table) (nodes : List Nat) (dest : Nat) : List Nat :=
  ((nodes.flatMap fun i => t.children[i]?.getD []).filter fun j => t.pcs[j]? == some dest).eraseDups

theorem step_covers (t : Table) {nodes : List Nat} {src dst pc : Nat}
    (reached : src ∈ nodes) (edge : dst ∈ t.children[src]?.getD []) (located : t.pcs[dst]? = some pc) :
    dst ∈ t.step nodes pc := by
  simp only [Table.step,List.mem_eraseDups,List.mem_filter,List.mem_flatMap]
  exact ⟨⟨src,reached,edge⟩,by simp [located]⟩

private def Table.fall (t : Table) (pc : Nat) (switchArm : Bool) : Option Nat := do
  let op ← t.source[pc]?
  guard (![0x00,0x56,0xf3,0xfd,0xfe,0xff].contains op && (op != 0x57 || switchArm))
  return pc+1+(if 0x60 ≤ op && op ≤ 0x7f then op.toNat-0x5f else 0)

private def Table.walk (t : Table) (edge dest : Nat) (switchArm : Bool)
    (pc : Nat) (nodes : List Nat) : Nat → Option Cursor
  | 0 => none
  | fuel+1 =>
    if nodes.isEmpty || nodes.length > 256 then none
    else if pc = edge then
      some ⟨dest,t.step nodes dest⟩
    else match t.fall pc switchArm with
      | none => none
      | some next => if next ≤ edge then t.walk edge dest switchArm next (t.step nodes next) fuel else none

/-- A path through the physical fallthroughs of this straight fragment and
    the outgoing instruction of the actual selected arm. -/
inductive Path (t : Table) (edge dest : Nat) (switchArm : Bool) : Nat → Nat → Nat → Prop where
  | last {src dst} (child : dst ∈ t.children[src]?.getD []) (atDest : t.pcs[dst]? = some dest) :
      Path t edge dest switchArm edge src dst
  | next {pc src after middle dst} (before : pc ≠ edge) (fall : t.fall pc switchArm = some after)
      (child : middle ∈ t.children[src]?.getD []) (located : t.pcs[middle]? = some after)
      (rest : Path t edge dest switchArm after middle dst) : Path t edge dest switchArm pc src dst

private theorem Table.walk_covers (t : Table) {edge dest pc start stop : Nat} {switchArm : Bool}
    (route : Path t edge dest switchArm pc start stop) (nodes : List Nat) (inside : start ∈ nodes)
    (fuel : Nat) {answer : Cursor} (selected : t.walk edge dest switchArm pc nodes fuel = some answer) :
    stop ∈ answer.nodes ∧ answer.pc = dest := by
  induction route generalizing nodes fuel with
  | last child atDest =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [Table.walk] at selected
      split at selected <;> try contradiction
      simp at selected
      cases selected
      exact ⟨step_covers t inside child atDest,rfl⟩
  | next before fall child located rest ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [Table.walk,ite_eq_right before,fall] at selected
      split at selected <;> try contradiction
      split at selected <;> try contradiction
      exact ih _ (step_covers t inside child located) _ selected

/-- The successful result contains every certified context following this
    occurrence. Budget or an unavailable edge falls back to all contexts. -/
def Table.follow (t : Table) (cursor : Option Cursor) (start edge dest : Nat) (switchArm := false) :
    Option Cursor :=
  t.walk edge dest switchArm start (t.nodesAt cursor start) 192

theorem Table.follow_covers (t : Table) (cursor : Option Cursor) {start edge dest src dst : Nat}
    {switchArm : Bool} (route : Path t edge dest switchArm start src dst)
    (admitted : src ∈ t.nodesAt cursor start) {answer : Cursor}
    (selected : t.follow cursor start edge dest switchArm = some answer) :
    dst ∈ answer.nodes ∧ answer.pc = dest :=
  t.walk_covers route _ admitted _ selected

/-- All admitted instances of this arm must agree, including the one with
    the least precise byte state. A previously unknown instance vetoes it. -/
def agreed {α : Type} [DecidableEq α] (values : Std.HashMap Nat α) (nodes : List Nat) :
    Option { msg : α // ∀ n ∈ nodes, values[n]? = some msg } := do
  let first :: _ := nodes | none
  let msg ← values[first]?
  if same : nodes.all (fun n => decide (values[n]? = some msg)) then
    return ⟨msg, fun n member => of_decide_eq_true (List.all_eq_true.mp same n member)⟩
  else none

def Table.message (t : Table) (cursor : Option Cursor) (pc : Nat) : Option String := do
  let values ← t.messages[pc]?
  return (← agreed values (t.nodesAt cursor pc)).val

end Decompiler.MemoryPresentation.ContextWindow
