import Decompiler.Memory.ObjectScan
import Decompiler.Memory.ContextWindow
import Decompiler.Memory.ByteModularSeparationFacts

namespace Decompiler.MemoryObjects.Forward
open EvmSemantics SSA MemoryRange MemoryRangeFlow MemoryPresentation MemoryBytes

inductive Origin where
  | word (read : Nat)
  | store (site : Nat)
  | literal (value : UInt256)
  deriving BEq, DecidableEq, Inhabited, Repr

structure Access where
  pc : Nat
  owner : Nat
  op : UInt8
  address : Option Sum := none
  data : Option UInt256 := none
  sourceRef : Option Ref := none
  deriving Inhabited

structure Blocks where
  rows : Array (Option Access)
  values : Std.HashMap Nat Values
  exits : Std.HashMap Nat Stack

private def writeIndex (op : UInt8) : Option Nat :=
  if [0x52,0x53,0x37,0x39,0x3e,0x5e].contains op then some 0 else
    if op == 0x3c then some 1 else Graph.callOutputIndex? op

private def blocks (img : Graph.Image) : Blocks := Id.run do
  let mut info := Array.replicate img.code.size (none : Option Access)
  let mut tables := {}
  let mut exits := {}
  for b in img.blocks do
    let sym := symbols b.lines
    tables := tables.insert b.pc sym
    exits := exits.insert b.pc b.exitStack
    for row in b.lines do
      let op := row.instruction.opcode
      let idx := if op == 0x51 then some 0 else writeIndex op
      let addr := idx.bind (fun n => row.inputs[n]?) |>.map (lookup sym)
      let data := if op == 0x52 then row.inputs[1]?.bind (fun r => (lookup sym r).literal) else none
      info := info.setIfInBounds row.pc (some ⟨row.pc,b.pc,op,addr,data,row.output⟩)
  return ⟨info,tables,exits⟩

private def cross (b : Blocks) (prev next : Nat) (s : Sum) : Option Sum := do
  let exit_ ← b.exits[prev]?
  let vals ← b.values[prev]?
  let mut result := Sum.val s.k
  for a in s.terms do
    let moved ← match a with
      | .value (.entry owner depth) => if owner == next then some (lookup vals (exit_.peek depth)) else none
      | .scaled (.entry owner depth) => do
        guard (owner == next)
        let base := lookup vals (exit_.peek depth)
        if let some lit := base.literal then some (.val (UInt256.mul 32 lit)) else
          match base.terms with
          | [.value ref] => if base.k == 0 then some (.atom (.scaled ref)) else none
          | _ => none
      | .retSize _ | .roundedRet _ => none
      | _ => some (Sum.atom a)
    result := result.add moved
    if result.terms.length > 8 then none
  return result

def gap (p q : Sum) := UInt256.sub q.k p.k

def disjoint (p : Sum) (n : Nat) (q : Sum) (m : Nat) : Bool :=
  decide (p.terms.Perm q.terms) && n ≤ (gap p q).toNat && (gap p q).toNat+m ≤ UInt256.size

private theorem eval_offset (s : Sum) (env : Atom → UInt256) (d : UInt256) :
    (s.add (Sum.val d)).eval env = UInt256.add (s.eval env) d := Sum.add_eval ..

theorem disjoint_sound {p q : Sum} {n m : Nat} (yes : disjoint p n q m = true) (env : Atom → UInt256) :
    (p.eval env).toNat+n ≤ (q.eval env).toNat ∨ (q.eval env).toNat+m ≤ (p.eval env).toNat := by
  simp only [disjoint,Bool.and_eq_true,decide_eq_true_eq] at yes
  have offset : (p.add (Sum.val (gap p q))).same q = true := by
    apply decide_eq_true
    refine ⟨?_,by simpa [Sum.add,Sum.val] using yes.1.1⟩
    change UInt256.add p.k (UInt256.sub q.k p.k) = q.k
    rw [Reading.WordLayout.add_comm,Reading.WordLayout.sub_add_cancel]
  have translated := (Sum.same_eval offset env).symm.trans (eval_offset p env _)
  rw [translated]
  exact ByteModularSeparation.natural_windows (p.eval env).val.isLt (gap p q).val.isLt yes.1.2 yes.2

/-- Successful sparse lookups bypass only writes proven disjoint and stop
    at the last full word definition. The physical arithmetic uses natural
    offsets after each EVM word-valued start has been computed. -/
theorem skip_write (m bytes : ByteArray) {a p : Nat} (skip : p+32 ≤ a ∨ a+bytes.size ≤ p) :
    MachineState.readWord (MachineState.writeBytes m bytes a) p = MachineState.readWord m p := by
  unfold MachineState.readWord
  congr 2
  apply Proof.Memory.bytes_ext (by simp)
  intro i inside
  have bound : i < 32 := by simpa using inside
  rw [Proof.Memory.read_byte _ _ _ _ bound,Proof.Memory.read_byte _ _ _ _ bound,
    MachineState.writeBytes_getElem?_getD,ite_eq_right (by omega)]

structure Node where
  pc : Nat
  read : Option Window := none
  write : Option Window := none
  deriving Inhabited

private def nodes (img : Graph.Image) (r : MemoryRangeFlow.Plan) (g : ResidualControl.Data) : Array Node := Id.run do
  let mut out := #[]
  let body := r.body
  for key in g.keys do
    let pc := key.1
    let op := img.code[pc]?.getD 0
    if op == 0x51 || (writeIndex op).isSome then
      let some state := r.states[key]? | return #[]
      let row := MemoryRangeFlow.observe state (body.atPC (UInt256.ofNat pc))
      out := out.push ⟨pc,row.reads.head?,row.writes.head?⟩
    else out := out.push ⟨pc,none,none⟩
  return out

private def sameNumeric (a b : Window) : Bool :=
  a.start.lo == a.start.hi && b.start.lo == b.start.hi && a.start.lo == b.start.lo &&
  a.size == Range.exact 32 && b.size == Range.exact 32

private def depends (s : Sum) (ref : Ref) :=
  s.terms.any fun | .value r | .scaled r => r == ref | _ => false

private def writeBarrier (v : Option Sum) (op : UInt8) : Option Sum := do
  let s ← v
  if (Graph.callOutputIndex? op).isSome || op == 0xf0 || op == 0xf5 then
    guard (!s.terms.any (fun | .retSize _ | .roundedRet _ => true | _ => false))
  return s

private structure Query where
  graph : ResidualControl.Data
  blocks : Blocks
  nodes : Array Node

private def trace (q : Query) (consumer : Nat) (target : Window) (node : Nat)
    (current : Access) (address : Option Sum) (owners : List Nat) : Nat → StateM Nat (Option Origin)
  | 0 => pure none
  | steps+1 => do
    let fuel ← get
    if fuel == 0 then return none
    set (fuel-1)
    let ps := q.graph.parents[node]?.getD []
    if ps.isEmpty || ps.length > 12 then return none
    let mut agreed := none
    for i in ps do
      let some e := q.nodes[i]? | return none
      let some a := (q.blocks.rows[e.pc]?).join | return none
      let mut dest := address
      let mut path := owners
      if a.owner != current.owner || current.pc == current.owner then
        if path.contains a.owner then return none
        dest := dest.bind (cross q.blocks a.owner current.owner)
        path := a.owner :: path
      dest := writeBarrier dest a.op
      let same := fun (w : Window) => sameNumeric target w || (dest.any fun x => a.address.any (x.same ·))
      let mut answer := none
      if let some w := e.write then
        if a.op == 0x52 && same w then
          answer := some ((a.data.map Origin.literal).getD (.store a.pc))
        else if w.size.hi != 0 && !target.disjoint w &&
            !(dest.any fun x => a.address.any (fun y => disjoint x 32 y w.size.hi)) then return none
      if a.op == 0x51 && a.pc != consumer && e.read.any same then answer := some (.word a.pc)
      if answer.isNone then
        if a.sourceRef.any (fun ref => dest.any (depends · ref)) then dest := none
        answer ← trace q consumer target i a dest path steps
      let some found := answer | return none
      if agreed.any (· != found) then return none
      agreed := some found
    return agreed

structure Plan where
  values : Std.HashMap Nat Origin := {}
  partialValues : Std.HashMap Nat (Std.HashMap Nat Origin) := {}
  processed : Nat := 0
  deriving Inhabited

def analyze (img : Graph.Image) (r : MemoryRangeFlow.Plan) (g : ResidualControl.Plan r)
    (wanted : Std.HashSet Nat) : Plan := Id.run do
  if wanted.isEmpty then return {}
  let b := blocks img
  let es := nodes img r g.toData
  if es.size != g.keys.size then return {}
  let q : Query := ⟨g.toData,b,es⟩
  let mut readers : Std.HashMap Nat (List Nat) := {}
  for (k,i) in g.keys.toList.zipIdx do
    if wanted.contains k.1 then readers := readers.insert k.1 (i::readers.getD k.1 [])
  let mut plan : Plan := {}
  for (pc,ids) in readers.toList do
    let some a := (b.rows[pc]?).join | continue
    let mut partials := {}
    for id in ids do
      let some w := es[id]!.read | continue
      let (result,left) := (trace q pc w id a a.address [a.owner] 192).run 320
      plan := {plan with processed := plan.processed+(320-left)}
      if let some word := result then partials := partials.insert id word
    if let some word := ContextWindow.agreed partials ids then
      plan := {plan with values := plan.values.insert pc word.val}
    else if !partials.isEmpty then plan := {plan with partialValues := plan.partialValues.insert pc partials}
  return plan

end Decompiler.MemoryObjects.Forward
