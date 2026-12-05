import Decompiler.Graph.Flow
import Decompiler.Reading.Auxdata

/-! A reading occurrence executes a checked fragment at its original byte address.
Physical successors and legal entry points are independent of listing order. -/
namespace Decompiler.Reading

/-- Normal exits. A source fault or terminal result never falls into the next
    printed arm. The default of an open exit always uses the actual operand. -/
inductive Exit where
  | halt
  | island (escapes : List Nat)
  | fall (nextPC : Nat)
  | fixed (dest : Nat)
  | branch (testPC yes no : Nat)
  | guard_ (testPC pass failPC : Nat) (operand : BranchOperand)
  | table (keys : Array WordCase) (defaultPC : Nat)
  | openJump (testPC : Nat) (conditional : Bool) (fall : Nat) (info : DispatchInfo)
  deriving Inhabited

structure Piece where
  pc : Nat
  endPC : Nat
  body : Region
  /-- Optional common continuation in the source graph. -/
  join : Option Nat := none
  deriving Inhabited

/-- Explicit exits of an existing local dispatcher. Keep the independently
    verified machine and reserve addressable entries for all of its outside
    successors. Unknown operands still resume in the original source image. -/
private def islandExits (cases : Array StateCase) : List Nat := Id.run do
  let inside := Std.HashSet.ofList (cases.toList.map (·.pc))
  let mut exits := []
  for c in cases do
    let some last := c.code.back? | continue
    let targets := c.successors.getD
      (c.dispatch.targets ++ (if last.opcode == 0x57 then [c.fallthrough] else []))
    for d in targets do
      if !inside.contains d && !exits.contains d then exits := d :: exits
  return exits.reverse

private def exitOf (pc endPC : Nat) : Region → Exit
  | .jump true w d => .branch (pc+w+1) d endPC
  | .jump false _ d => .fixed d
  | .computedJump cond code d => .openJump (pc+instrBytes code) cond endPC ⟨[d],[]⟩
  | .indirect cond cs => .openJump pc cond endPC cs
  | .dispatcher cs | .splitCycle cs _ => .island (islandExits cs)
  | .switchWord _ cs => .table cs endPC
  | .failPath k _ => .guard_ (pc+k.bytes) endPC (pc+k.bytes+1) k
  | .ops xs => if xs.back?.any SSA.boundaryAfter then .halt else .fall endPC
  | _ => .fall endPC

def Piece.exit (p : Piece) : Exit := exitOf p.pc p.endPC p.body

/-- A planned failure region prints the physical failure body in its child. -/
def Piece.shownEnd (p : Piece) : Nat :=
  match p.exit with | .guard_ _ _ failPC _ => failPC | _ => p.endPC

private def matchesImage (ops : Array Instr) (index : Std.HashMap Nat Nat) (entry : Nat × Piece) : Bool :=
  match index[entry.1]?, index[entry.2.endPC]?, entry.2.body.encode entry.1 with
  | some lo, some hi, some image =>
    entry.1 == entry.2.pc && entry.2.endPC == entry.1+entry.2.body.size &&
      decide (image.ops = ops.extract lo hi)
  | _,_,_ => false

structure Source where
  start : Nat
  endPC : Nat
  pieces : Std.HashMap Nat Piece
  ordered : Array Nat
  index : Std.HashMap Nat Nat
  labels : Std.HashSet Nat
  stackJumps : Std.HashSet Nat
  ops : Array Instr
  bytes : ByteArray
  auxdata : Option Auxdata
  physicalBytes : bytes.data = (ops.toList.flatMap Instr.encode).toArray
  parsedTrailer : auxdata = Auxdata.parse bytes
  located : pieces.toList.all (matchesImage ops index) = true

theorem Source.fragment_image (s : Source) {base : Nat} {p : Piece} (h : s.pieces[base]? = some p) :
    ∃ lo hi e, s.index[base]? = some lo ∧ s.index[p.endPC]? = some hi ∧
      p.body.encode base = some e ∧ p.pc = base ∧ p.endPC = base+p.body.size ∧ e.ops = s.ops.extract lo hi := by
  have ok := List.all_eq_true.mp s.located (base,p) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
  cases a : s.index[base]? with
  | none => simp [matchesImage,a] at ok
  | some lo =>
    cases b : s.index[p.endPC]? with
    | none => simp [matchesImage,a,b] at ok
    | some hi =>
      cases c : p.body.encode base with
      | none => simp [matchesImage,a,b,c] at ok
      | some enc =>
        simp only [matchesImage,a,b,c,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
        exact ⟨lo,hi,enc,rfl,rfl,rfl,ok.1.1.symm,ok.1.2,ok.2⟩

private structure Macros where
  atPC : Std.HashMap Nat Region := {}
  nonlocalEdges : Nat := 0

private def install (pc : Nat) (r : Region) (split : Bool) : StateM Macros Unit :=
  modify fun m => {m with atPC := m.atPC.insert pc r, nonlocalEdges := m.nonlocalEdges+split.toNat}

/-- A closed local region can move as a unit. A region with a transfer that
    needs another source piece is opened into its original blocks/children. -/
private def collect (pc : Nat) : Region → StateM Macros Bool
  | .payloadCases _ b => collect pc b
  | .seq a b => do
    let x ← collect pc a
    let y ← collect (pc+a.size) b
    return x && y
  | .ops ops => return ops.all fun i => i.opcode != 0x56 && i.opcode != 0x57
  | r@(.single k b) => do
    let ok ← collect (pc+k.bytes+1) b
    if ok then install pc r false
    return ok
  | r@(.diamond k w a b) => do
    let x ← collect (pc+k.bytes+1) a
    let y ← collect (pc+k.bytes+1+a.size+w+3) b
    if x && y then install pc r false
    return x && y
  | r@(.preLoop test k _ b) => do
    let ok ← collect (pc+1+instrBytes test+k.bytes+1) b
    if ok then install pc r false
    return ok
  | r@(.postLoop _ b) => do
    let ok ← collect (pc+1) b
    if ok then install pc r false
    return ok
  | r@(.failPath k body) => do
    let local_ ← collect (pc+k.bytes+1) body
    install pc r false
    return local_
  | r@(.require_ ..) | r@(.sharedGuard ..) => do
    install pc r false
    return true
  | .cloneJump c w copy => do install pc (.jump c w copy.target) true; return false
  | r@(.jump ..) | r@(.computedJump ..) | r@(.indirect ..) | r@(.switchWord ..) => do
    install pc r true
    return false
  | r@(.dispatcher ..) | r@(.splitCycle ..) => do
    install pc r true
    return false

private def preferred (m : Std.HashMap Nat Region) (pc : Nat) (r : Region) : Std.HashMap Nat Region :=
  if m.contains pc then m else m.insert pc r

/-- In addition to structured heads, keep entries at interior JUMPDESTs.
    Entering the middle of a loop/diamond gets its real source continuation. -/
def source? (tree : Region) (lines : Array SSA.Line) : Option Source := do
  let start := (lines[0]?.map (·.pc)).getD 0
  guard (start == 0)
  let (_,m) := (collect start tree).run {}
  let ops := lines.map (·.instruction)
  guard (m.nonlocalEdges > 0 || hasDetachedStart ops)
  let bytes : ByteArray := ⟨(ops.toList.flatMap Instr.encode).toArray⟩
  let aux := Auxdata.parse bytes
  let enc ← tree.encode start
  let checked ← enc.checkedCode start
  guard (checked = ops.toList)
  guard ((SSA.fragment start ⟨start,0,[]⟩ checked).lines = lines)
  let img := Graph.indexAt start bytes ops.toList
  let dispatch := Std.HashMap.ofList enc.dispatch.toList
  let hints := Std.HashMap.ofList (enc.dispatch.toList.map fun (p,d) => (p,d.targets))
  let flow := Graph.shapeFacts {image := img, hints}
  let finish := img.offsets.back!
  let mut table := m.atPC
  let mut marks : Std.HashSet Nat := {start,finish}
  let mut joins : Std.HashMap Nat Nat := {}
  let mut stackJumps : Std.HashSet Nat := {}
  for (b,bi) in img.blocks.toList.zipIdx do
    marks := marks.insert b.pc
    let some last := b.lines.back? | continue
    if let some j := (flow.postdom[bi]?.bind (img.blocks[·]?)) <|>
        (flow.normalPostdom[bi]?.bind (img.blocks[·]?)) then
      joins := joins.insert last.pc j.pc
    let opc := last.instruction.opcode
    if opc == 0x56 && last.inputs[0]?.any (fun r => r matches .entry ..) then
      stackJumps := stackJumps.insert last.pc
    if opc == 0x56 || opc == 0x57 then
      table := preferred table last.pc (.indirect (opc == 0x57) (dispatch.getD last.pc {}))
      if let some (w,d) := b.literal? then
        if img.labels.contains d then
          table := preferred table (last.pc-(w+1)) (.jump (opc == 0x57) w d)
  for (p,r) in table.toList do
    marks := (marks.insert p).insert (p+r.size)
  let starts := img.offsets.filter marks.contains
  let mut pieces : Std.HashMap Nat Piece := {}
  for i in [:starts.size-1] do
    let p := starts[i]!
    let a ← img.index[p]?
    let b ← img.index[starts[i+1]!]?
    let r := table[p]?.getD (.ops (ops.extract a b))
    let endPC := p+r.size
    guard (p < endPC)
    let exits := exitOf p endPC r
    let join := match exits with
      | .branch j .. | .openJump j .. => joins[j]?
      | .table cs _ => cs[0]?.bind fun c => joins[p+c.size-1]?
      | _ => none
    pieces := pieces.insert p ⟨p,endPC,r,join⟩
  if h : pieces.toList.all (matchesImage ops img.index) then
    return ⟨start,finish,pieces,starts.pop,img.index,img.labels,stackJumps,ops,bytes,aux,rfl,rfl,h⟩
  else none

end Decompiler.Reading
