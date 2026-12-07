import Decompiler.Graph
import Decompiler.Reading.WordSources

namespace Decompiler.IR.EntryFlow
open EvmSemantics SSA Reading.Operand

abbrev Table := Std.HashMap Nat WordSources

structure Exit where
  words : WordSources
  direct : List Nat
  openTarget : Bool

/-- A dynamic target opens every legal entry. The solver and the independent
    checker use the source label set, including destinations absent from hints. -/
def transfer (img : Graph.Image) (effects : Array Effect) (b : Graph.Block) (incoming : WordSources) : Exit := Id.run do
  let mut f := incoming
  let mut dst := []
  let mut open_ := false
  let mut falls := true
  let start := img.index.getD b.pc 0
  for (l,k) in b.lines.toList.zipIdx do
    let op := l.instruction.opcode
    if op == 0x56 || op == 0x57 then
      if let some (.literal t) := lookup f 0 then
        if img.labels.contains t.toNat then dst := [t.toNat]
      else open_ := true
    falls := !boundaryAfter l.instruction || op == 0x57
    f := transferWords l.pc (effects[start+k]?.getD .unknown) true f
  if falls && img.blockIndex.contains b.nextPC then dst := b.nextPC :: dst
  return ⟨f,dst,open_⟩

def accepts (table : Table) (pc : Nat) (facts : WordSources) :=
  table[pc]?.any (covers facts)

def validates (img : Graph.Image) (effects : Array Effect) (table : Table) : Bool :=
  accepts table 0 #[] && Id.run do
    let mut open_ := false
    for (pc,facts) in table.toList do
      let some b := img.blockIndex[pc]?.bind (img.blocks[·]?) | return false
      let out := transfer img effects b facts
      unless out.direct.all (fun d => accepts table d out.words) do return false
      open_ := open_ || out.openTarget
    return !open_ || img.sortedLabels.all (fun d => accepts table d #[])

private structure Work where
  table : Table := {}
  pending : List Nat := []
  queued : Std.HashSet Nat := {}

private def Work.add (w : Work) (pc : Nat) (f : WordSources) : Work :=
  match w.table[pc]? with
  | some old =>
    if covers f old then w
    else
      let table := w.table.insert pc (meet old f)
      if w.queued.contains pc then {w with table}
      else ⟨table,pc::w.pending,w.queued.insert pc⟩
  | none =>
    let table := w.table.insert pc f
    if w.queued.contains pc then {w with table}
    else ⟨table,pc::w.pending,w.queued.insert pc⟩

def analyze (img : Graph.Image) : Table := Id.run do
  if !img.blockIndex.contains 0 then return {}
  let effects := img.offsets.map (callerAtPC img.code)
  let mut w := ({} : Work).add 0 #[]
  let mut open_ := false
  for _ in [:8*img.blocks.size+128] do
    let pc::rest := w.pending | break
    w := {w with pending := rest,queued := w.queued.erase pc}
    let some blk := img.blockIndex[pc]?.bind (img.blocks[·]?) | continue
    let out := transfer img effects blk (w.table.getD pc #[])
    for d in out.direct do w := w.add d out.words
    if out.openTarget && !open_ then
      for d in img.sortedLabels do w := w.add d #[]
      open_ := true
  if !w.pending.isEmpty || !validates img effects w.table then return {}
  return w.table.filter (fun _ facts => facts.any Option.isSome)

end Decompiler.IR.EntryFlow
