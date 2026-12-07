import Decompiler.Memory.RangeFlow
import Decompiler.IR.Memory
import Decompiler.IR.DefUse
import Decompiler.Memory.Text

namespace Decompiler.MemoryPresentation
open EvmSemantics IR MemoryRange MemoryRangeFlow

/-- A representation decision belongs to a connected group of memory uses,
    not to an isolated instruction. `memory` includes every access in a group
    with a residual byte consumer. Other groups may retain their scalar view. -/
structure Plan where
  memory : Std.HashSet Nat := {}
  loads : Std.HashMap Nat Nat := {}
  stores : Std.HashMap Nat Nat := {}
  origins : Std.HashMap Nat (List Nat) := {}
  writers : Std.HashSet Nat := {}
  complete : Bool := true
  deriving Inhabited

private structure Access where
  pc : Nat
  opcode : UInt8
  reads : List Window
  writes : List Window
  sources : List Nat
  offset : Option Nat
  scalarRead : Bool
  valueRead : Bool
  valueWrite : Bool
  deriving Inhabited

private def single (r : Range) : Option Nat := if r.lo == r.hi then some r.lo else none

private def nonempty (windows : List Window) : List Window := windows.filter (·.size.hi != 0)

private def overlaps (a b : List Window) : Bool :=
  a.any fun x => b.any fun y => !x.disjoint y

/-- Missing range certificates preserve the original conservative byte
    representation. Literal source operands and existing checked operands
    still give exact windows; numeric candidate lists are never consulted. -/
private def fallback (body : Body) (lines : Array SSA.Line) (mode : MemoryMode) :
    Array Row × Array (List Nat) := Id.run do
  let mut rows := Array.replicate body.statements.size ({} : Row)
  let mut edges := Array.replicate body.statements.size ([] : List Nat)
  let mut constants : Std.HashMap SSA.Ref UInt256 := {}
  for line in lines do
    let i := body.atPC (UInt256.ofNat line.pc)
    let args := line.inputs.map fun r =>
      {range := (constants[r]?.map (Range.exact ∘ UInt256.toNat)).getD Range.top : Value}
    let s : State := {stack := args}
    let mut row := observe s i
    let rule := mode.ruleAt line.pc
    if let some p := rule.offset then
      if i.action == .state .memoryLoad then
        row := {row with offset := some p,range := Range.exact p,reads := [⟨Range.exact p,Range.exact 32⟩]}
      if i.action == .state .memoryStore then
        row := {row with offset := some p,range := Range.exact p,writes := [⟨Range.exact p,Range.exact 32⟩]}
    rows := rows.setIfInBounds line.pc row
    -- SSA inputs are uses, not a physical stack prefix: DUP has one input
    -- and SWAP has two even when their stack-depth requirement is larger.
    -- Testing stack height here would cut valid paths at DUP2/SWAP2, leaving
    -- later scalar reads disconnected from preceding explicit writes.
    let fall := ((UInt256.ofNat line.pc) + UInt256.ofNat i.span).toNat
    let next := match i.action with
      | .stop | .invalid | .unavailable | .system .RETURN | .system .REVERT
      | .system .SELFDESTRUCT | .system .INVALID => []
      | .branch cond => MemoryValue.branchTargets ⟨cond,fall⟩ body.image.targets
          (args[0]?.bind fun a => single a.range) (args[1]?.bind fun a => single a.range)
      | _ => [fall]
    edges := edges.setIfInBounds line.pc next
    if let some out := line.output then
      let value := match i.action with
        | .constant n => some n
        | .expression f => do
          let xs ← line.inputs.mapM (constants[·]?)
          match f,xs with
          | .unary op,[a] => some (op.apply a)
          | .binary op,[a,b] => some (op.apply a b)
          | .ternary op,[a,b,c] => some (op.apply a b c)
          | _,_ => none
        | _ => match rule.word with | some (.literal n) => some n | _ => none
      if let some n := value then constants := constants.insert out n
  return (rows,edges)

private def connect (graph : Array (List Nat)) (a b : Nat) : Array (List Nat) :=
  if a == b then graph else
  let graph := if (graph[a]?.getD []).contains b then graph else graph.modify a (b :: ·)
  if (graph[b]?.getD []).contains a then graph else graph.modify b (a :: ·)

private def allMemory (accesses : Array Access) : Plan :=
  {memory := Std.HashSet.ofList (accesses.toList.map (·.pc)),complete := false}

private def memoryOpcode (op : UInt8) : Bool :=
  [0x20,0x37,0x39,0x3c,0x3e,0x51,0x52,0x53,0x59,0x5e,
   0xa0,0xa1,0xa2,0xa3,0xa4,0xf0,0xf1,0xf2,0xf3,0xf4,0xf5,0xfa,0xfd].contains op

/-- Close possible byte dependencies through the complete source control
    graph. A residual read makes its reaching writes explicit; a scalar read
    connected to one of those writers becomes explicit too. This prevents a
    hidden mutable-memory edge from crossing an apparent pure-value region.

    We intentionally do not stop at an intervening store: two aliases are
    kept in one display region even when only the latest writer is live.
    Proven disjoint windows remain independent. Budget exhaustion selects
    explicit memory for the affected listing rather than a partial closure. -/
def build (source : ByteArray) (lines : Array SSA.Line) (mode : MemoryMode)
    (ranges : Option MemoryRangeFlow.Plan := none) : Plan := Id.run do
  -- Standalone source slices keep absolute PCs. They have no whole-program
  -- certificate and must not index a zero-based byte array by those PCs.
  if (lines[0]?.any (·.pc != 0)) || lines.any (·.pc ≥ source.size) then
    return {memory := Std.HashSet.ofList ((lines.toList.filter (fun l => memoryOpcode l.instruction.opcode)).map (·.pc)),
            complete := false}
  let fork := (ranges.map (·.fork)).getD .Osaka
  let body := Body.compile (Code.compile source) fork
  let (oldRows,oldEdges) := fallback body lines mode
  let (rows,edges) := match ranges with
    | some p => if p.matchesBody body then summaries body p.states else (oldRows,oldEdges)
    | none => (oldRows,oldEdges)
  let n := body.statements.size
  let mut known : Std.HashMap Nat Row := {}
  for line in lines do
    let r := rows[line.pc]?.getD {}
    let old := oldRows[line.pc]?.getD {}
    -- Unreachable source islands have no certificate context. They still
    -- print their real memory effects rather than inheriting an empty row.
    let r := if r.reads.isEmpty && r.writes.isEmpty then old else r
    known := known.insert line.pc r
  let scalarSources := fun (r : Row) =>
    r.offset.isSome && !r.sources.isEmpty && r.sources.all fun pc =>
      (known[pc]?).any fun w => w.offset == r.offset && w.writes.any (·.size == Range.exact 32)
  let mut producers : Std.HashSet Nat := {}
  for line in lines do
    let r := known.getD line.pc {}
    if line.instruction.opcode == 0x51 && (mode.ruleAt line.pc).word.isNone && scalarSources r then
      for pc in r.sources do producers := producers.insert pc
  let mut accesses := #[]
  for line in lines do
    let r := known.getD line.pc {}
    let reads := nonempty r.reads
    let writes := nonempty r.writes
    if reads.isEmpty && writes.isEmpty then continue
    let op := line.instruction.opcode
    let rule := mode.ruleAt line.pc
    let scalarRead := op == 0x51 && rule.word.isNone && scalarSources r
    let valueRead := reads.isEmpty || (op == 0x51 && (rule.word.isSome || scalarRead)) ||
      ((op == 0x20 || op == 0xf3 || op == 0xfd || (0xa0 ≤ op && op ≤ 0xa4)) && rule.bytes.isSome)
    let named := rule.offset.any fun p => (mode.ruleAt (line.pc+1)).parameters.contains p
    let valueWrite := writes.isEmpty || (op == 0x52 && (rule.internalStore || named || producers.contains line.pc))
    accesses := accesses.push ⟨line.pc,op,reads,writes,r.sources,r.offset,scalarRead,valueRead,valueWrite⟩
  let mut byPC : Array (Option Access) := Array.replicate n none
  let mut parents := Array.replicate n ([] : List Nat)
  for a in accesses do byPC := byPC.setIfInBounds a.pc (some a)
  for pc in [:n] do
    let next := if (edges[pc]?.getD []).isEmpty then oldEdges[pc]?.getD [] else edges[pc]?.getD []
    for dst in next do
      if dst < n && !(parents[dst]!).contains pc then parents := parents.modify dst (pc :: ·)
  let mut graph := Array.replicate n ([] : List Nat)
  let mut spent := 0
  let budget := max 100000 (min 8000000 (512*lines.size+1024))
  for a in accesses do
    let rule := mode.ruleAt a.pc
    for writer in a.sources ++ rule.wordSource.toList ++ rule.byteSources.filterMap id do
      if writer < n then graph := connect graph a.pc writer
    if a.reads.isEmpty then continue
    let mut pending := parents[a.pc]!
    let mut seen : Std.HashSet Nat := Std.HashSet.ofList pending
    for _ in [:n+1] do
      let pc :: rest := pending | break
      pending := rest
      spent := spent+1
      if spent > budget then return allMemory accesses
      if let some writer := byPC[pc]?.join then
        if (!writer.writes.isEmpty && a.opcode == 0x59) || overlaps a.reads writer.writes then
          graph := connect graph a.pc pc
      for pred in parents[pc]! do
        unless seen.contains pred do
          seen := seen.insert pred
          pending := pred :: pending
    if !pending.isEmpty then return allMemory accesses
  let mut pending := (accesses.toList.filter fun a => !a.valueRead || !a.valueWrite).map (·.pc)
  let mut memory : Std.HashSet Nat := Std.HashSet.ofList pending
  for _ in [:2*n+1] do
    let pc :: rest := pending | break
    pending := rest
    for next in graph[pc]! do
      unless memory.contains next do
        memory := memory.insert next
        pending := next :: pending
  if !pending.isEmpty then return allMemory accesses
  let mut plan : Plan := {memory}
  for a in accesses do
    if a.opcode == 0x51 && memory.contains a.pc && !a.sources.isEmpty then
      plan := {plan with origins := plan.origins.insert a.pc a.sources}
      for writer in a.sources do plan := {plan with writers := plan.writers.insert writer}
    if a.scalarRead && !memory.contains a.pc then
      if let some p := a.offset then
        plan := {plan with loads := plan.loads.insert a.pc p}
        for writer in a.sources do plan := {plan with stores := plan.stores.insert writer p}
  return plan

/-- Recompute presentation uses when a group falls back to memory. Keeping
    the old scalar def-use graph could hide the address/RHS of a now visible
    store, or silently substitute a load which the listing prints explicitly.
    The actual executable's `Program.valueFlow` is not changed here. -/
def Plan.flow (plan : Plan) (source : ByteArray) (lines : Array SSA.Line)
    (mode : MemoryMode) (old : DefUse) : DefUse :=
  -- DefUse.compile is indexed from byte zero. A standalone absolute-PC
  -- slice must retain its definitions rather than reuse mismatched indices.
  if (lines[0]?.any (·.pc != 0)) || lines.any (·.pc ≥ source.size) then {} else
  let writers := mode.writers
  let at_ := fun pc =>
    let r := if plan.memory.contains pc then ({} : Flow.Rule) else mode.ruleAt pc
    let parts := r.bytes.map fun xs => xs.zipIdx.map fun (op,k) =>
      (r.byteSources[k]?.join,match op with | .input n => some n | _ => none)
    let stable := r.bytes.any fun xs => xs.zipIdx.all fun (op,k) => match op with
      | .argument _ => (r.byteSources[k]?.join).isSome
      | _ => true
    {word := if plan.loads.contains pc then none else r.wordSource
     bytes := parts, immutableBytes := stable
     inputWrite := r.stored.bind fun op => match op with | .input n => some n | _ => none
     hiddenStore := !plan.memory.contains pc && !plan.stores.contains pc &&
       r.internalStore && !writers.contains pc : MemoryUses}
  if old.enabled then DefUse.compile source (lines.toList.map (·.instruction)) old.entries at_ else old

end Decompiler.MemoryPresentation
