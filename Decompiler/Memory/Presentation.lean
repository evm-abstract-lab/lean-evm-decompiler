import Decompiler.Memory.RangeFlow
import Decompiler.IR.Memory
import Decompiler.IR.DefUse
import Decompiler.Memory.Text

namespace Decompiler.MemoryPresentation
open EvmSemantics IR MemoryRange MemoryRangeFlow

/-- Read forwarding and materializing a memory effect are separate decisions.
    `loads` reads a value captured at every reaching store in `stores`.
    A store may both capture that value and belong to `memory`: later byte
    consumers still need its physical effect. Neither decision invalidates
    an existing checked word/byte operand at another instruction. -/
structure Plan where
  memory : Std.HashSet Nat := {}
  loads : Std.HashMap Nat Nat := {}
  stores : Std.HashMap Nat Nat := {}
  hiddenStores : Std.HashSet Nat := {}
  origins : Std.HashMap Nat (List Nat) := {}
  writers : Std.HashSet Nat := {}
  aligned : Bool := true
  complete : Bool := true
  deriving Inhabited

private structure Access where
  pc : Nat
  opcode : UInt8
  reads : List Window
  writes : List Window
  sources : List Nat
  offset : Option Nat
  valueRead : Bool
  deriving Inhabited

private def single (r : Range) : Option Nat := if r.lo == r.hi then some r.lo else none

private def nonempty (windows : List Window) : List Window := windows.filter (·.size.hi != 0)

private def flowWindow (w : Flow.Window) : Window :=
  ⟨(w.offset.map Range.exact).getD Range.top,(w.size.map Range.exact).getD Range.top⟩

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
      if i.action == .hash || i.action == .system .RETURN || i.action == .system .REVERT ||
          (0xa0 ≤ line.instruction.opcode && line.instruction.opcode ≤ 0xa4) then
        let width := (rule.size.map Range.exact).getD ((row.reads.head?.map (·.size)).getD Range.top)
        row := {row with offset := some p,range := Range.exact p,reads := [⟨Range.exact p,width⟩]}
    if let some call := rule.call then
      row := {row with reads := [flowWindow call.input],writes := [flowWindow call.output]}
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

private def memoryOpcode (op : UInt8) : Bool :=
  [0x20,0x37,0x39,0x3c,0x3e,0x51,0x52,0x53,0x59,0x5e,
   0xa0,0xa1,0xa2,0xa3,0xa4,0xf0,0xf1,0xf2,0xf3,0xf4,0xf5,0xfa,0xfd].contains op

/-- Residual byte uses and MSIZE have different lifetimes. A full overwrite
    can kill a byte demand, but cannot undo the memory extent observed by
    MSIZE. Joining different windows widens to all bytes, so each point can
    grow only three times (first window, all bytes, and extent). -/
private structure Demand where
  bytes : Option Window := none
  extent : Bool := false
  deriving BEq, Inhabited

private def Demand.join (a b : Demand) : Demand :=
  {bytes := match a.bytes,b.bytes with
    | none,w | w,none => w
    | some x,some y => some (if x == y then x else {})
   extent := a.extent || b.extent}

private def Demand.before (a : Access) (d : Demand) : Demand :=
  -- Only MSTORE is used as a must-overwrite here. In particular, a CALL's
  -- output capacity is an upper bound, not a promise to write that many
  -- bytes. COPY operations conservatively retain their predecessor demand;
  -- their own source reads are seeded independently below.
  if a.opcode != 0x52 then d else
  let bytes := d.bytes.filter fun wanted => !(a.offset.any fun p =>
    p ≤ wanted.start.lo && wanted.start.hi+wanted.size.hi ≤ p+32)
  {d with bytes}

private def Demand.observes (d : Demand) (writes : List Window) : Bool :=
  !writes.isEmpty && (d.extent || d.bytes.any fun read => writes.any fun w => !read.disjoint w)

/-- Preserve all old pointwise operands, then add captures for validated
    reaching definitions. Only unresolved byte consumers propagate a demand
    backwards through the directed control graph. A complete overwrite cuts
    older byte dependencies; there is no undirected region closure that can
    turn an already known word or byte sequence back into a memory read.

    Running out of the display budget retains every store, while preserving
    the old operands and the independently checked new captures. -/
def build (source : ByteArray) (lines : Array SSA.Line) (mode : MemoryMode)
    (ranges : Option MemoryRangeFlow.Plan := none) : Plan := Id.run do
  -- Standalone source slices keep absolute PCs. They have no whole-program
  -- certificate and must not index a zero-based byte array by those PCs.
  if (lines[0]?.any (·.pc != 0)) || lines.any (·.pc ≥ source.size) then
    return {memory := Std.HashSet.ofList ((lines.toList.filter (fun l => memoryOpcode l.instruction.opcode)).map (·.pc)),
            aligned := false,complete := false}
  let fork := (ranges.map (·.fork)).getD .Osaka
  let body := Body.compile (Code.compile source) fork
  let (oldRows,oldEdges) := fallback body lines mode
  let (rows,edges) := match ranges with
    | some p => if p.matchesBody body then (p.rows,p.edges) else (oldRows,oldEdges)
    | none => (oldRows,oldEdges)
  let n := body.statements.size
  let mut known : Std.HashMap Nat Row := {}
  let mut opcodes : Std.HashMap Nat UInt8 := {}
  for line in lines do
    let r := rows[line.pc]?.getD {}
    let old := oldRows[line.pc]?.getD {}
    -- Unreachable source islands have no certificate context. They still
    -- print their real memory effects rather than inheriting an empty row.
    let r := if r.reads.isEmpty && r.writes.isEmpty then old else r
    known := known.insert line.pc r
    opcodes := opcodes.insert line.pc line.instruction.opcode
  let scalarSources := fun (r : Row) =>
    r.offset.isSome && !r.sources.isEmpty && r.sources.all fun pc =>
      opcodes[pc]? == some 0x52 && (known[pc]?).any fun w =>
        w.offset == r.offset && w.writes == [⟨Range.exact (r.offset.getD 0),Range.exact 32⟩]
  let mut plan : Plan := {}
  -- Old .argument operands also need real assignments, even if the same
  -- store is needed by a raw byte consumer. A visible mstore alone does not
  -- define the printed scalar name.
  for line in lines do
    let rule := mode.ruleAt line.pc
    if line.instruction.opcode == 0x52 then
      if let some p := rule.offset then
        if (mode.ruleAt (line.pc+1)).parameters.contains p then
          plan := {plan with stores := plan.stores.insert line.pc p}
  for line in lines do
    let r := known.getD line.pc {}
    if line.instruction.opcode == 0x51 && (mode.ruleAt line.pc).word.isNone && scalarSources r then
      if let some p := r.offset then
        -- Every dynamic occurrence of each writer must have this one fixed
        -- offset. A PC reused at another address cannot name this field.
        if r.sources.all (fun pc => (plan.stores[pc]?).all (· == p)) then
          plan := {plan with loads := plan.loads.insert line.pc p}
          for pc in r.sources do plan := {plan with stores := plan.stores.insert pc p}
  let mut accesses := #[]
  for line in lines do
    let r := known.getD line.pc {}
    let reads := nonempty r.reads
    let writes := nonempty r.writes
    let op := line.instruction.opcode
    if !memoryOpcode op then continue
    let rule := mode.ruleAt line.pc
    let knownValue := (op == 0x51 && (rule.word.isSome || plan.loads.contains line.pc)) ||
      ((op == 0x20 || op == 0xf3 || op == 0xfd || (0xa0 ≤ op && op ≤ 0xa4)) && rule.bytes.isSome)
    let valueRead := reads.isEmpty || knownValue
    accesses := accesses.push ⟨line.pc,op,reads,writes,r.sources,r.offset,valueRead⟩
    -- Non-word effects use explicit memory syntax. Known word/byte operands
    -- keep their value syntax, irrespective of which stores stay visible.
    if op != 0x52 && !knownValue then
      plan := {plan with memory := plan.memory.insert line.pc}
    if op == 0x51 && !valueRead && !r.sources.isEmpty then
      plan := {plan with origins := plan.origins.insert line.pc r.sources}
      for writer in r.sources do plan := {plan with writers := plan.writers.insert writer}
  let mut byPC : Array (Option Access) := Array.replicate n none
  let mut parents := Array.replicate n ([] : List Nat)
  let mut successors := Array.replicate n ([] : List Nat)
  for a in accesses do byPC := byPC.setIfInBounds a.pc (some a)
  for pc in [:n] do
    let next := if (edges[pc]?.getD []).isEmpty then oldEdges[pc]?.getD [] else edges[pc]?.getD []
    successors := successors.set! pc next
    for dst in next do
      if dst < n && !(parents[dst]!).contains pc then parents := parents.modify dst (pc :: ·)
  let mut needs := Array.replicate n ({} : Demand)
  let mut pending := []
  for a in accesses do
    if a.valueRead then continue
    let demand := if a.opcode == 0x59 then {extent := true : Demand} else
      a.reads.foldl (fun d w => d.join {bytes := some w}) ({} : Demand)
    needs := needs.set! a.pc demand
    pending := a.pc :: pending
  let mut spent := 0
  let budget := max 100000 (min 8000000 (512*lines.size+1024))
  for _ in [:4*n+1] do
    let pc :: rest := pending | break
    pending := rest
    if spent > budget then
      plan := {plan with complete := false}
      break
    for pred in parents[pc]! do
      spent := spent+1
      let before := (byPC[pred]!).map (fun a => Demand.before a needs[pc]!) |>.getD needs[pc]!
      let joined := needs[pred]!.join before
      if joined != needs[pred]! then
        needs := needs.set! pred joined
        pending := pred :: pending
  if !pending.isEmpty then plan := {plan with complete := false}
  for a in accesses do
    if a.opcode != 0x52 then continue
    let visible := !plan.complete || successors[a.pc]!.any fun pc =>
      (needs[pc]?).any (·.observes a.writes)
    if visible then plan := {plan with memory := plan.memory.insert a.pc}
    else if !plan.stores.contains a.pc then
      plan := {plan with hiddenStores := plan.hiddenStores.insert a.pc}
  return plan

/-- Keep captured RHS values and raw-store operands live. Forwarded loads
    remain read-point snapshots (`vPC = memN`): substituting a mutable memN
    name at a later consumer could read a subsequent capture instead.
    The actual executable's `Program.valueFlow` is not changed here. -/
def Plan.flow (plan : Plan) (source : ByteArray) (lines : Array SSA.Line)
    (mode : MemoryMode) (old : DefUse) : DefUse :=
  -- DefUse.compile is indexed from byte zero. A standalone absolute-PC
  -- slice must retain its definitions rather than reuse mismatched indices.
  if (lines[0]?.any (·.pc != 0)) || lines.any (·.pc ≥ source.size) then {} else
  let at_ := fun pc =>
    let r := mode.ruleAt pc
    let parts := r.bytes.map fun xs => xs.zipIdx.map fun (op,k) =>
      (r.byteSources[k]?.join,match op with | .input n => some n | _ => none)
    let stable := r.bytes.any fun xs => xs.zipIdx.all fun (op,k) => match op with
      | .argument _ => (r.byteSources[k]?.join).isSome
      | _ => true
    {word := if plan.loads.contains pc then none else r.wordSource
     bytes := parts, immutableBytes := stable
     inputWrite := r.stored.bind fun op => match op with | .input n => some n | _ => none
     hiddenStore := plan.hiddenStores.contains pc : MemoryUses}
  if old.enabled then DefUse.compile source (lines.toList.map (·.instruction)) old.entries at_ else old

end Decompiler.MemoryPresentation
