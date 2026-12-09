import Decompiler.Memory.DemandSpan
import Decompiler.Memory.ByteNormalize
import Decompiler.Reading.Finalize

namespace Decompiler.MemoryPresentation.ResidualDemand

open EvmSemantics MemoryRange MemoryRangeFlow

/-- A residual read keeps the identity of its already evaluated address.
    Relative byte endpoints are naturals, so a word-sized start address does
    not make the end of a memory access wrap at the word modulus. `envelope`
    is retained independently and is the safe fallback when that identity is
    rebound on an incoming edge or by a repeated source instruction. -/
structure Symbolic where
  base : Expr
  relative : List ByteSpan
  envelope : List ByteSpan
  deriving BEq, Inhabited

/-- A write's natural interval in coordinates relative to `base`. A reversed
    distance can cover only a prefix at or above the base; subtraction below
    the base is deliberately not represented by unsigned word arithmetic. -/
def relativeCut (base write : Expr) (width : Nat) (facts : List MemoryBytes.Fact := []) :
    Option ByteSpan :=
  match MemoryBytes.ByteNormalize.distanceUnder facts base write with
  | some offset => some ⟨offset,offset+width⟩
  | none => match MemoryBytes.ByteNormalize.distanceUnder facts write base with
    | some offset => some ⟨0,width-offset⟩
    | none => none

def Symbolic.subtract (query : Symbolic) (write : Expr) (width : Nat)
    (facts : List MemoryBytes.Fact := []) : Symbolic :=
  match relativeCut query.base write width facts with
  | some cut => {query with relative := ByteSpans.subtract query.relative cut}
  | none => query

def Symbolic.subtractAbsolute (query : Symbolic) (cut : ByteSpan) : Symbolic :=
  {query with envelope := ByteSpans.subtract query.envelope cut}

def Symbolic.nonempty (query : Symbolic) : Bool :=
  !query.relative.isEmpty && !query.envelope.isEmpty

def Symbolic.mayObserve (query : Symbolic) (writes : List Window)
    (write : Option Expr) (facts : List MemoryBytes.Fact := []) : Bool :=
  writes.any fun window =>
    ByteSpans.observes query.envelope [window] &&
      match write.bind (relativeCut query.base · window.size.hi facts) with
      | none => true
      | some cut => query.relative.any (·.overlaps cut)

/-- One reader's demand. Numeric and symbolic alternatives are kept apart:
    losing a snapshot on one predecessor must not pretend it is available on
    every predecessor, nor discard the demand carried by that predecessor. -/
structure Demand where
  bytes : List ByteSpan := []
  symbolic : Option Symbolic := none
  extent : Bool := false
  deriving BEq, Inhabited

def Demand.join (left right : Demand) : Demand :=
  let bytes := ByteSpans.join left.bytes right.bytes
  let extent := left.extent || right.extent
  match left.symbolic,right.symbolic with
  | none,none => ⟨bytes,none,extent⟩
  | some value,none | none,some value => ⟨bytes,some value,extent⟩
  | some a,some b =>
    if a.base == b.base then
      ⟨bytes,some ⟨a.base,ByteSpans.join a.relative b.relative,
        ByteSpans.join a.envelope b.envelope⟩,extent⟩
    else
      -- Different environments are never unified merely because their
      -- numerical ranges happen to be equal.
      ⟨ByteSpans.join bytes (ByteSpans.join a.envelope b.envelope),none,extent⟩

def Demand.ofRead (reads : List Window) (base : Option Expr) (extent : Bool) : Demand :=
  let bytes := reads.flatMap ByteSpan.ofWindow
  match reads,base with
  | [window],some expression =>
    if window.size.hi == 0 then ⟨[],none,extent⟩ else
      ⟨[],some ⟨expression,[⟨0,window.size.hi⟩],bytes⟩,extent⟩
  | _,_ => ⟨bytes,none,extent⟩

/-- `entry` references are rebound when entering their block. Word outputs
    are rebound when their actual producer executes again. This transition
    runs on every real predecessor edge, before comparing that predecessor's
    write address with the query. It therefore cannot equate separate loop
    iterations just because both definitions have the same source PC. -/
def rebound (entry : Nat) (output : Option SSA.Ref) (reference : SSA.Ref) : Bool :=
  output == some reference || match reference with
    | .entry block _ => block == entry
    | _ => false

def Demand.cross (demand : Demand) (entry : Nat) (output : Option SSA.Ref) : Demand :=
  match demand.symbolic with
  | none => demand
  | some query =>
    let changed := (Reading.Finalize.refs query.base).any (rebound entry output)
    if changed then
      {demand with bytes := ByteSpans.join demand.bytes query.envelope,symbolic := none}
    else demand

def Demand.subtractAbsolute (demand : Demand) (cut : ByteSpan) : Demand :=
  {demand with
    bytes := ByteSpans.subtract demand.bytes cut
    symbolic := demand.symbolic.map (·.subtractAbsolute cut)}

def Demand.subtractSymbolic (demand : Demand) (write : Expr) (width : Nat)
    (facts : List MemoryBytes.Fact := []) : Demand :=
  {demand with symbolic := demand.symbolic.map (·.subtract write width facts)}

def Demand.pruneEmpty (demand : Demand) : Demand :=
  {demand with symbolic := demand.symbolic.filter Symbolic.nonempty}

/-- Only definite MSTORE/MSTORE8 writes kill predecessor byte demand. In
    particular, a CALL output capacity is not a guaranteed overwrite; COPY
    operations also retain predecessor demand until a separate source-window
    transposition has been justified. Memory extent is never killed here. -/
def Demand.before (demand : Demand) (opcode : UInt8) (offset : Option Nat)
    (write : Option Expr) (facts : List MemoryBytes.Fact := []) : Demand :=
  if opcode != 0x52 && opcode != 0x53 then demand else
  let width := if opcode == 0x52 then 32 else 1
  let absolute := offset.map fun start => (⟨start,start+width⟩ : ByteSpan)
  let demand := (absolute.map demand.subtractAbsolute).getD demand
  let demand := (write.map (demand.subtractSymbolic · width facts)).getD demand
  demand.pruneEmpty

def Demand.observes (demand : Demand) (writes : List Window) (write : Option Expr)
    (facts : List MemoryBytes.Fact := []) : Bool :=
  !writes.isEmpty && (demand.extent || ByteSpans.observes demand.bytes writes ||
    demand.symbolic.any (·.mayObserve writes write facts))

structure Access where
  pc : Nat
  opcode : UInt8
  reads : List Window
  writes : List Window
  offset : Option Nat
  valueRead : Bool
  readBase : Option Expr := none
  writeBase : Option Expr := none
  /-- Common facts at this exact source checkpoint. The solver uses them only
      while comparing a still-live reader snapshot with this writer; facts
      are never transported backwards across another source transition. -/
  facts : List MemoryBytes.Fact := []
  deriving Inhabited

/-- A real predecessor transition on which a reader's address snapshot was
    retired. References identify the actual source definition or block-entry
    formal that can receive another dynamic value on this transition. -/
structure IdentityLoss where
  predecessor : Nat
  successor : Nat
  references : List SSA.Ref
  deriving BEq, Inhabited

/-- Diagnostics from one execution of the production worklist, indexed by
    the original residual reader. PC/edge arrays are deduplicated source sites;
    `processed` and `identityLossVisits` count actual propagation events.

    A cut is an observed transfer event, not a claim that every incoming path
    is covered. Reprocessing can arise at a join as well as at a loop, so it
    is deliberately not reported as a loop or as a cycle cut. -/
structure ReaderReport where
  pc : Nat
  opcode : UInt8
  reads : List Window
  readBase : Option Expr
  writerPCs : Array Nat := #[]
  numericWriterPCs : Array Nat := #[]
  symbolicWriterPCs : Array Nat := #[]
  extentWriterPCs : Array Nat := #[]
  identityLossEdges : Array IdentityLoss := #[]
  identityLossVisits : Nat := 0
  cutPCs : Array Nat := #[]
  fullCutPCs : Array Nat := #[]
  reprocessedPCs : Array Nat := #[]
  processed : Nat := 0
  complete : Bool := true
  budgetExhausted : Bool := false
  deriving Inhabited

structure Result where
  writers : Std.HashSet Nat := {}
  readers : Array ReaderReport := #[]
  /-- False only when no residual analysis was run, for example for a
      standalone absolute-PC source slice without a whole-program graph. -/
  analyzed : Bool := false
  complete : Bool := true
  processed : Nat := 0
  /-- These writers are preserved because the global work budget was spent;
      they are not attributed to unread or unvisited consumer paths. -/
  budgetFallback : Bool := false
  /-- Context nodes may share one source PC. Reports and visible writer
      decisions continue to use physical instruction identities. -/
  contextual : Bool := false
  controlNodes : Nat := 0
  deriving Inhabited

private def pushOnce {α : Type} [BEq α] (values : Array α) (value : α) : Array α :=
  if values.contains value then values else values.push value

private def Demand.empty (demand : Demand) : Bool :=
  demand.bytes.isEmpty && demand.symbolic.isNone && !demand.extent

private def ReaderReport.observeWriter (report : ReaderReport) (demand : Demand)
    (access : Access) : ReaderReport :=
  {report with
    writerPCs := pushOnce report.writerPCs access.pc
    numericWriterPCs := if ByteSpans.observes demand.bytes access.writes then
      pushOnce report.numericWriterPCs access.pc else report.numericWriterPCs
    symbolicWriterPCs := if demand.symbolic.any
        (·.mayObserve access.writes access.writeBase access.facts) then
      pushOnce report.symbolicWriterPCs access.pc else report.symbolicWriterPCs
    extentWriterPCs := if demand.extent then
      pushOnce report.extentWriterPCs access.pc else report.extentWriterPCs}

/-- This is the production residual-memory liveness solver. Each query keeps
    its consumer identity while traversing the same source edges used by the
    former aggregate solver. A writer is retained exactly when one propagated
    demand may observe it. Exhaustion retains every write, never an unfinished
    optimistic result. Per-reader state also avoids conflating the snapshot
    lifetime of two different reads at the same numeric address. -/
def analyze (accesses : Array Access) (outputs : Array (Option SSA.Ref))
    (parents : Array (List Nat)) (budget : Nat)
    (sourcePCs : Array Nat := #[]) : Result := Id.run do
  let count := parents.size
  let contextual := !sourcePCs.isEmpty
  -- A malformed coordinate map must not lose readers. The checked source
  -- adapter establishes this length; this guard also protects other callers.
  if contextual && sourcePCs.size != count then return {
    analyzed := true,complete := false,contextual,controlNodes := count
    writers := Std.HashSet.ofList ((accesses.toList.filter (!·.writes.isEmpty)).map (·.pc))}
  let physical := fun index => if contextual then sourcePCs[index]?.getD index else index
  let mut instances : Std.HashMap Nat (List Nat) := {}
  if contextual then
    for (pc,index) in sourcePCs.toList.zipIdx do
      instances := instances.insert pc (index :: instances.getD pc [])
  let mut byPC : Array (Option Access) := Array.replicate (max count outputs.size) none
  for access in accesses do byPC := byPC.setIfInBounds access.pc (some access)
  let mut result : Result := {analyzed := true,contextual,controlNodes := count}
  for reader in accesses do
    if reader.valueRead then continue
    let mut report : ReaderReport :=
      {pc := reader.pc,opcode := reader.opcode,reads := reader.reads,readBase := reader.readBase}
    let seed := Demand.ofRead reader.reads reader.readBase (reader.opcode == 0x59)
    let mut needs := Array.replicate count ({} : Demand)
    -- Seed every admitted occurrence at once. Joining their independent
    -- backward paths later is safe; picking one caller would not be.
    let starts := if contextual then instances.getD reader.pc [] else [reader.pc]
    for index in starts do needs := needs.setIfInBounds index seed
    let mut pending := starts
    let mut visited : Std.HashSet Nat := {}
    for _ in [:budget+count+1] do
      let pc :: rest := pending | break
      pending := rest
      if result.processed > budget then
        report := {report with complete := false,budgetExhausted := true}
        pending := pc :: pending
        break
      if visited.contains pc then
        report := {report with reprocessedPCs := pushOnce report.reprocessedPCs (physical pc)}
      visited := visited.insert pc
      for predecessor in parents[pc]?.getD [] do
        result := {result with processed := result.processed+1}
        report := {report with processed := report.processed+1}
        let incoming := needs[pc]?.getD {}
        let fromPC := physical predecessor
        let toPC := physical pc
        let output := outputs[fromPC]?.join
        let outgoing := incoming.cross toPC output
        -- Record the transition used above. This is not a second dataflow
        -- execution and cannot invent a reason for an unvisited dependency.
        if incoming.symbolic.isSome && outgoing.symbolic.isNone then
          let references := (incoming.symbolic.toList.flatMap
            (Reading.Finalize.refs ∘ Symbolic.base)).filter (rebound toPC output)
          report := {report with
            identityLossEdges := pushOnce report.identityLossEdges ⟨fromPC,toPC,references⟩
            identityLossVisits := report.identityLossVisits+1}
        let mut before := outgoing
        if let some access := byPC[fromPC]?.join then
          if outgoing.observes access.writes access.writeBase access.facts then
            result := {result with writers := result.writers.insert access.pc}
            report := report.observeWriter outgoing access
          before := outgoing.before access.opcode access.offset access.writeBase access.facts
          if before != outgoing then
            report := {report with cutPCs := pushOnce report.cutPCs access.pc}
            if before.empty then
              report := {report with fullCutPCs := pushOnce report.fullCutPCs access.pc}
        let old := needs[predecessor]?.getD {}
        let joined := old.join before
        if joined != old then
          needs := needs.setIfInBounds predecessor joined
          pending := predecessor :: pending
    if !pending.isEmpty then
      return {result with
        writers := Std.HashSet.ofList ((accesses.toList.filter (!·.writes.isEmpty)).map (·.pc))
        readers := result.readers.push {report with complete := false,budgetExhausted := true}
        complete := false,budgetFallback := true}
    result := {result with readers := result.readers.push report}
  return result

end Decompiler.MemoryPresentation.ResidualDemand
