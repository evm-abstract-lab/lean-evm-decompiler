import Decompiler.Memory.DemandSpan
import Decompiler.Memory.ByteFacts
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
def relativeCut (base write : Expr) (width : Nat) : Option ByteSpan :=
  match MemoryBytes.distance base write with
  | some offset => some ⟨offset,offset+width⟩
  | none => match MemoryBytes.distance write base with
    | some offset => some ⟨0,width-offset⟩
    | none => none

def Symbolic.subtract (query : Symbolic) (write : Expr) (width : Nat) : Symbolic :=
  match relativeCut query.base write width with
  | some cut => {query with relative := ByteSpans.subtract query.relative cut}
  | none => query

def Symbolic.subtractAbsolute (query : Symbolic) (cut : ByteSpan) : Symbolic :=
  {query with envelope := ByteSpans.subtract query.envelope cut}

def Symbolic.nonempty (query : Symbolic) : Bool :=
  !query.relative.isEmpty && !query.envelope.isEmpty

def Symbolic.mayObserve (query : Symbolic) (writes : List Window)
    (write : Option Expr) : Bool :=
  writes.any fun window =>
    ByteSpans.observes query.envelope [window] &&
      match write.bind (relativeCut query.base · window.size.hi) with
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

def Demand.subtractSymbolic (demand : Demand) (write : Expr) (width : Nat) : Demand :=
  {demand with symbolic := demand.symbolic.map (·.subtract write width)}

def Demand.pruneEmpty (demand : Demand) : Demand :=
  {demand with symbolic := demand.symbolic.filter Symbolic.nonempty}

/-- Only definite MSTORE/MSTORE8 writes kill predecessor byte demand. In
    particular, a CALL output capacity is not a guaranteed overwrite; COPY
    operations also retain predecessor demand until a separate source-window
    transposition has been justified. Memory extent is never killed here. -/
def Demand.before (demand : Demand) (opcode : UInt8) (offset : Option Nat)
    (write : Option Expr) : Demand :=
  if opcode != 0x52 && opcode != 0x53 then demand else
  let width := if opcode == 0x52 then 32 else 1
  let absolute := offset.map fun start => (⟨start,start+width⟩ : ByteSpan)
  let demand := (absolute.map demand.subtractAbsolute).getD demand
  let demand := (write.map (demand.subtractSymbolic · width)).getD demand
  demand.pruneEmpty

def Demand.observes (demand : Demand) (writes : List Window) (write : Option Expr) : Bool :=
  !writes.isEmpty && (demand.extent || ByteSpans.observes demand.bytes writes ||
    demand.symbolic.any (·.mayObserve writes write))

structure Access where
  pc : Nat
  opcode : UInt8
  reads : List Window
  writes : List Window
  offset : Option Nat
  valueRead : Bool
  readBase : Option Expr := none
  writeBase : Option Expr := none
  deriving Inhabited

structure Result where
  writers : Std.HashSet Nat := {}
  complete : Bool := true
  processed : Nat := 0
  deriving Inhabited

/-- This is the production residual-memory liveness solver. Each query keeps
    its consumer identity while traversing the same source edges used by the
    former aggregate solver. A writer is retained exactly when one propagated
    demand may observe it. Exhaustion retains every write, never an unfinished
    optimistic result. Per-reader state also avoids conflating the snapshot
    lifetime of two different reads at the same numeric address. -/
def analyze (accesses : Array Access) (outputs : Array (Option SSA.Ref))
    (parents : Array (List Nat)) (budget : Nat) : Result := Id.run do
  let count := parents.size
  let mut byPC : Array (Option Access) := Array.replicate count none
  for access in accesses do byPC := byPC.setIfInBounds access.pc (some access)
  let mut result : Result := {}
  for reader in accesses do
    if reader.valueRead then continue
    let seed := Demand.ofRead reader.reads reader.readBase (reader.opcode == 0x59)
    let mut needs := Array.replicate count ({} : Demand)
    needs := needs.setIfInBounds reader.pc seed
    let mut pending := [reader.pc]
    for _ in [:budget+count+1] do
      let pc :: rest := pending | break
      pending := rest
      if result.processed > budget then
        pending := pc :: pending
        break
      for predecessor in parents[pc]?.getD [] do
        result := {result with processed := result.processed+1}
        let outgoing := (needs[pc]?.getD {}).cross pc (outputs[predecessor]?.join)
        let mut before := outgoing
        if let some access := byPC[predecessor]?.join then
          if outgoing.observes access.writes access.writeBase then
            result := {result with writers := result.writers.insert access.pc}
          before := outgoing.before access.opcode access.offset access.writeBase
        let old := needs[predecessor]?.getD {}
        let joined := old.join before
        if joined != old then
          needs := needs.setIfInBounds predecessor joined
          pending := predecessor :: pending
    if !pending.isEmpty then
      return {result with
        writers := Std.HashSet.ofList ((accesses.toList.filter (!·.writes.isEmpty)).map (·.pc))
        complete := false}
  return result

end Decompiler.MemoryPresentation.ResidualDemand
