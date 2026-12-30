import Decompiler.Memory.ValueSpan

namespace Decompiler.MemoryValue
open EvmSemantics IR Flow

/-- An untouched caller suffix can be shared only if the operator, including
    its parallel edge wiring, uses arguments above it. -/
def readDepth (i : Instruction) : Nat :=
  max i.required <| match i.action with
    | .checkpoint (.alias k) => k+1
    | .checkpoint (.exchange a b) => max a b + 1
    | .branch _ => 2
    | _ => 0

def attach (q : Point) (tail : List Atom) : Point :=
  (q.1,{q.2 with stack := q.2.stack ++ tail})

def edgeTail (b : Body) (src dst : Nat) (tail : List Atom) :=
  if src < dst then tail else tail.map (Word.widen b.image.targets (fun _ => ()))

def Span.independent (span : Span) (b : Body) :=
  span.points.all fun q => readDepth (b.atPC (UInt256.ofNat q.1)) ≤ q.2.stack.length

/-- Estimate demand from the statically straight instructions. This only
    chooses a cache key: every use is independently checked against readDepth. -/
private def demand (b : Body) (pc : Nat) (fuel : Nat) : Nat :=
  let i := b.atPC (UInt256.ofNat pc)
  let own := readDepth i
  match fuel with
  | 0 => own
  | n+1 => Id.run do
    let dst := pc+i.span
    if dst ≤ pc || dst ≥ b.statements.size || b.image.targets.accepts dst then return own
    if i.action matches .branch _ | .stop | .invalid | .unavailable | .system .RETURN | .system .REVERT |
        .system .INVALID | .system .SELFDESTRUCT then return own
    return max own (i.required + (demand b dst n - i.produced))

/-- The shared depth estimate chooses a cut only. Both the collector and
    the validator independently check the actual span before using it. -/
def spanDemand (b : Body) (pc : Nat) := demand b pc spanFuel

structure Expansion where
  /-- A hit reuses all point-local rules and interior edges already visited. -/
  fresh : List Point
  extra : Nat
  /-- All original caller words are present before the ordinary terminal transfer. -/
  terminal : Point

structure SummaryCache where
  depths : Std.HashMap Nat Nat := {}
  terminals : Std.HashMap (Nat × Nat × Shape) Point := {}

/-- Keep caller words verbatim. The reusable computation sees the demanded
    prefix, the complete memory and the exact suffix height. Each exit receives
    this caller's suffix with the ordinary edge transfer. -/
def SummaryCache.expand (c : SummaryCache) (b : Body) (entry : Point) : Expansion × SummaryCache := Id.run do
  let (depth,c) := match c.depths[entry.1]? with
    | some d => (d,c)
    | none => let d := spanDemand b entry.1; (d,{c with depths := c.depths.insert entry.1 d})
  let tail := entry.2.stack.drop depth
  if !tail.isEmpty then
    let prefix_ := {entry.2 with stack := entry.2.stack.take depth}
    let n := tail.length
    let key := (entry.1,n,prefix_)
    if let some terminal := c.terminals[key]? then
      return (⟨[],n,attach terminal tail⟩,c)
    let span := walk b (entry.1,prefix_) spanFuel n
    if span.independent b then
      -- Eviction only causes recomputation for a later caller.
      let terminals := if c.terminals.size ≥ 16384 then {} else c.terminals
      return (⟨span.points,n,attach span.last tail⟩,{c with terminals := terminals.insert key span.last})
  let span := walk b entry spanFuel
  return (⟨span.points,0,span.last⟩,c)

end Decompiler.MemoryValue
