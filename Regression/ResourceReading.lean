import Decompiler

namespace Regression.ResourceReading

open Decompiler EvmSemantics MemoryBytes

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def guards : Reading.LayoutFacts.Plan → Nat
  | .guarded tests yes no => tests.length + guards yes + guards no
  | .concat left right | .select _ left right => guards left + guards right
  | .slice value _ _ => guards value
  | .value _ | .fallback _ => 0

private def hasFallback : Reading.LayoutFacts.Plan → Bool
  | .fallback _ => true
  | .guarded _ yes no | .concat yes no | .select _ yes no => hasFallback yes || hasFallback no
  | .slice value _ _ => hasFallback value
  | .value _ => false

private def analyze (program : Program) (profile : Reading.Profile) : Reading.Cooperative.Result :=
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  Reading.Cooperative.analyze {
    tree := program.layout
    source := program.source
    lines := program.sourceSSA
    ranges := ranges
    profile := profile}

/-- Resource arithmetic, address alignment, and guard reduction are covered
    by universal theorems. These native checks cover their production adapter:
    the observations must survive real control-flow joins, cross the saved
    load identity, reach the layout query, and stay inside the chosen profile.
    Fixture PCs identify integration checkpoints, never production rules. -/
private def wethContexts : IO Unit := do
  let source := Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let program := decompile fullTrace source
  let bounded := analyze program .evm64
  let unrestricted := analyze program .unrestricted
  check (bounded.report.closure == .closed && unrestricted.report.closure == .closed)
    "resource/profile cooperation did not close"
  for pc in [321,326,874,879] do
    let some plan := bounded.layouts.plans[pc]? |
      throw (IO.userError s!"bounded WETH layout missing at {pc}")
    let some original := unrestricted.layouts.plans[pc]? |
      throw (IO.userError s!"unrestricted WETH layout missing at {pc}")
    check (guards plan == 0 && !hasFallback plan)
      s!"a proved bounded WETH layout retained its fallback at {pc}"
    check (guards original > 0 && hasFallback original)
      s!"bounded reachability facts leaked into unrestricted WETH at {pc}"
    check ((bounded.layouts.cache[pc]?).any (·.request.profile == .evm64) &&
      (unrestricted.layouts.cache[pc]?).any (·.request.profile == .unrestricted))
      s!"layout cache did not receive its actual profile at {pc}"
  -- Each ABI-header store has the same raw SSA operand in all three length
  -- paths, although its expanded address simplifies differently in each one.
  for (query,store) in [(321,217),(326,217),(874,770),(879,770)] do
    check ((bounded.content.availableAccesses.getD query []).any (·.site == store))
      s!"successful ABI-head store {store} was lost before consumer {query}"

/-- These cases exercise the source decoder and transfer boundaries that are
    premises of the resource theorems. In particular a cheap modular address
    is allowed, a bypassed store supplies no witness, and a zero-sized return
    does not invent a completed nonempty memory access. -/
private def refusalBoundaries : IO Unit := do
  let wrapping := decompile fullTrace (Hex.hexToBytes
    "602a606052600960805f35015260605100")
  let wrapped := analyze wrapping .evm64
  let reads := wrapping.sourceSSA.toList.filter (·.instruction.opcode == 0x35)
  for read in reads do
    check (wrapped.ranges[read.pc]? == some MemoryRange.Range.top)
      "a cheap wrapped address constrained the original unbounded calldata word"
  let bypass := decompile fullTrace (Hex.hexToBytes "5f355660075f525b5f5100")
  let bypassed := analyze bypass .evm64
  check ((bypassed.content.availableAccesses.getD 9 []).isEmpty)
    "an unknown jump bypassing MSTORE acquired a successful-access observation"
  let zero := decompile fullTrace (Hex.hexToBytes "5f5f35f3")
  let empty := analyze zero .evm64
  check ((empty.content.availableAccesses.getD 3 []).isEmpty)
    "zero-length RETURN invented a nonempty successful-access observation"
  check ((render zero).contains "return_bytes(empty)")
    "an arbitrary zero-length memory offset prevented an empty return"

def run : IO Unit := do
  wethContexts
  refusalBoundaries

end Regression.ResourceReading
