import Decompiler.BoundedHistory
import Regression.ByteContent

namespace Regression.ByteGuardBudget

open Decompiler EvmSemantics EVM MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private inductive Item where
  | op (code : UInt8)
  | push (value : Nat)
  | site (name : String) (code : UInt8)
  | label (name : String)
  | target (name : String)

private structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

private def pushBytes (n : Nat) : List UInt8 :=
  let width := max 1 (n.log2 / 8 + 1)
  UInt8.ofNat (0x5f+width) ::
    (List.range width).map (fun i => UInt8.ofNat (n / 256^(width-1-i)))

private def assemble (items : List Item) : Fixture := Id.run do
  let mut sites : Std.HashMap String Nat := {}
  let mut pc := 0
  for item in items do
    match item with
    | .label name | .site name _ => sites := sites.insert name pc
    | _ => pure ()
    pc := pc + match item with
      | .push n => (pushBytes n).length
      | .target _ => 3
      | _ => 1
  let bytes := items.flatMap fun item => match item with
    | .push n => pushBytes n
    | .op code | .site _ code => [code]
    | .label _ => [0x5b]
    | .target name =>
        let n := sites.getD name 0
        [0x61,UInt8.ofNat (n/256),UInt8.ofNat n]
  return ⟨⟨bytes.toArray⟩,sites⟩

/-- Forty different source instructions test forty different calldata words.
    No repeated guard can be removed by the history's duplicate check. -/
private def guards (first : Nat) : List Item :=
  (List.range 40).flatMap fun i =>
    [.push (first+32*i),.op 0x35,.op 0x15,.target "reject",.op 0x57]

private def accepted : ByteArray :=
  (List.replicate 40 (IR.be32 1)).foldl (· ++ ·) .empty

/-- These bytes are fully established before any of the forty branches.
    Limiting the number of remembered predicates must not act like a write to
    memory or rebinding of the source-copy checkpoint. -/
private def preserved : Fixture := assemble <|
  [.push 64,.push 0,.push 128,.site "copy" 0x37] ++ guards 64 ++
  [.push 128,.site "load" 0x51,.op 0x50,
   .push 64,.push 128,.site "return" 0xf3,.label "reject",.op 0x00]

/-- The first condition distinguishes two genuinely different byte states.
    It is older than all forty later guards. Once forgotten, the states may
    overlap; neither arm alone becomes an unconditional memory fact. The
    early hash exercises the still-distinguished alternatives, and every
    published later load/return is also checked against both real executions. -/
private def overlapping : Fixture := assemble <|
  [.push 0,.op 0x35,.target "yes",.op 0x57,
   .push 2,.push 128,.op 0x52,.target "join",.op 0x56,
   .label "yes",.push 1,.push 128,.op 0x52,
   .label "join",.push 32,.push 128,.site "early" 0x20,.op 0x50] ++ guards 32 ++
  [.push 128,.site "load" 0x51,.op 0x50,
   .push 32,.push 128,.site "return" 0xf3,.label "reject",.op 0x00]

private def preservesBytes (entry : Invocation) : IO Unit := do
  let f := preserved
  let program := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  for contextual in [false,true] do
    let plan := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
      (useContexts := contextual)
    check (ranges.isSome && plan.complete && plan.closed &&
      plan.loads.contains (f.sites.getD "load" 0) &&
      plan.consumers.contains (f.sites.getD "return" 0))
      "forgetting old path guards discarded an established complete byte window"
    for (first,second) in [(7,9),(0,123)] do
      let expected := IR.be32 first ++ IR.be32 second
      let input := {entry with environment := {entry.environment with
        calldata := expected ++ accepted}}
      check ((← ByteContent.inspect program plan input) == 2)
        "guard-budget recovery escaped the real MLOAD and RETURN checkpoints"
      check ((← Regression.MemorySSA.execute program input).world.hReturn == expected)
        "guard-budget fixture did not return the initialized calldata bytes"

private def mergesOverlappingPaths (entry : Invocation) : IO Unit := do
  let f := overlapping
  let program := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze program.executable
  for contextual in [false,true] do
    let plan := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
      (useContexts := contextual)
    check (ranges.isSome && plan.complete && plan.closed &&
      plan.consumers.contains (f.sites.getD "early" 0))
      "the guard-budget overlap fixture did not recover its initial conditional bytes"
    for (branch,expected) in [(0,2),(1,1)] do
      let input := {entry with environment := {entry.environment with
        calldata := IR.be32 branch ++ accepted}}
      -- The adapter may retain a valid conditional expression or decline
      -- recovery after losing the distinguishing guard. Any claim it does
      -- publish is evaluated at the actual source consumer on BOTH arms.
      let observed ← ByteContent.inspect program plan input
      check (observed == plan.consumers.size + plan.loads.size)
        "an overlapping-path byte claim was not checked on both branch inputs"
      check ((← Regression.MemorySSA.execute program input).world.hReturn == IR.be32 expected)
        "a forgotten branch guard made one arm's bytes unconditional"

/-- List bounds and predicate weakening are universally proved by
    `BoundedHistory`. These native regressions cover the distinct frontend
    boundary: retaining actual memory facts, reconciling newly overlapping
    paths, and checking published values at reference-EVM checkpoints. -/
def run (entry : Invocation) : IO Unit := do
  preservesBytes entry
  mergesOverlappingPaths entry

end Regression.ByteGuardBudget
