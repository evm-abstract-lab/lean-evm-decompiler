import Regression.ByteContent
import Decompiler.Memory.BytePathFactsSound

namespace Regression.BytePredicates

open Decompiler EvmSemantics EVM MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- These checks exercise the actual indexed path domain, including nested
    ISZERO, both unsigned comparison directions and disequality. The proof
    in BytePathFactsSound covers all words; this also guards the executable
    adapter and verifies that the original complete predicate is retained. -/
private def domain : IO Unit := do
  let x : Expr := .ref (.word 1)
  let y : Expr := .ref (.word 2)
  let z : Expr := .ref (.word 3)
  let first := Expr.unary 0x15 (.binary 0x10 x (numeral 5))
  let second := Expr.binary 0x11 y (numeral 7)
  let third := Expr.binary 0x14 z (numeral 0)
  let bad := Expr.binary 0x17 first (.binary 0x17 second third)
  let condition := Expr.unary 0x15 bad
  let context := (FactIndex.Context.ofFacts []).assume condition true
  check (context.index.bounds x == ⟨0,4⟩ &&
    context.index.bounds y == ⟨0,7⟩ &&
    context.index.bounds z == ⟨1,UInt256.size-1⟩ &&
    context.facts.contains (bad,MemoryRange.Range.exact 0) &&
    context.facts == FactIndex.assumeReference [] condition true)
    "false OR did not feed the actual indexed comparison bounds or retain its full predicate"
  for a in [0,1,4,5,UInt256.size-1] do
    for b in [0,7,8,UInt256.size-1] do
      for c in [0,1,UInt256.size-1] do
        let env : SSA.Ref → UInt256 := fun ref =>
          if ref == .word 1 then UInt256.ofNat a
          else if ref == .word 2 then UInt256.ofNat b else UInt256.ofNat c
        if condition.eval env == some 1 then
          check (context.facts.all fun (expression,bounds) =>
            (expression.eval env).all fun value => bounds.accepts value.toNat)
            "a derived predicate fact excludes an accepted concrete word environment"
  let arbitrary := Expr.binary 0x17 x y
  let zero := (FactIndex.Context.ofFacts []).assume arbitrary false
  check (zero.index.bounds x == .exact 0 && zero.index.bounds y == .exact 0)
    "false OR incorrectly required its operands to be Boolean expressions"
  for (predicate,taken) in [(arbitrary,true),(Expr.binary 0x16 x y,false)] do
    let other := (FactIndex.Context.ofFacts []).assume predicate taken
    check (other.index.bounds x == .top && other.index.bounds y == .top)
      "a true OR or false AND selected an individual operand's truth value"
  let unsupported := Expr.binary 0xff x y
  let failed := Expr.binary 0x17 unsupported (numeral 0)
  check (failed.eval (fun _ => 0) == none &&
    (BytePredicate.decompose failed false).contains (failed,false))
    "predicate decomposition replaced a strict failed expression by a successful child"

private inductive Item where
  | op (code : UInt8)
  | push (value : Nat)
  | site (name : String) (code : UInt8)
  | label (name : String)
  | target (name : String)

private structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

private def push (n : Nat) : List UInt8 :=
  let width := max 1 (n.log2 / 8 + 1)
  UInt8.ofNat (0x5f+width) ::
    (List.range width).map (fun i => UInt8.ofNat (n / 256^(width-1-i)))

private def assemble (items : List Item) : Fixture := Id.run do
  let mut sites : Std.HashMap String Nat := {}
  let mut pc := 0
  for item in items do
    match item with
    | .site name _ | .label name => sites := sites.insert name pc
    | _ => pure ()
    pc := pc + match item with | .push n => (push n).length | .target _ => 3 | _ => 1
  let bytes := items.flatMap fun item => match item with
    | .op code | .site _ code => [code]
    | .push n => push n
    | .label _ => [0x5b]
    | .target name => let n := sites.getD name 0; [0x61,UInt8.ofNat (n/256),UInt8.ofNat n]
  return ⟨⟨bytes.toArray⟩,sites⟩

/-- This is an ordinary ABI-style compound rejection check, followed by
    array metadata, an allocator word and a zero tail word. Only the false
    OR bounds N, proving that (160 + N*32) does not wrap onto the metadata.
    No profile limit or fixture-specific production rule supplies the bound.

    Changing OR to AND, or taking the true OR edge, permits a cheap wrapped
    address that really overwrites the metadata. Those variants are actual
    counterexamples to decomposing the wrong connective or branch polarity. -/
private def fixture (opcode : UInt8) (zero : Bool) : Fixture := assemble <| [
  .push 0,.site "length" 0x35,
  .op 0x80,.push 4,.op 0x90,.op 0x11,
  .push 32,.site "other" 0x35,.push 4,.op 0x90,.op 0x11,
  .site "combined" opcode] ++ (if zero then [.op 0x15] else []) ++ [
  .target "accepted",.op 0x57,.push 0,.push 0,.op 0xfd,
  .label "accepted",
  .op 0x80,.push 128,.site "initialize" 0x52,
  .op 0x80,.push 32,.op 0x02,.push 160,.op 0x01,
  .op 0x80,.push 64,.op 0x52,
  .push 0,.op 0x90,.op 0x52,
  .push 128,.site "metadata" 0x51,.push 512,.site "decoded" 0x52,
  .push 64,.site "allocator" 0x51,.op 0x50,
  .push 32,.push 128,.site "result" 0xf3]

private def executable (entry : Invocation) : IO Unit := do
  for (opcode,zero) in [(0x17,true),(0x16,true),(0x17,false)] do
    let f := fixture opcode zero
    let program := decompile fullTrace f.code
    let (ranges,_) := MemoryRangeFlow.analyze program.executable
    for contextual in [false,true] do
      let plan := MemoryBytes.analyze program.layout program.source program.sourceSSA ranges
        (useContexts := contextual)
      let length : Expr := .ref (.word (f.sites.getD "length" 0))
      let metadata := f.sites.getD "metadata" 0
      let decoded := (plan.accessArgs.getD (f.sites.getD "decoded" 0) [])[1]?
      let original := Value.saved (f.sites.getD "initialize" 0) (numeral 32)
      let allocator := f.sites.getD "allocator" 0
      let result := f.sites.getD "result" 0
      let guarded := opcode == 0x17 && zero
      check (plan.complete && plan.closed)
        "compound-predicate byte analysis did not close"
      if guarded then
        check (plan.loads[metadata]? == some original && decoded == some (some length) &&
          (boundsWith (plan.commonFacts.getD metadata []) length).hi == 4 &&
          plan.loads.contains allocator && plan.consumers.contains result)
          s!"false OR failed to preserve the metadata scalar through a bounded tail store: bytes={repr plan.loads[metadata]?}, decoded={repr decoded}"
      else
        check ((boundsWith (plan.commonFacts.getD metadata []) length).hi == UInt256.size-1 &&
          decoded != some (some length))
          "an unproved compound bound hid a real wrapped metadata alias"
      -- The last value wraps the tail address to 128. It is rejected by the
      -- false OR, but admitted by false AND with the other predicate false,
      -- and by a true OR. Its real metadata value after the tail store is 0.
      for n in [0,1,4,5,(UInt256.size-32)/32] do
        for other in [0,5] do
          let a := decide (4 < n)
          let b := decide (4 < other)
          let bad := if opcode == 0x17 then a || b else a && b
          let accepted := if zero then !bad else bad
          let expected := if n == (UInt256.size-32)/32 then 0 else n
          let input := {entry with gas := 1000000,environment := {entry.environment with
            calldata := IR.be32 (UInt256.ofNat n) ++ IR.be32 (UInt256.ofNat other)}}
          let visited ← IO.mkRef ([] : List Nat)
          let _ ← ByteContent.inspect program plan input fun pc _ _ bytes => do
            if pc == metadata || pc == result then
              check (bytes == IR.be32 (UInt256.ofNat expected))
                "compound-predicate metadata disagreed with the actual wrapped write"
            visited.modify (pc :: ·)
          if accepted && guarded then
            check ((← visited.get).contains metadata && (← visited.get).contains allocator &&
              (← visited.get).contains result)
              "the recovered compound-predicate bytes were not checked at their actual uses"
          let final ← Regression.MemorySSA.execute program input
          check (if accepted then final.halt == .Returned &&
              final.world.hReturn == IR.be32 (UInt256.ofNat expected)
            else final.halt == .Reverted)
            "compound-predicate fixture selected the wrong path or returned the wrong memory"

def run (entry : Invocation) : IO Unit := do
  domain
  executable entry

end Regression.BytePredicates
