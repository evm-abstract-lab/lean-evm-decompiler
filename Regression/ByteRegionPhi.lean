import Decompiler.Memory.ByteLoopRegions

namespace Regression.ByteRegionPhi

open Decompiler EvmSemantics MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def require {α : Type} (value : Option α) (message : String) : IO α :=
  match value with
  | some result => pure result
  | none => throw (IO.userError message)

private def emptyEnv : Environment := {
  words := fun _ => 0
  sources := fun _ _ => .empty
  saved := fun _ => .empty
  storage := fun _ _ => 0 }

private def bytes (env : Environment) (value : Value) : IO ByteArray := do
  let sequence ← require (value.eval env) "region expression did not evaluate"
  check (sequence.size ≤ 128) "region regression unexpectedly materialized an unbounded value"
  return sequence.toBytes

/-- Swapping references distinguishes simultaneous capture from sequential
    assignment. The second RHS must still see the first reference's old value;
    a default region table in the scalar successor must not erase a third slot. -/
private def simultaneous : IO Unit := do
  let first : RegionRef := ⟨700,0,0⟩
  let second : RegionRef := ⟨700,0,1⟩
  let untouched : RegionRef := ⟨900,2,0⟩
  let before : Environment := {emptyEnv with
    regionVersions := fun reference =>
      if reference == first then IR.be32 10 else
      if reference == second then IR.be32 20 else
      if reference == untouched then IR.be32 77 else .empty}
  let a : ByteRegionPhi.Slot := ⟨first,numeral 32,numeral 32⟩
  let b : ByteRegionPhi.Slot := ⟨second,numeral 0,numeral 32⟩
  let incoming : List ByteRegionPhi.Incoming := [
    ⟨a,⟨numeral 32,numeral 32,.region second (numeral 32)⟩⟩,
    ⟨b,⟨numeral 0,numeral 32,.region first (numeral 32)⟩⟩]
  let bound ← require (ByteRegionPhi.transfer before emptyEnv incoming) "simultaneous tuple was rejected"
  check (bound.regionVersions first == IR.be32 20) "first simultaneous RHS was not captured"
  check (bound.regionVersions second == IR.be32 10) "second simultaneous RHS saw a rebound first slot"
  check (bound.regionVersions untouched == IR.be32 77) "unbound region was erased by successor environment"
  let duplicate := [incoming[0]!,incoming[0]!]
  check ((ByteRegionPhi.transfer before before duplicate).isNone) "duplicate region targets were accepted"

/-- Source and target expressions may use different scalar parameters, but
    the adapter must compare their actual address and extent. Zero-width
    regions do not bypass source evaluation or RETURNDATACOPY failure. -/
private def coordinates : IO Unit := do
  let reference : RegionRef := ⟨400,0,0⟩
  let before : Environment := {emptyEnv with words := fun ref =>
    if ref == (.word 17) then 32 else 0}
  let after : Environment := {emptyEnv with words := fun ref =>
    if ref == (.entry 400 1) then 32 else 0}
  let slot : ByteRegionPhi.Slot := ⟨reference,.ref (.entry 400 1),numeral 32⟩
  let input : ByteRegionPhi.Incoming :=
    ⟨slot,⟨.ref (.word 17),numeral 32,.word (numeral 99)⟩⟩
  let bound ← require (ByteRegionPhi.transfer before after [input]) "equal scalar-renamed coordinates rejected"
  check ((← bytes bound (.region reference (numeral 32))) == IR.be32 99) "renamed coordinate bytes changed"
  let wrong : Environment := {after with words := fun _ => 64}
  check ((ByteRegionPhi.transfer before wrong [input]).isNone) "different actual header address was accepted"
  let short := {input with source := {input.source with size := numeral 31}}
  check ((ByteRegionPhi.transfer before after [short]).isNone) "incomplete declared region was accepted"
  let zero : ByteRegionPhi.Slot := ⟨reference,numeral 0,numeral 0⟩
  let invalid : ByteRegionPhi.Incoming :=
    ⟨zero,⟨numeral 0,numeral 0,.source .returndata 88 (numeral 1) (numeral 0)⟩⟩
  check ((ByteRegionPhi.transfer emptyEnv emptyEnv [invalid]).isNone)
    "zero-width binding hid an invalid returndata source"

/-- Candidate discovery must consider every external entry. A full parent
    window is preferred to a newer element, but an alternative with an
    unknown hole cannot supply that parent or a fabricated zero suffix. -/
private def candidateEntries : IO Unit := do
  let frame : ByteFrame.Frame := {sourceSize := 2000,writes := some [
    ⟨MemoryRange.Range.exact 96,MemoryRange.Range.exact 64⟩]}
  let full : Heap := ⟨[
    ⟨numeral 96,numeral 32,.word (numeral 7)⟩,
    ⟨numeral 96,numeral 64,.concat (.word (numeral 7)) (.zero (numeral 32))⟩]⟩
  let incomplete : Heap := ⟨[⟨numeral 96,numeral 32,.word (numeral 7)⟩]⟩
  let candidates := ByteLoopRegions.candidates frame 700 [([],full)]
  check (candidates.head?.any (·.size == numeral 64)) "whole array lost priority to its first element"
  let combined := ByteLoopRegions.candidates frame 700 [([],full),([],incomplete)]
  check (combined.all (·.size != numeral 64)) "candidate ignored an incomplete external entry"
  let fullSlot : ByteRegionPhi.Slot := ⟨⟨700,0,0⟩,numeral 96,numeral 64⟩
  check ((ByteLoopRegions.incoming [fullSlot] [] incomplete).isNone)
    "edge tuple invented a suffix for an incomplete incoming region"

/-- Replay repeated actual machine writes and short/empty call returns. Each
    backedge freezes the whole updated array, then reuses the same static
    region and producer names on the next iteration. Old dynamic values must
    not leak through, and the expression must reset rather than grow with the
    iteration count. Concrete memory is the independent expected value. -/
private def effectfulIterations : IO Unit := do
  let reference : RegionRef := ⟨1200,0,0⟩
  let slot : ByteRegionPhi.Slot := ⟨reference,numeral 96,numeral 64⟩
  let initial : ByteArray := ⟨Array.ofFn fun i : Fin 64 => UInt8.ofNat (i.val+1)⟩
  let input : Environment := {emptyEnv with sources := fun kind site =>
    if kind == .calldata && site == 0 then initial else .empty}
  let start : ByteRegionPhi.Incoming :=
    ⟨slot,⟨slot.start,slot.size,.source .calldata 0 (numeral 0) slot.size⟩⟩
  let mut env ← require (ByteRegionPhi.transfer input input [start]) "initial region binding failed"
  let mut memory := MachineState.writeBytes .empty initial 96
  for iteration in [:6] do
    let index := iteration%2
    let readOffset := 32*((iteration+1)%2)
    let prior ← bytes env (.slice (.region reference slot.size) (numeral readOffset) (numeral 32))
    check (prior == MachineState.readPadded memory (96+readOffset) 32)
      "array element read did not see the previous iteration's full region"
    let word := UInt256.add (MachineState.readWord prior 0) (UInt256.ofNat (100+iteration))
    env := {env with words := fun ref => if ref == (.word 1700) then word else 0}
    let point := 96+32*index
    let updated := ByteLoopRegions.write [] (ByteLoopRegions.parameters [slot])
      (numeral point) (numeral 32) (.word (.ref (.word 1700)))
    check (updated.length == 1) "word write discarded a complete carried region"
    memory := MachineState.writeBytes memory (IR.be32 word) point
    let wordEdge ← require (ByteLoopRegions.incoming [slot] [] (ByteLoopRegions.currentHeap updated))
      "complete indexed word update did not produce an incoming edge"
    check ((← bytes env wordEdge[0]!.source.value) == MachineState.readPadded memory 96 64)
      "bounded indexed edge changed the full array contents"
    let out : ByteArray := if iteration%2 == 0 then ⟨#[0xab,UInt8.ofNat iteration]⟩ else .empty
    env := {env with sources := fun kind site =>
      if kind == .returndata && site == 1800 then out else .empty}
    let returned := ByteLoopRegions.returned updated 1800 (numeral (point+7)) (numeral 16)
    check (returned.length == 1) "short call discarded the complete carried region"
    memory := EVM.State.writeReturn memory out (point+7) 16
    let current := returned[0]!
    let expected := MachineState.readPadded memory 96 64
    check ((← bytes env current.value) == expected) s!"body region differs after iteration {iteration}"
    check (current.value.nodes ≤ 16) "one-iteration region history unexpectedly grew"
    let incoming ← require (ByteLoopRegions.incoming [slot] [] (ByteLoopRegions.currentHeap returned))
      "complete short-call update did not produce an incoming edge"
    env ← require (ByteRegionPhi.transfer env emptyEnv incoming) "updated backedge region failed to bind"
    check ((← bytes env (.region reference slot.size)) == expected)
      s!"backedge rebound stale or padded bytes after iteration {iteration}"

def run : IO Unit := do
  simultaneous
  coordinates
  candidateEntries
  effectfulIterations

end Regression.ByteRegionPhi
