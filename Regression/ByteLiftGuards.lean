import Decompiler.Reading.ByteLiftGuards

namespace Regression.ByteLiftGuards

open Decompiler EvmSemantics MemoryBytes Reading.ByteLift

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def header : Expr := .ref (.word 1)
private def length_ : Expr := .binary 4 header (numeral 2)
private def span : Expr := .binary 2 (.binary 4 (.binary 1 length_ (numeral 31)) (numeral 32)) (numeral 32)
private def address (offset : Nat) : Expr := .binary 1 span (numeral offset)
private def payload : Value := .saved 3 span
private def end_ (offset : Nat) (data : Value) : Natural := .add (.word (address offset)) (.length data)

private def environment (raw : Nat) (wrongPointer := false) : MemoryBytes.Environment := Id.run do
  let value := raw%UInt256.size
  let width := ((value/2+31)/32)*32
  return {
    words := fun ref => match ref with
      | .word 1 => UInt256.ofNat value
      | .word 98 => UInt256.ofNat (width+64)
      | .word 99 => UInt256.ofNat (width+128+(if wrongPointer then 1 else 0))
      | _ => 0
    saved := fun _ => ⟨#[1,2,3,4]⟩
    sources := fun _ _ => .empty
    storage := fun _ _ => 0 }

/-- These guards are generated from a dynamic layout with no contract
    identity. Header bounds/adjacency/alignment are all static truths; the
    payload end can wrap and the observed return pointer remains independent. -/
private def layoutGuards : IO Unit := do
  let first := Value.word (numeral 32)
  let second := Value.word length_
  let tests : List Test := [
    .atMost (end_ 128 first) (.literal UInt256.size),
    .atMost (end_ 160 second) (.literal UInt256.size),
    .wordAligned (.length payload),
    .equal (end_ 128 first) (.word (address 160)),
    .equal (end_ 160 second) (.word (address 192)),
    .equal (.word (.ref (.word 99))) (.word (address 128)),
    .atMost (end_ 192 payload) (.literal UInt256.size),
    .equal (.word (.ref (.word 98))) (.sub (end_ 192 payload) (.word (address 128)))]
  let compact := Reading.ByteLiftGuards.simplify tests
  check (compact.length == 3) "dynamic layout retained statically true guards or discarded a necessary one"
  for raw in [0,1,2,61,62,63,64,65,127,255,1025,UInt256.size-129,UInt256.size-1] do
    for wrong in [false,true] do
      let env := environment raw wrong
      check (compact.all (Test.eval env) == tests.all (Test.eval env))
        "simplified dynamic layout changed its truth value"
  check (compact.all (Test.eval (environment 65))) "a valid small dynamic layout was rejected"
  check (!(compact.all (Test.eval (environment 65 true)))) "a mismatched return pointer was silently accepted"
  check (!(compact.all (Test.eval (environment (UInt256.size-1)))))
    "a genuinely wrapping payload lost its non-wrap guard"

private def failuresAndModularWords : IO Unit := do
  let badScalar := Natural.word (.unary 0xfe header)
  let badSource := Natural.length (.source .returndata 7 (numeral 1) (numeral 0))
  let wrapWord := Natural.word (.binary 1 header (numeral 32))
  let naturalSum := Natural.add (.word header) (.literal 32)
  let cases : List (List Test) := [
    [.equal badScalar badScalar],
    [.equal badSource badSource],
    [.wordAligned badSource],
    [.separate badSource (.literal 0) (.literal 0) (.literal 0)],
    [.equal wrapWord naturalSum]]
  for tests in cases do
    let compact := Reading.ByteLiftGuards.simplify tests
    check (!compact.isEmpty) "a failing operand or modular identity was erased as a tautology"
    for raw in [0,3,UInt256.size-1] do
      let env := environment raw
      check (compact.all (Test.eval env) == tests.all (Test.eval env))
        "guard simplification changed a failed or wrapping expression"
  let mask := Expr.binary 0x16 header (numeral 65535)
  let safeWord := Natural.word (.binary 1 mask (numeral 32))
  let safeNatural := Natural.add (.word mask) (.literal 32)
  check ((Reading.ByteLiftGuards.simplify [.equal safeWord safeNatural]).isEmpty)
    "a proved non-wrapping word addition did not normalize to natural arithmetic"
  -- This unknown test must retain the complete source word. Formatting its
  -- normalized subterms could bypass an existing binding and reprint an
  -- inlined source sample after a later SSTORE or CALL.
  let retained := Test.equal (.word (.ref (.word 99))) safeWord
  check (Reading.ByteLiftGuards.simplify [retained] == [retained])
    "a retained layout guard split the boundary of an already computed word"
  let truths : List Test := [
    .equal (.literal 17) (.literal 17),
    .atMost (.literal 0) (.word header),
    .atMost (.word header) (.add (.word header) (.literal 3)),
    .atMost (.sub (.word header) (.literal 99)) (.word header),
    .wordAligned (.add (.literal 32) (.literal 64)),
    .wordAligned (.sub (.literal 32) (.literal 64)),
    .separate (.literal 0) (.literal 32) (.literal 64) (.literal 96)]
  check ((Reading.ByteLiftGuards.simplify truths).isEmpty)
    "basic true guards were not removed"

def run : IO Unit := do
  layoutGuards
  failuresAndModularWords

end Regression.ByteLiftGuards
