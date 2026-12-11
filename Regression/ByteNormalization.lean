import Decompiler.Memory.ByteNormalizeFacts

namespace Regression.ByteNormalization

open Decompiler EvmSemantics MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def bytes (seed size : Nat) : ByteArray :=
  ⟨(List.range size).map (fun i => UInt8.ofNat (seed+19*i)) |>.toArray⟩

private def environment (x y seed : Nat) : MemoryBytes.Environment := {
  words := fun ref => match ref with
    | .word 1 => UInt256.ofNat x
    | .word 2 => UInt256.ofNat y
    | _ => UInt256.ofNat (seed+7)
  saved := fun site => bytes (seed+23*site) 128
  sources := fun _ site => bytes (seed+site) 16
  storage := fun site key => UInt256.ofNat (site+key.toNat+seed) }

/-- Whole images have an enormous extent when they contain a word scatter.
    Compare their finite symbolic functions at boundary probes instead of
    allocating that extent. Bounded consumer queries are checked at every byte.
    The kernel theorem independently quantifies over every address and input. -/
private def compare (label : String) (env : MemoryBytes.Environment) (value : Value) : IO Unit := do
  let normalized := ByteNormalize.normalize value
  match value.eval env, normalized.eval env with
  | none,none => pure ()
  | some old,some next =>
    check (old.size == next.size) (label ++ ": normalization changed length")
    let probes := if old.size ≤ 512 then List.range (old.size+4) else
      List.range 160 ++ (List.range 96).map (fun i => UInt256.size-48+i)
    for i in probes do
      check (old.at i == next.at i) s!"{label}: normalization changed byte {i}"
  | _,_ => throw (IO.userError (label ++ ": normalization changed evaluation failure"))

private def evaluate (env : MemoryBytes.Environment) (value : Value) : IO ByteArray := do
  let some result := value.eval env | throw (IO.userError "expected successful bounded byte expression")
  check (result.size ≤ 512) "normalization test would materialize an unbounded image"
  return result.toBytes

private def saved (site : Nat) (size := 32) : Value := .saved site (numeral size)

private def store (old : Value) (start : Nat) (data : Value) : Value :=
  .imageWrite old (numeral start) false data

private def image3 (base : Nat) : Value :=
  store (store (store .empty base (saved 1)) (base+32) (saved 2)) (base+64) (saved 3)

private def hasQuery : Value → Bool
  | .imageSlice .. => true
  | .concat left right | .select _ left right => hasQuery left || hasQuery right
  | .slice value _ _ => hasQuery value
  | .imageWrite old _ _ data => hasQuery old || hasQuery data
  | _ => false

private def jointCoverage : IO Unit := do
  for base in [0,31,160,997] do
    let value := Value.imageSlice (image3 base) (numeral base) (numeral 96)
    let normalized := ByteNormalize.normalize value
    check (normalized == .concat (.concat (saved 1) (saved 2)) (saved 3))
      "three adjacent writes did not become three captured byte values"
    check (!hasQuery normalized) "jointly covered consumer retained a byte interpreter"
    for seed in [0,7,255] do
      let env := environment 0 0 seed
      compare "three adjacent writes" env value
      let actual ← evaluate env normalized
      let expected := (env.saved 1).extract 0 32 ++ (env.saved 2).extract 0 32 ++
        (env.saved 3).extract 0 32
      check (actual == expected) "joint coverage disagrees with independent concatenation"
    let clipped := Value.imageSlice (image3 base) (numeral (base+8)) (numeral 80)
    check (!hasQuery (ByteNormalize.normalize clipped))
      "an unaligned query across three writes did not resolve"
    compare "unaligned three-write query" (environment 0 0 base) clipped
  for base in [0,33,127] do
    let old := saved 1 64
    let image := store (store .empty base old) (base+16) (saved 2)
    let value := Value.imageSlice image (numeral base) (numeral 64)
    let env := environment 0 0 base
    let normalized := ByteNormalize.normalize value
    check (!hasQuery normalized) "partial overwrite did not retain a value prefix and suffix"
    let actual ← evaluate env normalized
    let expected := (env.saved 1).extract 0 16 ++ (env.saved 2).extract 0 32 ++
      (env.saved 1).extract 48 64
    check (actual == expected) "partial overwrite lost untouched bytes"
    compare "partial overwrite" env value

private def choicesAndSlices : IO Unit := do
  let datum := saved 1
  check (ByteNormalize.normalize (.select (.ref (.word 1)) datum datum) == datum)
    "identical total choices did not merge"
  check (ByteNormalize.normalize (.slice datum (numeral 0) (numeral 32)) == datum)
    "whole captured slice did not reduce to its producer"
  let badScalar := Expr.unary 0xfe (.ref (.word 1))
  let badSource := Value.source .returndata 5 (numeral 8) (numeral 32)
  let lazyChoice := Value.select (numeral 0) badSource datum
  check (ByteNormalize.normalize lazyChoice == datum) "literal choice evaluated an untaken failed source"
  let image := Value.select (.ref (.word 1))
    (store (store .empty 320 (saved 2)) 64 datum)
    (store .empty 64 datum)
  let merged := Value.imageSlice image (numeral 64) (numeral 32)
  check (ByteNormalize.normalize merged == datum)
    "query distribution failed to merge equal branch-local direct hits"
  let cases : List Value := [
    .select badScalar datum datum,
    .select (.ref (.word 1)) badSource datum,
    .select (numeral 0) badSource datum,
    .slice datum (numeral 0) (numeral 32),
    .slice datum (numeral 1) (numeral 32),
    .slice (.slice datum (numeral 0) (numeral 16)) (numeral 8) (numeral 32),
    .slice datum (numeral 0) badScalar,
    .concat .empty datum,.concat datum .empty,merged]
  for value in cases do
    for x in [0,1,UInt256.size-1] do
      compare "choice/slice" (environment x 0 17) value

private def placementAndFailure : IO Unit := do
  let wrapped := Value.imageWrite .empty (numeral (UInt256.size-16)) true (saved 1 64)
  let overwritten := Value.imageWrite wrapped (numeral (UInt256.size-16)) true (saved 2 64)
  check (ByteNormalize.normalize overwritten ==
    .imageWrite .empty (numeral (UInt256.size-16)) true (saved 2 64))
    "identical wrapped placement retained the overwritten producer"
  check ((ByteNormalize.partition wrapped (numeral 0) (numeral 32)).isNone)
    "wrapped word placement was admitted as a linear interval"
  let crossing := store .empty (UInt256.size-16) (saved 1)
  check ((ByteNormalize.partition crossing (numeral (UInt256.size-8)) (numeral 16)).isNone)
    "partition reified an above-modulus suffix as a wrapped word address"
  let unknown := Value.imageWrite (image3 64) (.ref (.word 1)) false (saved 4)
  check ((ByteNormalize.partition unknown (numeral 64) (numeral 96)).isNone)
    "unknown alias was partitioned using an invented concrete position"
  let failing := Value.source .returndata 5 (numeral 8) (numeral 32)
  let oldFailure := store (store .empty 64 failing) 64 (saved 2)
  let emptyFailure := Value.source .returndata 5 (numeral 17) (numeral 0)
  let misaligned := Value.imageWrite .empty (numeral 64) true (saved 1 31)
  let cases : List Value := [
    wrapped,overwritten,
    .imageSlice wrapped (numeral 0) (numeral 48),
    .imageSlice crossing (numeral (UInt256.size-8)) (numeral 16),
    .imageSlice unknown (numeral 64) (numeral 96),
    oldFailure,.imageSlice oldFailure (numeral 64) (numeral 32),
    .imageSlice (store .empty 64 emptyFailure) (numeral 64) (numeral 0),
    .imageWrite misaligned (numeral 64) true (saved 2),
    .imageSlice (.imageWrite .empty (numeral 64) true (saved 1 64)) (numeral 72) (numeral 48),
    store (store .empty 64 (saved 1 64)) 64 (saved 2),
    store (store .empty 64 (saved 1)) 65 (saved 2)]
  for value in cases do
    for x in [0,63,64,80,96,128,160,UInt256.size-16] do
      compare "placement/failure" (environment x 0 29) value
  for value in [oldFailure,
    Value.imageSlice oldFailure (numeral 64) (numeral 32),
    Value.imageWrite misaligned (numeral 64) true (saved 2)] do
    check ((ByteNormalize.normalize value).eval (environment 0 0 29)).isNone
      "normalization erased an overwritten source failure or word-alignment check"

def run : IO Unit := do
  jointCoverage
  choicesAndSlices
  placementAndFailure

end Regression.ByteNormalization
