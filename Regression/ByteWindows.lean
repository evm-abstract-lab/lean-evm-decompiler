import Decompiler.Memory.ByteNormalizeFacts

namespace Regression.ByteWindows

open Decompiler EvmSemantics MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def pointer : Expr := .ref (.word 1)
private def words : Expr := .ref (.word 2)
private def span : Expr := .binary 2 words (numeral 32)
private def at_ (offset : Nat) : Expr := if offset == 0 then pointer else .binary 1 pointer (numeral offset)

private def facts : List Fact := [(pointer,⟨0,4096⟩),(words,⟨0,3⟩)]

private def source (site : Nat) : ByteArray :=
  ⟨((List.range 160).map (fun i => UInt8.ofNat (11*site+7*i))).toArray⟩

private def environment (base count : Nat) : MemoryBytes.Environment := {
  words := fun ref => match ref with
    | .word 1 => UInt256.ofNat base
    | .word 2 => UInt256.ofNat count
    | _ => 0
  saved := source
  sources := fun _ _ => .empty
  storage := fun _ _ => 0 }

private def hasQuery : Value → Bool
  | .imageSlice .. => true
  | .concat a b | .select _ a b => hasQuery a || hasQuery b
  | .slice a _ _ => hasQuery a
  | .imageWrite a _ _ b => hasQuery a || hasQuery b
  | _ => false

/-- Compare padded bytes without ever materializing the huge extent of an
    image containing wrapped-word placement. Queries here are all bounded. -/
private def compare (label : String) (env : MemoryBytes.Environment) (known : List Fact)
    (value : Value) : IO Unit := do
  let rewritten := ByteNormalize.normalizeUnder known value
  match value.eval env,rewritten.eval env with
  | none,none => pure ()
  | some old,some next =>
    check (old.size == next.size) (label ++ ": length changed")
    check (old.size ≤ 512) (label ++ ": fixture unexpectedly requested a huge materialization")
    for i in [:old.size+4] do
      check (old.at i == next.at i) s!"{label}: byte {i} changed"
  | _,_ => throw (IO.userError (label ++ ": evaluation failure changed"))

private def adjacentDynamicFields : IO Unit := do
  let first := Value.word (numeral 32)
  let second := Value.word span
  let payload := Value.saved 3 span
  let image := Value.imageWrite
    (.imageWrite (.imageWrite .empty pointer false first) (at_ 32) false second)
    (at_ 64) true payload
  let query := Value.imageSlice image pointer (.binary 1 span (numeral 64))
  let result := ByteNormalize.normalizeUnder facts query
  check (result == .concat (.concat first second) payload)
    "symbolic ABI-like offset/length/payload fields did not become a concatenation"
  check (!hasQuery result) "a fully covered symbolic window retained a byte-image query"
  -- Without the path's pointer bound, the store may wrap and this shape must
  -- retain its general semantics. The useful optimization is conditional.
  check (hasQuery (ByteNormalize.normalizeUnder [] query))
    "an unbounded symbolic pointer was assumed non-wrapping"
  for base in [0,1,31,127,1024,4096] do
    for count in [0,1,2,3] do
      compare "symbolic adjacent fields" (environment base count) facts query

private def prefixAndDisjoint : IO Unit := do
  let data := Value.saved 4 (numeral 64)
  let field := Value.word (numeral 0x42)
  -- The newest write is the first field, so a suffix-only reducer cannot
  -- solve this fixture. Its tail comes from an older snapshot.
  let image := Value.imageWrite (.imageWrite .empty (at_ 32) false data) pointer false field
  let query := Value.imageSlice image pointer (numeral 96)
  let result := ByteNormalize.normalizeUnder facts query
  check (result == .concat field data) "a newer prefix did not combine with an older suffix"
  let separate := Value.imageSlice (.imageWrite image (at_ 128) true (.saved 9 (numeral 32)))
    pointer (numeral 96)
  check (!hasQuery (ByteNormalize.normalizeUnder facts separate))
    "a path-proven disjoint word run obstructed joint field coverage"
  for base in [0,7,255,4096] do
    compare "new prefix" (environment base 0) facts query
    compare "disjoint word run" (environment base 0) facts separate

private def partialAndFailure : IO Unit := do
  let data := Value.saved 5 (numeral 64)
  let image := Value.imageWrite .empty pointer true data
  let query := Value.imageSlice image (at_ 13) (numeral 19)
  let result := ByteNormalize.normalizeUnder facts query
  check (result == .slice data (numeral 13) (numeral 19))
    "an unaligned query inside a path-proven linear word run was not sliced"
  let failed := Value.source .returndata 7 (numeral 1) (numeral 0)
  let hiddenFailure := Value.imageSlice (.imageWrite failed pointer false (.word (numeral 9)))
    pointer (numeral 32)
  let emptyFailure := Value.imageSlice failed pointer (numeral 0)
  let misaligned := Value.imageSlice (.imageWrite .empty pointer true (.saved 5 (numeral 31)))
    pointer (numeral 16)
  let zero := Value.imageSlice image pointer (numeral 0)
  check (ByteNormalize.normalizeUnder facts zero == .empty)
    "a total empty query was not normalized"
  for base in [0,17,99,4096] do
    compare "unaligned linear words" (environment base 0) facts query
    compare "empty query" (environment base 0) facts zero
    for value in [hiddenFailure,emptyFailure,misaligned] do
      compare "strict producer failure" (environment base 0) facts value
      check ((ByteNormalize.normalizeUnder facts value).eval (environment base 0)).isNone
        "normalization erased a failed source or word-alignment check"
  -- A real boundary counterexample: starts wrap, individual word bytes do
  -- not. No pointer-bound fact is supplied for these executions.
  let wrapped := Value.imageSlice (.imageWrite .empty pointer true data) (numeral 0) (numeral 64)
  for base in [UInt256.size-64,UInt256.size-32,UInt256.size-16,UInt256.size-1] do
    compare "wrapped word starts" (environment base 0) [] wrapped
  check (hasQuery (ByteNormalize.normalizeUnder [] wrapped))
    "wrapped placement was unconditionally turned into a linear slice"

def run : IO Unit := do
  adjacentDynamicFields
  prefixAndDisjoint
  partialAndFailure

end Regression.ByteWindows
