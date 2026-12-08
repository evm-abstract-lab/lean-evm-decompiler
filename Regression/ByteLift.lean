import Decompiler.Reading.ByteLift

namespace Regression.ByteLift

open Decompiler EvmSemantics MemoryBytes Reading.ByteLift

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def data (site count : Nat) : ByteArray :=
  ⟨(List.range count).map (fun i => UInt8.ofNat (17*site+3*i+1)) |>.toArray⟩

private def env (base : Nat) : MemoryBytes.Environment := {
  words := fun _ => UInt256.ofNat base
  sources := fun _ _ => data 8 16
  saved := fun site => data site 256
  storage := fun _ key => UInt256.ofNat (key.toNat+123) }

private def pointer : Expr := .ref (.word 77)
private def at_ (offset : Nat) : Expr := add pointer (numeral offset)
private def saved (site count : Nat) : Value := .saved site (numeral count)

/-- A small independent oracle writes actual bytes at the addresses used by
    successive EVM words. It does not call imageWrite, wordScatterIndex,
    Candidate.check, or the successful concat expression. A sparse newest-
    first list keeps tests near 2^256 finite without a fictitious gas bound. -/
private def oracle (environment : MemoryBytes.Environment) (window : Window) : Option ByteArray := do
  guard (window.background == .empty)
  let start ← window.start.eval environment.words
  let size ← window.size.eval environment.words
  guard (size.toNat ≤ 512)
  let mut memory : List (Nat × UInt8) := []
  for block in window.blocks do
    let position ← block.start.eval environment.words
    let bytes ← block.data.eval environment
    guard (bytes.size ≤ 512 && (!block.words || bytes.size%32 == 0))
    for index in [:bytes.size] do
      let address := if block.words then
          (position.toNat+32*(index/32))%UInt256.size+index%32
        else position.toNat+index
      memory := (address,bytes.at index) :: memory
  return ⟨(List.range size.toNat).map (fun i =>
    (memory.find? (fun entry => entry.1 == start.toNat+i)).map Prod.snd |>.getD 0) |>.toArray⟩

private def compare (label : String) (environment : MemoryBytes.Environment) (window : Window) : IO Unit := do
  check (window.candidates.length ≤ 1) (label ++ ": printed more than one guarded candidate")
  let some exact := oracle environment window | throw (IO.userError (label ++ ": oracle unavailable"))
  let some source := window.source.eval environment | throw (IO.userError (label ++ ": original query failed"))
  let some actual := window.evaluate environment | throw (IO.userError (label ++ ": lifted query failed"))
  check (source.size == exact.size && actual.size == exact.size) (label ++ ": query length changed")
  for i in [:exact.size+2] do
    check (source.at i == exact[i]?.getD 0) s!"{label}: source/oracle disagreement at {i}"
    check (actual.at i == exact[i]?.getD 0) s!"{label}: lifted/oracle disagreement at {i}"

private def layout (count : Nat) (tail : Bool) : Window := Id.run do
  let span := 32*count
  let blocks : List Block := [
    ⟨numeral 7,false,saved 9 16⟩,
    ⟨at_ 0,false,saved 1 32⟩,
    ⟨at_ 32,false,saved 2 32⟩,
    ⟨at_ 64,true,saved 3 span⟩]
  let blocks := if tail && count > 0 then blocks ++ [⟨at_ (64+span-32),false,saved 4 32⟩] else blocks
  return ⟨.empty,blocks,at_ 0,numeral (64+span)⟩

private def noImage : Value → Bool
  | .imageSlice .. | .imageWrite .. => false
  | .concat a b | .select _ a b => noImage a && noImage b
  | .slice a _ _ => noImage a
  | _ => true

private def contiguousAndTail : IO Unit := do
  for count in [0,1,2,3] do
    for tail in [false,true] do
      let window := layout count tail
      let some candidate := window.candidates.head? | throw (IO.userError "contiguous layout has no candidate")
      check (candidate.skip == 1) "candidate retained unrelated earlier writes or lost a header field"
      check (candidate.clipTail == (tail && count > 0)) "tail replacement classification mismatch"
      check (noImage (candidate.fast window)) "fast path merely renamed an image query"
      for base in [0,17,64,129,UInt256.size-160,UInt256.size-128,
        UInt256.size-96,UInt256.size-64,UInt256.size-16,UInt256.size-1] do
        let environment := env base
        compare s!"base={base}, count={count}, tail={tail}" environment window
        let passes := candidate.check window environment
        check (!passes || base+64+32*count ≤ UInt256.size)
          s!"layout guard accepted wrapped addresses at {base}/{count}/{tail}"
        -- A zero-sized final block whose start wraps exactly to zero may
        -- conservatively fall back, even though the preceding headers fit.
        check (UInt256.size ≤ base+64+32*count || passes)
          s!"ordinary contiguous layout was not recognized at {base}/{count}/{tail}"

private def gapAndOverlap : IO Unit := do
  for offset in [16,31,32,33,64] do
    let window : Window := ⟨.empty,[⟨at_ 0,false,saved 1 32⟩,⟨at_ offset,false,saved 2 32⟩],
      at_ 0,numeral 64⟩
    for base in [0,40,UInt256.size-16] do
      compare s!"partial/gap {offset}/{base}" (env base) window
  let replaced : Window := ⟨.empty,[⟨at_ 0,false,saved 1 96⟩,⟨at_ 64,false,saved 2 32⟩],
    at_ 0,numeral 96⟩
  check ((replaced.candidates.head?).any fun candidate => candidate.clipTail && candidate.check replaced (env 65))
    "generic tail overwrite did not become a prefix plus replacement"
  compare "generic tail overwrite" (env 65) replaced

private def failedHistory : IO Unit := do
  let bad : Value := .source .returndata 1 (numeral 17) (numeral 0)
  let window : Window := ⟨.empty,[⟨numeral 0,false,bad⟩,⟨numeral 0,false,saved 1 32⟩],
    numeral 0,numeral 32⟩
  check window.candidates.isEmpty "overwritten failed returndata source was eligible for deletion"
  check ((window.evaluate (env 0)).isNone && (window.source.eval (env 0)).isNone)
    "compact fallback erased an original failure"
  let misaligned : Window := ⟨.empty,[⟨numeral 0,true,saved 1 31⟩],numeral 0,numeral 16⟩
  check (misaligned.candidates.isEmpty && (misaligned.evaluate (env 0)).isNone)
    "misaligned word-run fallback silently truncated a partial word"

private def preservedWindows : IO Unit := do
  let window : Window := ⟨.empty,[⟨numeral 64,false,saved 1 32⟩,
    ⟨at_ 0,true,saved 2 64⟩,⟨at_ 64,false,saved 3 32⟩],numeral 64,numeral 32⟩
  let some candidate := window.candidates.head? | throw (IO.userError "old covering field has no guarded candidate")
  check (candidate.preserve && candidate.skip == 0 && candidate.fast window == saved 1 32)
    "old field did not remain a stable captured value"
  for base in [0,16,32,64,80,96,128,193,UInt256.size-128,UInt256.size-64,UInt256.size-16] do
    compare s!"preserved field/{base}" (env base) window
    if 96 ≤ base && base+96 < UInt256.size then
      check (candidate.check window (env base)) "separate later writes prevented original field reuse"
    if base < 96 then
      check (!candidate.check window (env base)) "overlapping later write incorrectly reused the original field"

private def separateSourceBuffer : IO Unit := do
  for count in [1,2,4] do
    let span := 32*count
    let base := 128+span
    for tail in [false,true] do
      let initial : List Block := [⟨numeral 128,true,saved 9 span⟩,
        ⟨numeral base,false,saved 1 32⟩,⟨numeral (base+32),false,saved 2 32⟩,
        ⟨numeral (base+64),true,saved 3 span⟩]
      let blocks := if tail then initial ++ [⟨numeral (base+64+span-32),false,saved 4 32⟩] else initial
      -- The queried start is an already sampled word. Its producer may be
      -- corrupted by a pathological alias, so selection cannot assume it
      -- equals the first address of either contiguous buffer.
      let window : Window := ⟨.empty,blocks,.ref (.word 200),numeral (64+span)⟩
      let environment := {env 0 with words := fun _ => UInt256.ofNat base}
      let some candidate := window.candidates.head? | throw (IO.userError "two-buffer layout had no candidate")
      check (candidate.skip == 1 && candidate.check window environment)
        "contiguous source buffer was incorrectly included in returned head/length/payload"
      compare "separate source/return buffers" environment window

private def multipleWraps : IO Unit := do
  let count := UInt256.size/32+1
  let source := Value.storageWords 1 (numeral 0) (numeral count)
  let window : Window := ⟨.empty,[⟨numeral 0,true,source⟩],numeral 0,numeral 32⟩
  let environment := env 0
  check (!(window.candidates.any (fun candidate => candidate.check window environment)))
    "a word run spanning multiple complete address periods used a linear fast path"
  let some actual := window.evaluate environment | throw (IO.userError "multiple-wrap fallback failed")
  let expected := IR.be32 (environment.storage 1 (UInt256.ofNat (UInt256.size/32)))
  for i in [:32] do
    check (actual.at i == expected[i]?.getD 0) "multiple-wrap fallback did not select the last emitted word"

private def reconstruction : IO Unit := do
  let window := layout 3 true
  let value := window.source
  let some lowered := lower? value | throw (IO.userError "real query was not lowered")
  check (lowered.source == value) "finite block fallback did not reconstruct the source tree"
  check ((lower? (saved 1 32)).isNone) "plain bytes were mistaken for an address image"
  let lazy : Value := .imageSlice (.select (numeral 0)
    (.imageWrite .empty (numeral 0) false (.source .returndata 1 (numeral 17) (numeral 0)))
    (.imageWrite .empty (numeral 0) false (saved 2 32))) (numeral 0) (numeral 32)
  let some lowered := lower? lazy | throw (IO.userError "choice background was not lowered")
  let some actual := lowered.evaluate (env 0) | throw (IO.userError "fallback evaluated an untaken failing arm")
  check (actual.toBytes == (data 2 256).extract 0 32) "fallback choice bytes changed"

def run : IO Unit := do
  contiguousAndTail
  gapAndOverlap
  preservedWindows
  separateSourceBuffer
  failedHistory
  multipleWraps
  reconstruction

end Regression.ByteLift
