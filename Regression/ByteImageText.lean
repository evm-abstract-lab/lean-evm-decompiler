import Decompiler.Reading.ByteText
import Decompiler.Reading.ByteImageView

namespace Regression.ByteImageText

open Decompiler MemoryBytes Reading EvmSemantics

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private partial def scalarText : Expr → String
  | .ref (.word pc) => s!"v{pc}"
  | .ref (.entry pc depth) => s!"entry{pc}_{depth}"
  | .lit word => toString word.toNat
  | .unary op argument => s!"op{op.toNat}(" ++ scalarText argument ++ ")"
  | .binary op left right => s!"op{op.toNat}(" ++ scalarText left ++ ", " ++ scalarText right ++ ")"
  | .ternary op a b c => s!"op{op.toNat}(" ++ String.intercalate ", " [scalarText a,scalarText b,scalarText c] ++ ")"
  | .sampledHash pc => s!"hash_sample{pc}()"
  | .sampledUnary pc _ _ => s!"sample{pc}()"

private def context : ByteText.Context := {
  prepare := id
  scalarText
  sampledRef := fun _ => false
  sourceText := fun _ site offset size => s!"source{site}({offset}, {size})"
  legacyText := Value.text scalarText }

private def reference : RegionRef := ⟨50,2,0⟩

/-- The same shape occurs when an uncertain parent-region write is followed
    by an exact indexed update. Expression size grows linearly; its text must
    not duplicate every old image in length and per-byte selection formulas. -/
private def nested : Nat → Value
  | 0 => .region reference (numeral 64)
  | n+1 => .imageWrite
      (ByteRegionPatch.value (nested n) (numeral 64) (numeral 64)
        (.ref (.word (n+1))) (.saved (n+100) (numeral 32)))
      (numeral 0) false (.saved (n+200) (numeral 32))

private def compactGrowth : IO Unit := do
  let text := fun n => ByteText.renderAssignment context 800 (nested n) "result"
  let short := text 3
  let long := text 7
  check (!long.contains "bytes_generate(" && long.contains "patch_window(" &&
    long.contains "overlay_image(" && long.length < 3*short.length)
    "nested finite region updates expanded their byte generators superlinearly"
  check ((long.splitOn "patch_window(").length == 8 &&
    (long.splitOn "overlay_image(").length == 8 && long.length < 5000)
    "a region update was omitted or its full old image was rendered repeatedly"
  let common := nested 2
  let reused := Value.imageWrite common (numeral 8) false (.slice common (numeral 0) (numeral 16))
  let sharing := ByteText.renderAssignment context 801 reused "result"
  check ((sharing.splitOn "patch_window(").length == 3)
    "the same immutable old image was expanded again when used as new data"

private def decision : Value :=
  .select (.ref (.word 7))
    (.concat (.word (.ref (.word 8))) (.concat (.word (.ref (.word 9))) (.word (.ref (.word 10)))))
    (.concat (.word (.ref (.word 11))) (.concat (.word (.ref (.word 12))) (.word (.ref (.word 13)))))

private def before (text first later : String) : Bool :=
  let lines := text.splitOn "\n" |>.toArray
  let firstAt := lines.findIdx (·.contains first)
  let laterAt := lines.findIdx (·.contains later)
  firstAt < laterAt && laterAt < lines.size

private def strictScopes : IO Unit := do
  let failed := Value.source .returndata 77 (numeral 17) (numeral 0)
  let whole := Value.imageWrite failed (numeral 0) false decision
  let output := ByteText.renderAssignment context 802 whole "result"
  check (before output "source77(17, 0)" "if v7 != 0 {")
    "whole-image formatting delayed an earlier failed source until after a later choice"
  let external := Value.imageWrite (.source .externalCode 78 (numeral 0) (numeral 32))
    (numeral 0) false decision
  let externalText := ByteText.renderAssignment context 807 external "result"
  check (before externalText "source78(0, 32)" "if v7 != 0 {")
    "a source-backed earlier operand was deferred into the final compact expression"
  let badWords := Value.imageWrite .empty (numeral 0) true (.byte (numeral 1))
  let invalid := ByteText.renderAssignment context 803 (.concat badWords decision) "result"
  check (before invalid "word_starts_wrap(" "if v7 != 0 {")
    "a word-image width check moved past a later producer"
  let patch := ByteRegionPatch.value failed (numeral 64) (numeral 0) (numeral 72) decision
  let patched := ByteText.renderAssignment {context with layout := fun _ => some (.value patch)} 804 patch "result"
  check (before patched "source77(17, 0)" "if v7 != 0 {" && patched.contains "patch_window(")
    "a zero-width patch erased or delayed its partial old producer"
  let selected := Value.select (.ref (.word 6)) whole (nested 2)
  let lazyText := ByteText.renderAssignment context 805 selected "result"
  let prologue := (lazyText.splitOn "if v6 != 0 {").head?.getD ""
  check (lazyText.contains "if v6 != 0 {" && !prologue.contains "source77(" &&
    !prologue.contains "patch_window(" && !prologue.contains "overlay_image(")
    "compact image prerequisites escaped their selected outer branch"
  let sampled := Value.imageWrite (.word (.sampledHash 90)) (numeral 0) false decision
  let sampleText := ByteText.renderAssignment context 806 sampled "result"
  check (before sampleText "hash_sample90()" "if v7 != 0 {" &&
    (sampleText.splitOn "hash_sample90()").length == 2)
    "a visibly sampled earlier image operand was moved or sampled twice"

/-- Check arbitrary partial overlap and short-call prefixes without using
    Sequence.imageWrite to compute the expected bytes. The formal view law
    additionally covers failed evaluations and every natural address. -/
private def exactValues : IO Unit := do
  let old : ByteArray := ⟨(List.range 64 |>.map (fun i => UInt8.ofNat (i+1))).toArray⟩
  for point in [0,48,64,65,96,127,128,UInt256.size-1] do
    for count in [0,1,17,32,48] do
      let returned : ByteArray := ⟨(List.range count |>.map (fun i => UInt8.ofNat (200+i))).toArray⟩
      let env : Environment := {
        words := fun _ => 0
        sources := fun _ _ => returned
        saved := fun _ => .empty
        storage := fun _ _ => 0
        regionVersions := fun _ => old }
      let input := ByteRegionPatch.value (.region reference (numeral 64)) (numeral 64) (numeral 64)
        (numeral point) (.returnedPrefix 7 (numeral 32))
      let some view := ByteImageView.patch? input | throw (IO.userError "exact region patch was not recognized")
      let some sequence := view.patch.eval env | throw (IO.userError "valid compact patch failed")
      let expected : ByteArray := ⟨(List.range 64 |>.map fun i =>
        if point ≤ 64+i && 64+i-point < min count 32 then returned[64+i-point]!
        else old[i]!).toArray⟩
      check (sequence.size == 64 && sequence.toBytes == expected)
        "compact patch changed overlap, short-return tail, or natural-address behavior"
  let env : Environment := {
    words := fun _ => 0,sources := fun _ _ => .empty,saved := fun _ => .empty,storage := fun _ _ => 0}
  let invalid : ByteImageView.Write := ⟨.empty,numeral 0,true,.byte (numeral 1)⟩
  check ((invalid.eval env).isNone) "compact word image discarded its data-width failure"
  let emptyWrite : ByteImageView.Write := ⟨.word (numeral 1),numeral 512,false,.empty⟩
  check (((emptyWrite.eval env).map (·.size)) == some 512)
    "compact whole-image formatting silently changed an empty write's extent"
  let failed := ByteRegionPatch.value (.source .returndata 77 (numeral 1) (numeral 0))
    (numeral 64) (numeral 0) (numeral 72) .empty
  let some view := ByteImageView.patch? failed | throw (IO.userError "partial patch shape was lost")
  check ((view.patch.eval env).isNone) "zero-size patch converted an invalid returndata source to empty bytes"
  let mismatch := Value.imageSlice
    (.imageWrite (.imageWrite .empty (numeral 64) false .empty) (numeral 72) false .empty)
    (numeral 65) (numeral 32)
  check ((ByteImageView.patch? mismatch).isNone) "different query and placement bases were guessed to alias"

def run : IO Unit := do
  compactGrowth
  strictScopes
  exactValues

end Regression.ByteImageText
