import Decompiler.Memory.ByteContext
import Decompiler.Memory.ByteTransfer

namespace Regression.ByteRegions

open Decompiler EvmSemantics MemoryBytes

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def parameter : Expr := .ref (.word 11)
private def position : Expr := .binary 0x16 parameter (numeral 255)
private def length : Expr := .binary 0x16 (.ref (.word 13)) (numeral 31)
private def plus (a : Expr) (n : Nat) : Expr := .binary 1 a (numeral n)
private def leftWord : UInt256 := UInt256.ofNat 0x123456789abcdef
private def rightWord : UInt256 := UInt256.ofNat 0xfedcba987654321

private def environment (x n : Nat) : MemoryBytes.Environment := {
  words := fun ref => if ref == .word 11 then UInt256.ofNat x
    else if ref == .word 13 then UInt256.ofNat n else 0
  sources := fun _ _ => .empty
  saved := fun _ => .empty
  storage := fun _ _ => 0 }

private def compare (heap : Heap) (start size : Expr) (env : MemoryBytes.Environment)
    (memory : ByteArray) : IO Unit := do
  let some value := heap.resolve start size | throw (IO.userError "symbolic byte region did not resolve")
  let some result := value.eval env | throw (IO.userError "resolved byte expression did not evaluate")
  let some p := start.eval env.words | throw (IO.userError "query start did not evaluate")
  let some n := size.eval env.words | throw (IO.userError "query length did not evaluate")
  check (result.toBytes == MachineState.readPadded memory p.toNat n.toNat)
    "symbolic byte region differs from concrete reference memory"

/-- These cases exercise correlated addresses, not just independent numeric
    intervals. The 256 concrete choices cover the complete masked base range. -/
def run : IO Unit := do
  let base := ({} : Heap).write position (numeral 32) (.word (.lit leftWord))
  let adjacent := base.write (plus position 32) (numeral 32) (.word (.lit rightWord))
  check (adjacent.resolve position (numeral 64)).isSome
    "adjacent p and p+32 regions failed at a bounded symbolic base"
  check (!(adjacent.resolve position (numeral 65)).isSome)
    "query invented an uncovered byte after two adjacent words"
  for x in List.range 256 do
    let memory := MachineState.writeBytes .empty (IR.be32 leftWord) x
    let both := MachineState.writeBytes memory (IR.be32 rightWord) (x+32)
    compare adjacent position (numeral 64) (environment x 0) both
    for offset in [0,1,15,31] do
      let changed := base.write (plus position offset) (numeral 1) (.byte (numeral 0xaa))
      let actual := MachineState.writeBytes memory ⟨#[0xaa]⟩ (x+offset)
      compare changed position (numeral 32) (environment x 0) actual
    let dynamic := base.write (plus position 32) length (.zero length)
    let n := x%32
    let actual := MachineState.writeBytes memory (Sequence.zero n).toBytes (x+32)
    compare dynamic position (plus length 32) (environment x n) actual
  let uncertain := ({} : Heap).write parameter (numeral 32) (.word (.lit leftWord))
    |>.write (plus parameter 32) (numeral 32) (.word (.lit rightWord))
  check (!(uncertain.resolve parameter (numeral 64)).isSome)
    "unknown 256-bit wrap was treated as natural concatenation"
  let nearEnd := numeral (UInt256.size-16)
  let wrapped := ({} : Heap).write nearEnd (numeral 32) (.word (.lit leftWord))
    |>.write (numeral 16) (numeral 32) (.word (.lit rightWord))
  check ((wrapped.resolve nearEnd (numeral 32)).isSome &&
    !(wrapped.resolve nearEnd (numeral 64)).isSome)
    "word-start wrap was confused with contiguous natural memory"
  let span : Expr := .binary 0x16 parameter (numeral 65535)
  check (before (numeral 128) span (plus span 192))
    "correlated dynamic endpoint was not separated from the next buffer"
  check (normalize (.binary 3 (.binary 1 position length) position) == length)
    "modular subtraction cancellation failed"
  check (normalize (plus (plus position 32) 32) == plus position 64)
    "constant address reassociation failed"
  let refined := boundsWith [(length,⟨0,7⟩)] (plus length 32)
  check (refined.lo == 32 && refined.hi == 39)
    "path-local bound did not propagate through arithmetic"

end Regression.ByteRegions
