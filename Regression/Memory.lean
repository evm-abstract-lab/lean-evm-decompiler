import Decompiler

namespace Regression.Memory

open Decompiler Decompiler.Graph EvmSemantics

private def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)

private def store (h : Heap) (addr : Nat) (value : Words) : Heap :=
  h.step 0x52 [.one addr,value] .empty

/-- The fresh paths target 16 and 23. An arbitrary initial word can also jump to 32. -/
def joinedJumpCode : ByteArray :=
  let prefixCode := Hex.hexToBytes "3460085760075f525b5f5160100156005b0000000000005b00"
  prefixCode ++ ByteArray.mk (Array.replicate (32-prefixCode.size) 0) ++ Hex.hexToBytes "5b00"

private def joins : IO Unit := do
  let fresh : Heap := {zeroFrom := some 0}
  let seven := store fresh 0 (.one 7)
  for joined in [seven.merge fresh, fresh.merge seven] do
    check "one arm retains the initial zero word" (joined.loadWord 0 == .finite [0,7])
    check "matching zero bytes survive a partial disagreement"
      (joined.slice? 30 1 == some [0] && (joined.slice? 31 1).isNone)
  let arbitrary : Heap := {}
  check "arbitrary entry cannot supply an implicit zero"
    ((seven.merge arbitrary).loadWord 0 == .any && (seven.merge arbitrary).slice? 30 1 == none)
  check "different explicit words" ((seven.merge (store fresh 0 (.one 9))).loadWord 0 == .finite [7,9])
  check "implicit zero already belongs to the word" (((store fresh 0 (.congruent 256 0)).merge fresh).loadWord 0 == .congruent 256 0)
  -- Merge before loading: JUMP(16 + MLOAD(0)) can reach labels 16 and 23.
  let some machine := prepare (decompile fullTrace joinedJumpCode) | throw (IO.userError "invalid join fixture")
  check "implicit-zero join reaches both targets" ((machine.suggestions.getD 14 {}).targets == [16,23] && machine.runtime == joinedJumpCode)

private def symbolicStore (a : Aliases Nat) (dst : Address Nat) (v : Nat) : Aliases Nat :=
  a.write 0x52 (fun _ => some dst) [.any,.one v]

private def symbolic : IO Unit := do
  let p : Address Nat := .variable 0
  let q : Address Nat := .variable 1
  let a := symbolicStore {} p 48
  let two := symbolicStore a (p.add 32) 9
  check "disjoint symbolic words" (two.read 0x51 p == .one 48 && two.read 0x51 (p.add 32) == .one 9)
  check "partially overlapping symbolic words" ((symbolicStore a (p.add 31) 9).read 0x51 p == .any)
  check "different bases may alias" ((symbolicStore a q 9).read 0x51 p == .any)
  check "offsets wrap at the EVM word modulus"
    (!(p.disjoint 32 (p.add (UInt256.size-31)) 32) && p.disjoint 32 (p.add (UInt256.size-32)) 32 &&
     two.read 0x51 ((p.add 32).add (UInt256.size-32)) == .one 48)
  let one := two.write 0x53 (fun _ => some (p.add 32)) [.any,.one 255]
  check "one byte only invalidates the touched word" (one.read 0x51 p == .one 48 && one.read 0x51 (p.add 32) == .any)
  let externalCopy := two.write 0x3c (fun i => if i == 1 then some (p.add 32) else none) [.any,.any,.any,.one 2]
  check "EXTCODECOPY destination is its second operand" (externalCopy.read 0x51 p == .one 48 &&
    externalCopy.read 0x51 (p.add 32) == .any)
  check "zero-length copy at unknown address" ((two.write 0x5e (fun _ => none) [.any,.any,.one 0]).memory == two.memory)
  check "symbolic merge uses facts from both arms" ((two.merge (symbolicStore {} p 7)).read 0x51 p == .finite [7,48] &&
    (two.merge a).read 0x51 (p.add 32) == .any)
  let mut many : Aliases Nat := {}
  for i in [:17] do many := symbolicStore many (p.add (32*i)) i
  check "bounded symbolic writes" (many.memory.length == 16 && many.read 0x51 p == .any &&
    many.read 0x51 (p.add 512) == .one 16)

/-- CALL and CALLCODE have one more operand (value) before the input and output windows. -/
private def callPrefix (op : UInt8) : List Words :=
  if op == 0xf1 || op == 0xf2 then [.any,.any,.any,.any,.any] else [.any,.any,.any,.any]

private def calls : IO Unit := do
  let h := store (store (store {} 0 (.one 0x1234)) 32 (.one 2)) 64 (.one 3)
  let h := (h.step 0x55 [.one 1,.one 7] .empty).step 0x5d [.one 1,.one 9] .empty
  let p : Address Nat := .variable 0
  let aliases := symbolicStore (symbolicStore {} p 3) (p.add 32) 4
  let aliases := (aliases.write 0x55 (fun _ => some p) [.any,.one 7]).write 0x5d (fun _ => some p) [.any,.one 9]
  for op in [(0xf1 : UInt8),0xf2,0xf4,0xfa] do
    let pre := callPrefix op
    let after := h.step op (pre ++ [.one 31,.one 2]) .empty
    check s!"{op} output straddles two words" (after.loadWord 0 == .any && after.loadWord 32 == .any &&
      after.loadWord 64 == .one 3 && after.slice? 30 1 == some [0x12] && (after.slice? 31 1).isNone)
    let empty := h.step op (pre ++ [.any,.one 0]) .empty
    check s!"{op} empty output window" (empty.words == h.words && empty.bytes == h.bytes && empty.zeroFrom == h.zeroFrom)
    for sample in [after,empty] do
      check s!"{op} storage effects" (sample.read 0x54 [.one 1] == (if op == 0xfa then .one 7 else .any) &&
        sample.read 0x5c [.one 1] == (if op == 0xfa then .one 9 else .any))
    for window in [[Words.any,.one 1],[.one 64,.any]] do
      check s!"{op} unknown output window" ((h.step op (pre ++ window) .empty).loadWord 64 == .any)
    let key (i : Nat) := if i == pre.length then some (p.add 32) else none
    let kept := aliases.write op key (pre ++ [.any,.one 1])
    check s!"{op} symbolic output offset" (kept.read 0x51 p == .one 3 && kept.read 0x51 (p.add 32) == .any)
    let noop := aliases.write op (fun _ => none) (pre ++ [.any,.one 0])
    check s!"{op} empty symbolic output" (noop.memory == aliases.memory &&
      noop.read 0x54 p == (if op == 0xfa then .one 7 else .any) &&
      noop.read 0x5c p == (if op == 0xfa then .one 9 else .any))

private def callerRelative (delta : UInt8) : IO Unit := do
  -- Keep caller & 255 on the stack across a block boundary, then jump through the first word.
  let head := Hex.hexToBytes "3360ff166030815260098160" ++ ByteArray.mk #[delta] ++ Hex.hexToBytes "01525b5156"
  let code := head ++ ByteArray.mk (Array.replicate (48-head.size) 0) ++ Hex.hexToBytes "5b00"
  let program := decompile fullTrace code
  let some machine := prepare program | throw (IO.userError "invalid memory fixture")
  check "caller-relative jump candidates" ((machine.suggestions.getD (head.size-1) {}).targets == (if delta == 32 then [48] else []))
  check "memory analysis preserves original instructions" (machine.runtime == code)

def run : IO Unit := do
  joins
  symbolic
  calls
  callerRelative 32
  callerRelative 31

end Regression.Memory
