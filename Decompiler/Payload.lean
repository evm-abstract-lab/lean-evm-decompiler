import Decompiler.Bytecode
import EvmSemantics.Machine.MachineState
import EvmSemantics.Data.Hex

namespace Decompiler.Payload

abbrev Writes := List (Nat × UInt8)

def read (initial : Nat → UInt8) (writes : Writes) (i : Nat) : UInt8 :=
  (writes.lookup i).getD (initial i)

def exact (writes : Writes) (indices : List Nat) : Option (List UInt8) :=
  indices.mapM (writes.lookup ·)

/-- Every returned byte is accounted for by a write, independently of the
    memory contents on entry to the failure path. -/
theorem exact_sound (initial : Nat → UInt8) (writes : Writes) (indices : List Nat)
    {bytes : List UInt8} (h : exact writes indices = some bytes) :
    indices.map (read initial writes) = bytes := by
  induction indices generalizing bytes with
  | nil => simpa [exact] using h
  | cons i is ih =>
    cases hi : writes.lookup i <;> cases ht : exact writes is <;>
      simp_all [exact, read, List.mapM_cons, Option.pure_def, Option.bind_eq_bind]

private def pushed (i : Instr) : Option Nat := do
  guard (i == op 0x5f || i.pushSize?.isSome)
  return i.pushedValue

private def store (writes : Writes) (addr value len : Nat) : Writes :=
  ((List.range len).map fun i => (addr+i,UInt8.ofNat (value >>> (8*(len-1-i))))) ++ writes

/-- Literal MSTORE/MSTORE8 sequences followed by the two REVERT operands.
    Overlapping writes use the latest byte. Missing and symbolic bytes stay open. -/
private def scan : List Instr → Writes → Option (List UInt8)
  | [len,addr],writes => do
    let size ← pushed len
    let start ← pushed addr
    guard (size ≤ 1024)
    exact writes ((List.range size).map (start+·))
  | value :: addr :: i :: rest,writes => do
    guard (i == op 0x52 || i == op 0x53)
    scan rest (store writes (← pushed addr) (← pushed value) (if i.opcode == 0x52 then 32 else 1))
  | _,_ => none

def bytes (failure : Array Instr) : Option (List UInt8) :=
  match failure.toList with
  | [p,⟨0x80,[]⟩] => if pushed p == some 0 then some [] else none
  | ops => scan ops []

private inductive BufferWord where
  | literal (n : Nat) | length
  deriving BEq

/-- Recognize a full RETURNDATACOPY followed by REVERT at the same offset.
    DUP/SWAP preserve provenance. Writes, calls and partial copies invalidate
    this classification and keep the explicit failure body. -/
def forwardsReturnData (code : Array Instr) : Bool := Id.run do
  let mut stack : List BufferWord := []
  let mut copied := none
  for i in code do
    let op := i.opcode
    if let some n := pushed i then stack := .literal n :: stack
    else if op == 0x3d then stack := .length :: stack
    else if 0x80 ≤ op && op ≤ 0x8f then
      let some x := stack[op.toNat-0x80]? | return false
      stack := x :: stack
    else if 0x90 ≤ op && op ≤ 0x9f then
      let d := op.toNat-0x8f
      let some a := stack[0]? | return false
      let some b := stack[d]? | return false
      stack := (stack.set 0 b).set d a
    else if op == 0x50 then
      let _ :: tail := stack | return false
      stack := tail
    else if op == 0x3e then
      let .literal dst :: .literal 0 :: .length :: tail := stack | return false
      copied := some dst
      stack := tail
    else return false
  let .literal dst :: .length :: _ := stack | return false
  return copied == some dst

/-- The copy and the REVERT read the same slice of the reference EVM memory. -/
theorem forwarded_byte (mem copied : ByteArray) (dst i : Nat) (inside : i < copied.size) :
    (EvmSemantics.MachineState.writeBytes mem copied dst)[dst+i]?.getD 0 = copied[i]?.getD 0 := by
  rw [EvmSemantics.MachineState.writeBytes_getElem?_getD]
  simp [inside]

/-- Cross-block facts propose display cases. A case is selected only when
    the actual REVERT buffer matches its bytes, with a byte-preserving default. -/
inductive Matched where
  | known (bytes : List UInt8)
  | original (bytes : List UInt8)
  deriving DecidableEq, Repr

def Matched.bytes : Matched → List UInt8
  | .known bs | .original bs => bs

def matchBytes (cases : List (List UInt8)) (actual : List UInt8) : Matched :=
  match cases with
  | [] => .original actual
  | c :: rest => if c = actual then .known c else matchBytes rest actual

theorem matchBytes_exact (cases : List (List UInt8)) (actual : List UInt8) :
    (matchBytes cases actual).bytes = actual := by
  induction cases with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = actual
    · subst c; simp [matchBytes,Matched.bytes]
    · simpa only [matchBytes,if_neg h] using ih

/-- Exact byte strings stay visible alongside the ABI interpretation. -/
def describe (bs : List UInt8) : String := Id.run do
  if bs.isEmpty then return "empty"
  let hex := "0x" ++ EvmSemantics.Hex.bytesToHex ⟨bs.toArray⟩
  if bs.take 4 == [0x4e,0x48,0x7b,0x71] && bs.length == 36 then
    return hex ++ s!" /* Panic({readBE (bs.drop 4)}) */"
  if bs.take 4 == [0x08,0xc3,0x79,0xa0] && bs.length ≥ 68 && readBE ((bs.drop 4).take 32) == 32 then
    let size := readBE ((bs.drop 36).take 32)
    let tail := bs.drop 68
    if tail.length == (size+31)/32*32 && (tail.drop size).all (· == 0) then
      if let some text := String.fromUTF8? ⟨(tail.take size).toArray⟩ then
        -- A byte string cannot introduce a comment terminator into the listing.
        if text.toList.all (fun c => c.toNat ≥ 32 && c.toNat ≤ 126 && c != '*' && c != '/') then
          return hex ++ " /* Error(" ++ reprStr text ++ ") */"
  return hex

end Decompiler.Payload
