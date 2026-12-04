import EvmSemantics.EVM.Decode

namespace Decompiler

/-- A physical instruction. The immediate contains only bytes actually present in the runtime. -/
structure Instr where
  opcode : UInt8
  immediate : List UInt8 := []
  deriving Repr, BEq, DecidableEq, Inhabited

def Instr.encode (i : Instr) : List UInt8 := i.opcode :: i.immediate
def Instr.size (i : Instr) : Nat := 1 + i.immediate.length
def op (b : UInt8) : Instr := ⟨b, []⟩

def pushWidth (b : UInt8) : Nat :=
  if 0x60 ≤ b && b ≤ 0x7f then b.toNat - 0x5f else 0

def readBE (bytes : List UInt8) : Nat :=
  bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- A tail call per instruction; data inside PUSH is never decoded as an opcode. -/
private def scan (bytes : List UInt8) (acc : List Instr) : List Instr :=
  match bytes with
  | [] => acc.reverse
  | b :: rest =>
    let w := pushWidth b
    scan (rest.drop w) (⟨b, rest.take w⟩ :: acc)
termination_by bytes.length
decreasing_by simp; omega

def decode (bytes : List UInt8) : List Instr := scan bytes []

private theorem scan_encode (bytes : List UInt8) (acc : List Instr) :
    (scan bytes acc).flatMap Instr.encode = acc.reverse.flatMap Instr.encode ++ bytes := by
  fun_induction scan bytes acc with
  | case1 => simp
  | case2 b rest acc ih =>
    simp_all [Instr.encode, List.append_assoc]

theorem decode_encode (bytes : List UInt8) :
    (decode bytes).flatMap Instr.encode = bytes := by simpa [decode] using scan_encode bytes []

/-- The physical immediate and the effective 256-bit PUSH value differ at EOF. -/
def Instr.pushedValue (i : Instr) : Nat :=
  readBE i.immediate <<< (8 * (pushWidth i.opcode - i.immediate.length))

def codeSize (ops : List Instr) : Nat := ops.foldl (fun pc i => pc + i.size) 0

/-- Full-width immediate required for a structural rewrite. Truncated PUSH stays residual. -/
def Instr.pushSize? (i : Instr) : Option Nat := do
  guard (0x60 ≤ i.opcode && i.opcode ≤ 0x7f)
  let w := pushWidth i.opcode
  guard (i.immediate.length == w)
  return w

/-- Big-endian, width-preserving encoding for a source-addressed branch. -/
def pushAddress (width pc : Nat) : Instr :=
  ⟨UInt8.ofNat (0x5f + width),
    (List.range width).reverse.map (fun i => UInt8.ofNat (pc >>> (8*i)))⟩

end Decompiler
