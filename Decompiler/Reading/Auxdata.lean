import Decompiler.Opcode

namespace Decompiler.Reading

/-- Solidity appends the size of a definite CBOR map as a two-byte big-endian word.
    Recognition only annotates bytes in an independently detached source interval. -/
structure Auxdata where
  start : Nat
  fields : List String
  deriving Repr

namespace Auxdata

/-- A canonical definite-length CBOR header. The entire trailer is at most 65535
    bytes, so none of its supported lengths can require a larger integer. -/
private def header (data : Array UInt8) (at_ kind : Nat) : Option (Nat × Nat) := do
  let b := (← data[at_]?).toNat
  guard (b / 32 == kind)
  match b % 32 with
  | 24 =>
    let n := (← data[at_+1]?).toNat
    guard (24 ≤ n)
    return (n,at_+2)
  | 25 =>
    let n := 256*(← data[at_+1]?).toNat+(← data[at_+2]?).toNat
    guard (256 ≤ n)
    return (n,at_+3)
  | n => guard (n < 24); return (n,at_+1)

private def chunk (data : Array UInt8) (p kind : Nat) : Option (ByteArray × Nat) := do
  let (n,i) ← header data p kind
  guard (i+n ≤ data.size)
  return (⟨data.extract i (i+n)⟩,i+n)

private def field (data : Array UInt8) (p : Nat) (key : String) : Option (String × Nat) := do
  match key with
  | "bzzr0" | "bzzr1" | "ipfs" =>
    let (digest,q) ← chunk data p 2
    guard (if key == "ipfs" then digest.size == 34 && digest.data.extract 0 2 == #[0x12,0x20]
           else digest.size == 32)
    return (hex digest.toList,q)
  | "solc" =>
    if let some (version,q) := chunk data p 2 then
      guard (version.size == 3)
      return (String.intercalate "." (version.toList.map (toString ·.toNat)),q)
    let (raw,q) ← chunk data p 3
    guard (!raw.isEmpty && raw.data.all fun b => (48 ≤ b && b ≤ 57) ||
      (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || [43,45,46].contains b)
    let version ← String.fromUTF8? raw
    return (version,q)
  | "experimental" =>
    let b ← data[p]?
    guard (b == 0xf4 || b == 0xf5)
    return (toString (b == 0xf5),p+1)
  | _ => none

def parse (code : ByteArray) : Option Auxdata := do
  guard (code.size ≥ 3)
  let end_ := code.size-2
  let size := code[end_]!.toNat*256+code[end_+1]!.toNat
  guard (size > 0 && size ≤ end_)
  let start := end_-size
  let body := code.data.extract start end_
  let (n,head) ← header body 0 5
  guard (0 < n && n ≤ 5)
  let mut keys := []
  let mut fields := #[]
  let mut pos := head
  for _ in [:n] do
    let (name,q) ← chunk body pos 3
    let key ← String.fromUTF8? name
    guard (!keys.contains key)
    let (value,next) ← field body q key
    fields := fields.push (key ++ " = " ++ value)
    keys := key :: keys
    pos := next
  guard (pos == body.size && keys.any (· != "experimental"))
  return ⟨start,fields.toList⟩

end Auxdata

private def closesFallthrough (i : Instr) := SSA.boundaryAfter i && i.opcode != 0x57

/-- Cheap cue to select the full layout for straight-line code with a suffix.
    Actual classification is checked afterwards, on every complete raw range. -/
def hasDetachedStart (ops : Array Instr) : Bool := Id.run do
  let mut closed := false
  for i in ops do
    if closed && i.opcode != 0x5b then return true
    closed := closesFallthrough i
  return false

/-- A jump can enter only a physical JUMPDEST. The preceding instruction of a
    detached range also closes fallthrough, including the untaken JUMPI case. -/
def detached (ops : Array Instr) (lo hi : Nat) : Bool :=
  0 < lo && lo < hi && hi ≤ ops.size &&
    (ops[lo-1]?).any closesFallthrough &&
    (ops.extract lo hi).all (·.opcode != 0x5b)

theorem detached_barrier {ops : Array Instr} {lo hi : Nat} (h : detached ops lo hi = true) :
    0 < lo ∧ ∃ i, ops[lo-1]? = some i ∧ SSA.boundaryAfter i = true ∧ i.opcode ≠ 0x57 := by
  simp only [detached, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1, by
    simpa [Option.any_eq_true,closesFallthrough] using h.1.2⟩

theorem detached_no_target {ops : Array Instr} {lo hi : Nat} (h : detached ops lo hi = true)
    {i : Instr} (mem : i ∈ ops.extract lo hi) : i.opcode ≠ 0x5b := by
  simp only [detached, Bool.and_eq_true] at h
  simpa using Array.all_eq_true_iff_forall_mem.mp h.2 i mem

end Decompiler.Reading
