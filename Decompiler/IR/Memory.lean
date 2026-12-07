import EvmSemantics.Machine.MachineState
import Decompiler.Memory.ValueFlow

namespace Decompiler.IR
open EvmSemantics

/-- A byte interval consumed from a particular dynamic store definition. -/
structure BytePiece where
  site : Nat
  offset : Nat
  size : Nat
  word : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Store-site operands offered at a use. Several origins denote an incoming
    memory phi. The runtime checks the active definition and byte interval. -/
structure MemoryUse where
  first : List Nat := []
  second : List Nat := []
  pieces : List BytePiece := []
  alternatives : List (List BytePiece) := []
  deriving BEq, DecidableEq, Inhabited, Repr

/-- Bounded specialization candidates, with an exact residual for every other
    value. Collecting a finite list does not assert exhaustive reachability. -/
structure MemoryHint where
  offsets : List Nat := []
  sizes : List Nat := []
  values : List Nat := []
  deriving BEq, DecidableEq, Repr, Inhabited

def MemoryHint.union (a b : MemoryHint) : MemoryHint :=
  let merge (xs ys : List Nat) := ((xs ++ ys).eraseDups.mergeSort).take 8
  ⟨merge a.offsets b.offsets,merge a.sizes b.sizes,merge a.values b.values⟩

inductive MemoryMode where
  | concrete | words (uses : Array MemoryUse) | regions (uses : Array MemoryUse) (hints : Array MemoryHint)
  | checked (uses : Array MemoryUse) (hints : Array MemoryHint) (plan : MemoryValue.Plan)
  deriving DecidableEq, BEq, Repr, Inhabited

def MemoryMode.useAt : MemoryMode → Nat → MemoryUse
  | .concrete, _ => {}
  | .words uses, pc | .regions uses _, pc | .checked uses _ _, pc => uses[pc]?.getD {}

def MemoryMode.hintAt : MemoryMode → Nat → MemoryHint
  | .regions _ hints, pc | .checked _ hints _, pc => hints[pc]?.getD {}
  | _, _ => {}

def MemoryMode.ruleAt : MemoryMode → Nat → Flow.Rule
  | .checked _ _ plan, pc => plan.rows[pc]?.getD {}
  | _, _ => {}

def MemoryMode.forBody (mode : MemoryMode) (b : Body) : MemoryMode :=
  match mode with
  | .checked uses hints plan => if plan.matchesBody b then mode else .regions uses hints
  | _ => mode

def be32 (w : UInt256) := Data.Bytes.natToBytesPadded w.toNat 32

def Flow.pack : List Flow.BoundWord → ByteArray
  | [] => .empty
  | x :: xs => be32 x.raw ++ Flow.pack xs

/-- A slice captures immutable source bytes. The declared size is exact even
    when a source such as calldata needs right zero padding. -/
inductive Fragment where
  | word (value : UInt256)
  | byte (value : UInt8)
  | buffer (data : ByteArray)
  | view (source : ByteArray) (offset size : Nat)
  deriving Inhabited

def Fragment.bytes : Fragment → ByteArray
  | .word v => be32 v
  | .byte b => ⟨#[b]⟩
  | .buffer data => data
  | .view src p n => MachineState.readPadded src p n

def Fragment.size : Fragment → Nat
  | .word _ => 32
  | .byte _ => 1
  | .buffer data => data.size
  | .view _ _ n => n

/-- Only used within the extent of the captured fragment. -/
def Fragment.part (f : Fragment) (p n : Nat) : ByteArray :=
  match f with
  | .view src off _ => MachineState.readPadded src (off+p) n
  | _ => MachineState.readPadded f.bytes p n

structure MemoryWrite where
  offset : Nat
  fragment : Fragment
  site : Nat
  deriving Inhabited

structure Memory where
  base : ByteArray := .empty
  writes : List MemoryWrite := []
  deriving Inhabited

def Memory.replay (base : ByteArray) : List MemoryWrite → ByteArray
  | [] => base
  | w :: ws => MachineState.writeBytes (replay base ws) w.fragment.bytes w.offset

def Memory.bytes (m : Memory) := replay m.base m.writes

def Memory.extent (m : Memory) : Nat :=
  m.writes.foldr (fun w n => if w.fragment.size = 0 then n else max n (w.offset+w.fragment.size)) m.base.size

/-- A hole below an already allocated region still reads zero if no reaching
    fragment overlaps it and it lies beyond the incoming concrete image. -/
def Memory.hole (m : Memory) (p : Nat) : Bool :=
  m.base.size ≤ p && m.writes.all (fun w => p+32 ≤ w.offset || w.offset+w.fragment.size ≤ p)

def Memory.covered (start size : Nat) (w : MemoryWrite) : Bool :=
  start ≤ w.offset && w.offset+w.fragment.size ≤ start+size

/-- The new version subsumes completely overwritten definitions. Earlier
    versions remain immutable and can still be observed at their source PC. -/
def Memory.define (m : Memory) (offset : Nat) (value : Fragment) (site : Nat) : Memory :=
  if value.size == 0 then m else
  let live := m.writes.filter fun w => !covered offset value.size w
  if live.length < 32 then {m with writes := ⟨offset,value,site⟩ :: live}
  else ⟨m.bytes,[⟨offset,value,site⟩]⟩

def Memory.store (m : Memory) (p : Nat) (v : UInt256) (site : Nat) := m.define p (.word v) site

def Memory.findWord (offset : Nat) (sites : List Nat) : List MemoryWrite → Option UInt256
  | [] => none
  | w :: ws =>
    if offset + 32 ≤ w.offset ∨ w.offset + w.fragment.size ≤ offset then findWord offset sites ws
    else if offset = w.offset then
      match w.fragment with
      | .word v => (some v).filter (fun _ => sites.isEmpty || sites.contains w.site)
      | _ => none
    else none

/-- Partition a demanded interval at the most recent overlapping write. Both
    residual intervals recurse into the earlier version. MCOPY binds its input
    before defining the destination, including when the intervals overlap. -/
def Memory.segments (base : ByteArray) (p n : Nat) : List MemoryWrite → ByteArray
  | [] => MachineState.readPadded base p n
  | w :: ws =>
    if n = 0 then .empty else
    let lo := max p w.offset
    let hi := min (p+n) (w.offset+w.fragment.size)
    if lo < hi then
      segments base p (lo-p) ws ++ w.fragment.part (lo-w.offset) (hi-lo) ++
        segments base hi (p+n-hi) ws
    else segments base p n ws

def Memory.range (m : Memory) (p n : Nat) := segments m.base p n m.writes

/-- A full word inside a captured external slice reads that original immutable
    input directly. The first overlapping definition must cover the entire word. -/
def Memory.inputWord (p : Nat) : List MemoryWrite → Option UInt256
  | [] => none
  | w :: ws =>
    if p+32 ≤ w.offset ∨ w.offset+w.fragment.size ≤ p then inputWord p ws
    else if w.offset ≤ p ∧ p+32 ≤ w.offset+w.fragment.size then
      match w.fragment with
      | .view src off _ => some (MachineState.readWord src (off + (p-w.offset)))
      | .buffer bytes => some (MachineState.readWord bytes (p-w.offset))
      | _ => none
    else none

def Fragment.lane (f : Fragment) (i : Nat) : UInt8 :=
  match f with
  | .word v => UInt8.ofNat ((v.toNat / 256^(31-i)) % 256)
  | .byte b => b
  | .buffer data => data[i]?.getD 0
  | .view src p _ => src[p+i]?.getD 0

def Memory.lane (base : ByteArray) (p : Nat) : List MemoryWrite → UInt8
  | [] => base[p]?.getD 0
  | w :: ws =>
    if w.offset ≤ p ∧ p < w.offset+w.fragment.size then w.fragment.lane (p-w.offset)
    else lane base p ws

/-- Scalar reconstruction of an unaligned or partially overwritten word. -/
def Memory.laneWord (m : Memory) (p : Nat) : UInt256 :=
  UInt256.ofNat ((List.range 32).foldl (fun acc i => acc*256+(lane m.base (p+i) m.writes).toNat) 0)

def Memory.load (m : Memory) (offset : Nat) (sites : List Nat) : UInt256 :=
  match findWord offset sites m.writes with
  | some value => value
  | none => UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (m.range offset 32))

/-- Check the nearest intersecting definition, including writes ignored by
    the abstract alias analysis. Never skip a newer partial overlap. -/
def Memory.piece (p : Nat) (part : BytePiece) : List MemoryWrite → Option ByteArray
  | [] => none
  | w :: ws =>
    if p+part.size ≤ w.offset ∨ w.offset+w.fragment.size ≤ p then piece p part ws
    else if w.site = part.site ∧ p = w.offset+part.offset ∧ part.offset+part.size ≤ w.fragment.size then
      some (w.fragment.part part.offset part.size)
    else none

def Memory.assembleParts (m : Memory) (p n : Nat) : List BytePiece → Option ByteArray
  | [] => if n = 0 then some .empty else none
  | x :: xs => do
    guard (0 < x.size ∧ x.size ≤ n)
    let head ← piece p x m.writes
    let tail ← m.assembleParts (p+x.size) (n-x.size) xs
    return head ++ tail

def Memory.firstRecipe (m : Memory) (p n : Nat) : List (List BytePiece) → Option ByteArray
  | [] => none
  | xs :: rest =>
    match m.assembleParts p n xs with
    | some bytes => some bytes
    | none => m.firstRecipe p n rest

def Memory.wordSlice (m : Memory) (offset size : Nat) (use : MemoryUse) : ByteArray := Id.run do
  if size = 32 then
    if let some a := findWord offset use.first m.writes then return be32 a
  if size = 64 then
    if let some a := findWord offset use.first m.writes then
      if let some b := findWord (offset+32) use.second m.writes then return be32 a ++ be32 b
  return m.range offset size

def Memory.slice (m : Memory) (p n : Nat) (use : MemoryUse) : ByteArray := Id.run do
  if !use.pieces.isEmpty then
    if let some bytes := m.firstRecipe p n (use.pieces :: use.alternatives) then return bytes
  return m.wordSlice p n use

end Decompiler.IR
