import Decompiler.Proof.Memory

namespace Decompiler.IR
open EvmSemantics

/-- The proof is erased; every cached SSA value names exactly one 32-byte
    projection of this immutable memory version. -/
structure MemoryRegister (m : Memory) where
  offset : Nat
  value : UInt256
  correct : value = MachineState.readWord m.bytes offset

structure MemoryRegisters where
  heap : Memory
  locals : List (MemoryRegister heap) := []
  fixed : Array (Option (MemoryRegister heap)) := #[]

def MemoryRegisters.bytes (s : MemoryRegisters) := s.heap.bytes

/-- Word value numbering across actual control-flow edges. A first demand
    beyond the raw byte extent reads zero even after MSIZE was increased. -/
inductive WordSource where
  | fixed | local | zero | writer | pieces | input | lanes | literal | slice
  deriving BEq, Repr, Inhabited

structure Resolution (m : Memory) (p : Nat) where
  value : UInt256
  source : WordSource
  correct : value = MachineState.readWord m.bytes p

private def bucket (p : Nat) := (p / 32) % 16

def MemoryRegisters.resolve (s : MemoryRegisters) (p : Nat) (use : MemoryUse) (hint : MemoryHint) :
    Resolution s.heap p := Id.run do
  if hint.offsets.contains p then
    if let some (some b) := s.fixed[bucket p]? then
      if h : b.offset = p then return ⟨b.value,.fixed,h ▸ b.correct⟩
  for b in s.locals do
    if h : b.offset = p then return ⟨b.value,.local,h ▸ b.correct⟩
  if h : s.heap.extent ≤ p then return ⟨0,.zero,s.heap.zero_past p h⟩
  if h : s.heap.hole p then return ⟨0,.zero,s.heap.zero_hole p h⟩
  match h : Memory.findWord p use.first s.heap.writes with
  | some value => return ⟨value,.writer,by rw [MachineState.readWord,Proof.Memory.find_slice h,Proof.Memory.decode_be32]⟩
  | none => pure ()
  match h : Memory.inputWord p s.heap.writes with
  | some value => return ⟨value,.input,Proof.Memory.input_word s.heap.base _ _ _ h⟩
  | none => pure ()
  if !use.pieces.isEmpty then
    match h : s.heap.firstRecipe p 32 (use.pieces :: use.alternatives) with
    | some bytes =>
      return ⟨UInt256.ofNat (Data.Bytes.bytesToBigEndianNat bytes),.pieces,by
        rw [Proof.Memory.first_recipe h,MachineState.readWord]⟩
    | none => pure ()
  if s.heap.writes.any (fun w => decide (p < w.offset+w.fragment.size ∧ w.offset < p+32)) then
    return ⟨s.heap.laneWord p,.lanes,Proof.Memory.lane_word ..⟩
  let bytes := s.heap.range p 32
  for candidate in hint.values do
    let v := UInt256.ofNat candidate
    if h : bytes = be32 v then
      return ⟨v,.literal,by
        change s.heap.range p 32 = be32 v at h
        rw [MachineState.readWord,← Proof.Memory.range_eq,h,Proof.Memory.decode_be32]⟩
  return ⟨UInt256.ofNat (Data.Bytes.bytesToBigEndianNat bytes),.slice,by rw [MachineState.readWord,← Proof.Memory.range_eq]⟩

def MemoryRegisters.remember (s : MemoryRegisters) (p : Nat) (v : Resolution s.heap p) (hint : MemoryHint) : MemoryRegisters :=
  let b : MemoryRegister s.heap := ⟨p,v.value,v.correct⟩
  if hint.offsets.contains p then
    let slots := if s.fixed.size != 16 then Array.replicate 16 none else s.fixed
    {s with fixed := slots.set! (bucket p) (some b)}
  else {s with locals := b :: (s.locals.filter (·.offset != p)).take 31}

def MemoryRegisters.define (s : MemoryRegisters) (p : Nat) (f : Fragment) (site : Nat) : MemoryRegisters :=
  if f.size = 0 then s else
  let keep := fun (b : MemoryRegister s.heap) =>
    if h : b.offset+32 ≤ p ∨ p+f.size ≤ b.offset then
      some (⟨b.offset,b.value,b.correct.trans (s.heap.readWord_disjoint p f site b.offset h)⟩ : MemoryRegister (s.heap.define p f site))
    else none
  ⟨s.heap.define p f site,s.locals.filterMap keep,s.fixed.map (·.bind keep)⟩

/-- Equality of the previous value is sufficient only within the already
    materialized extent. A zero store beyond it still changes fullTrace. -/
def MemoryRegisters.store (s : MemoryRegisters) (p : Nat) (v : UInt256) (site : Nat) : MemoryRegisters :=
  if p+32 ≤ s.heap.extent && Memory.findWord p [] s.heap.writes == some v then s
  else s.define p (.word v) site

end Decompiler.IR
