import Decompiler.Memory.ByteNormalize
import Decompiler.Memory.ByteModularSeparation
import Decompiler.Memory.ByteOrder

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- One address relation serves both exact region reads and destructive
    updates. A path fact refines an existing scalar definition; it never
    licenses modular arithmetic to be treated as a natural byte address. -/
def disjointWith (facts : List Fact) (p n q m : Expr) : Bool :=
  disjoint p n q m ||
    (boundsWith facts p).disjoint (boundsWith facts n).hi
      (boundsWith facts q) (boundsWith facts m).hi ||
    ByteNormalize.disjointUnder facts p n q m ||
    ByteModularSeparation.disjoint facts p n q m ||
    ByteOrder.disjoint facts p n q m

def Segment.survivorUnder (s : Segment) (facts : List Fact)
    (p n : Expr) (off count : Nat) : Option Segment := do
  guard (count > 0 && off+count ≤ (boundsWith facts s.size).lo)
  let start ← ByteNormalize.advanceUnder facts s.start off
  guard (disjointWith facts start (numeral count) p n)
  return ⟨start,numeral count,.slice s.value (numeral off) (numeral count)⟩

/-- Proposals may discard additional unknown bytes, but each survivor is
    independently checked. A symbolic writer uses its maximum width while
    the old region contributes only its definitely existing prefix. -/
def Segment.fragmentsUnder (s : Segment) (facts : List Fact) (p n : Expr) : List (Nat × Nat) :=
  let count := (boundsWith facts s.size).lo
  let width := (boundsWith facts n).hi
  match ByteNormalize.distanceUnder facts s.start p with
  | some off => [(0,min count off),(off+width,count-(off+width))]
  | none => match ByteNormalize.distanceUnder facts p s.start with
    | some before => [(width-before,count-(width-before))]
    | none => []

def Segment.eraseUnder (s : Segment) (facts : List Fact) (p n : Expr) : List Segment :=
  if disjointWith facts s.start s.size p n then [s] else
    (s.fragmentsUnder facts p n).filterMap fun (off,count) => s.survivorUnder facts p n off count

def Heap.eraseUnder (h : Heap) (facts : List Fact) (p n : Expr) : Heap :=
  if n == numeral 0 then h else
    ⟨(h.segments.flatMap (fun s => s.eraseUnder facts p n)).take 48⟩

def Heap.writeUnder (h : Heap) (facts : List Fact) (p n : Expr) (value : Value) : Heap :=
  if n == numeral 0 then h else
    ⟨(⟨p,n,value⟩ :: (h.eraseUnder facts p n).segments).take 48⟩

def coverUnder (facts : List Fact) (start size : Expr) : List Segment → Option (Segment × Nat)
  | [] => none
  | s::rest =>
      match ByteNormalize.distanceUnder facts s.start start with
      | some off => if ByteNormalize.withinUnder facts off size s.size then some (s,off)
          else coverUnder facts start size rest
      | none => coverUnder facts start size rest

def prefixUnder (facts : List Fact) (start : Expr) (width : Nat) :
    List Segment → Option (Segment × Nat × Nat)
  | [] => none
  | s::rest =>
      match ByteNormalize.distanceUnder facts s.start start with
      | some off =>
          let count := min width ((boundsWith facts s.size).lo-off)
          if count > 0 && off+count ≤ (boundsWith facts s.size).lo &&
              (boundsWith facts start).hi+count < UInt256.size then some (s,off,count)
          else prefixUnder facts start width rest
      | none => prefixUnder facts start width rest

/-- Contextual concatenation never fills an unknown hole with zeros. Every
    chosen prefix has a lower-bound coverage check and an independent natural
    next address. Fuel exhaustion rejects the recovery, not the source program. -/
def Heap.contextualResolve (h : Heap) (facts : List Fact) (start size : Expr) :
    Nat → Option Value
  | 0 => none
  | remaining+1 =>
      match coverUnder facts start size h.segments with
      | some (s,off) => some (sliced s.value off size s.size)
      | none => do
          let (s,off,count) ← prefixUnder facts start (boundsWith facts size).lo h.segments
          let next ← ByteNormalize.advanceUnder facts start count
          let remainder := ByteNormalize.remainder size count
          let tail ← h.contextualResolve facts next remainder remaining <|>
            h.resolve next remainder remaining
          return .concat (sliced s.value off (numeral count) s.size) tail

def Heap.resolveUnder (h : Heap) (facts : List Fact) (start size : Expr)
    (fuel : Nat := 48) : Option Value :=
  h.contextualResolve facts start size fuel <|> h.resolve start size fuel

end Decompiler.MemoryBytes
