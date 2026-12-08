import Decompiler.Memory.ByteValue
import Decompiler.Memory.Range

namespace Decompiler.MemoryBytes

open EvmSemantics
open MemoryRange

/-- Scalar bounds are derived from the expression itself, never from an
    assumed contract ABI or a user supplied length limit. -/
def bounds : Expr → Range
  | .lit n => Range.exact n.toNat
  | .unary 0x15 a => (bounds a).isZero
  | .binary 1 a b => (bounds a).add (bounds b)
  | .binary 2 a b => (bounds a).mul (bounds b)
  | .binary 3 a b => (bounds a).sub (bounds b)
  | .binary 4 a b => (bounds a).div (bounds b)
  | .binary 0x10 a b => (bounds a).lt (bounds b)
  | .binary 0x14 a b => (bounds a).eq (bounds b)
  | .binary 0x16 a b => (bounds a).land (bounds b)
  | .binary 0x1c (.lit shift) a =>
      if shift.toNat ≥ 256 then Range.exact 0 else ⟨0,(bounds a).hi / 2^shift.toNat⟩
  | _ => Range.top

def numeral (n : Nat) : Expr := .lit (UInt256.ofNat n)

private def constantLike : Expr → Bool
  | .lit _ => true
  | _ => false

/-- Keep generated expressions small. All rewrites are EVM word identities;
    range-dependent window reasoning below uses natural arithmetic instead. -/
def scalar (op : UInt8) (args : List Expr) : Option Expr := do
  match args with
  | [a] =>
      guard (Word.unary op).isSome
      return Expr.foldUnary op a
  | [a,b] =>
      guard (Word.binary op).isSome
      if (op == 1 || op == 0x17 || op == 0x18) && b == numeral 0 then return a
      if (op == 1 || op == 0x17 || op == 0x18) && a == numeral 0 then return b
      if op == 2 && b == numeral 1 then return a
      if op == 2 && a == numeral 1 then return b
      if op == 3 && a == b then return numeral 0
      if op == 3 then
        match a with
        | .binary 1 x y =>
          if x == b then return y
          if y == b then return x
        | _ => pure ()
      if op == 1 then
        match a,b with
        | .binary 1 x (.lit m),.lit n | .lit n,.binary 1 x (.lit m) =>
          let sum := UInt256.add m n
          if sum.toNat == 0 then return x
          return .binary 1 x (.lit sum)
        | _,_ => pure ()
      if (op == 1 || op == 2) && (constantLike a) && !(constantLike b) then
        return Expr.foldBinary op b a
      return Expr.foldBinary op a b
  | [a,b,c] =>
      guard (op == 8 || op == 9)
      return Expr.foldTernary op a b c
  | _ => none

def add (a b : Expr) : Expr := (scalar 1 [a,b]).getD (.binary 1 a b)

/-- Pure word identities only: subtraction cancellation and reassociation
    remain valid modulo 2^256. Clients interpreting a result as a natural
    distance still need a separate non-wrapping/ordering check. -/
def normalize : Expr → Expr
  | .ref r => .ref r
  | .lit n => .lit n
  | .sampledHash site => .sampledHash site
  | .sampledUnary site op a => .sampledUnary site op (normalize a)
  | .unary op a =>
      let a := normalize a
      (scalar op [a]).getD (.unary op a)
  | .binary op a b =>
      let a := normalize a
      let b := normalize b
      (scalar op [a,b]).getD (.binary op a b)
  | .ternary op a b c =>
      let a := normalize a
      let b := normalize b
      let c := normalize c
      (scalar op [a,b,c]).getD (.ternary op a b c)

abbrev Fact := Expr × Range

/-- Additional bounds refer to these exact scalar definitions. A frontend
    may attach them only on paths where the corresponding branch facts hold. -/
def refineBounds (facts : List Fact) (e : Expr) (initial : Range) : Range :=
  facts.foldl (fun current fact => if fact.1 == e then current.meet fact.2 else current) initial

/-- Structural interval propagation plus local path facts. Contradictory
    facts yield an empty interval; they are not silently changed to true facts. -/
def boundsWith (facts : List Fact) : Expr → Range
  | e@(.lit n) => refineBounds facts e (Range.exact n.toNat)
  | e@(.unary 0x15 a) => refineBounds facts e (boundsWith facts a).isZero
  | e@(.binary 1 a b) => refineBounds facts e ((boundsWith facts a).add (boundsWith facts b))
  | e@(.binary 2 a b) => refineBounds facts e ((boundsWith facts a).mul (boundsWith facts b))
  | e@(.binary 3 a b) => refineBounds facts e ((boundsWith facts a).sub (boundsWith facts b))
  | e@(.binary 4 a b) => refineBounds facts e ((boundsWith facts a).div (boundsWith facts b))
  | e@(.binary 0x10 a b) => refineBounds facts e ((boundsWith facts a).lt (boundsWith facts b))
  | e@(.binary 0x14 a b) => refineBounds facts e ((boundsWith facts a).eq (boundsWith facts b))
  | e@(.binary 0x16 a b) => refineBounds facts e ((boundsWith facts a).land (boundsWith facts b))
  | e@(.binary 0x1c (.lit shift) a) => refineBounds facts e
      (if shift.toNat ≥ 256 then Range.exact 0 else ⟨0,(boundsWith facts a).hi / 2^shift.toNat⟩)
  | e => refineBounds facts e Range.top

def constant : Expr → Option Nat
  | .lit n => some n.toNat
  | _ => none

def additive : Expr → Expr × Nat
  | .binary 1 a (.lit n) =>
      if (bounds a).hi+n.toNat < UInt256.size then
        let (base,k) := additive a
        (base,k+n.toNat)
      else (.binary 1 a (.lit n),0)
  | .binary 1 (.lit n) a =>
      if (bounds a).hi+n.toNat < UInt256.size then
        let (base,k) := additive a
        (base,k+n.toNat)
      else (.binary 1 (.lit n) a,0)
  | e => (e,0)

/-- A returned distance is an ordinary nonnegative distance, not a wrapped
    subtraction. Symbolic base+constant forms require no-wrap bounds. -/
def distance (start point : Expr) : Option Nat := do
  if start == point then return 0
  if let some a := constant start then
    if let some b := constant point then
      guard (a ≤ b)
      return b-a
  let (a,x) := additive start
  let (b,y) := additive point
  guard (a == b && x ≤ y)
  return y-x

/-- The usual word-rounding relation is checked with non-wrapping arithmetic;
    it is a relation between the same size expression, not two loose ranges. -/
def roundsUp (size total : Expr) : Bool :=
  let count := Expr.binary 4 (.binary 1 size (numeral 31)) (numeral 32)
  (total == .binary 2 count (numeral 32)) &&
    (bounds size).hi+31 < UInt256.size &&
    (((bounds size).hi+31)/32)*32 < UInt256.size

def within (offset : Nat) (size total : Expr) : Bool :=
  (offset == 0 && (size == total || roundsUp size total)) ||
    offset+(bounds size).hi ≤ (bounds total).lo

/-- Correlated addresses can be separate even when their independent interval
    bounds overlap. The distance is checked as a natural, non-wrapping offset. -/
def before (p n q : Expr) : Bool :=
  ((distance p q).any fun gap => (bounds n).hi ≤ gap) ||
    ((bounds p).hi+(bounds n).hi < UInt256.size &&
      (distance (.binary 1 p n) q).isSome)

def disjoint (p n q m : Expr) : Bool :=
  (bounds p).disjoint (bounds n).hi (bounds q) (bounds m).hi ||
    before p n q || before q m p

/-- Construct a pointer advanced in natural arithmetic. A successful result
    never silently replaces an address above the word limit with address zero. -/
def advance (start : Expr) (count : Nat) : Option Expr := do
  guard ((bounds start).hi+count < UInt256.size)
  if count == 0 then return start
  if let some base := constant start then return numeral (base+count)
  return .binary 1 start (numeral count)

def sliced (value : Value) (offset : Nat) (size total : Expr) : Value :=
  if offset == 0 && size == total then value else .slice value (numeral offset) size

structure Segment where
  start : Expr
  size : Expr
  value : Value
  deriving Repr, DecidableEq, Inhabited

structure Heap where
  segments : List Segment := []
  deriving Repr, DecidableEq, Inhabited

/-- A fragment proposal independently checks both its old content coverage
    and its separation from the overwritten bytes. This also handles symbolic
    base addresses; numerical coincidence is not a substitute for either check. -/
def Segment.survivor (s : Segment) (p n : Expr) (off count : Nat) : Option Segment := do
  guard (count > 0 && off+count ≤ (bounds s.size).lo)
  let start ← advance s.start off
  guard (disjoint start (numeral count) p n)
  return ⟨start,numeral count,.slice s.value (numeral off) (numeral count)⟩

private def Segment.fragments (s : Segment) (p n : Expr) : List (Nat × Nat) :=
  match constant s.size,constant n with
  | some count,some width =>
      match distance s.start p with
      | some off => [(0,min count off),(off+width,count-(off+width))]
      | none => match distance p s.start with
        | some before => [(width-before,count-(width-before))]
        | none => []
  | _,_ => []

def Segment.erase (s : Segment) (p n : Expr) : List Segment :=
  if disjoint s.start s.size p n then [s] else
    (s.fragments p n).filterMap fun (off,count) => s.survivor p n off count

/-- Forget overlapping bytes, preserving checked prefix/suffix fragments at
    concrete or shared symbolic bases. Fragment addresses outside the word
    range are discarded rather than silently wrapped to address zero. -/
def Heap.erase (h : Heap) (p n : Expr) : Heap :=
  if n == numeral 0 then h else ⟨(h.segments.flatMap (fun s => s.erase p n)).take 48⟩

def Heap.write (h : Heap) (p n : Expr) (value : Value) : Heap :=
  if n == numeral 0 then h else
  let rest := h.erase p n
  ⟨(⟨p,n,value⟩ :: rest.segments).take 48⟩

/-- Return a segment only with its checked natural offset and full coverage. -/
def cover (start size : Expr) : List Segment → Option (Segment × Nat)
  | [] => none
  | s::rest =>
      match distance s.start start with
      | some off => if within off size s.size then some (s,off) else cover start size rest
      | none => cover start size rest

/-- Find the nonempty fixed-width prefix beginning at `start`. -/
def fixedPrefix (start width : Nat) : List Segment → Option (Segment × Nat × Nat)
  | [] => none
  | s::rest =>
      match constant s.start,constant s.size with
      | some base,some len =>
          if base ≤ start && start < base+len then
            let count := min width (base+len-start)
            if count > 0 && start+count < UInt256.size then some (s,start-base,count)
            else fixedPrefix start width rest
          else fixedPrefix start width rest
      | _,_ => fixedPrefix start width rest

/-- Find a fixed-width prefix relative to a symbolic start. Shared symbolic
    bases use `distance`; every selected byte is within the segment's minimum
    size. The recursive continuation is checked separately by `advance`. -/
def symbolicPrefix (start : Expr) (width : Nat) : List Segment → Option (Segment × Nat × Nat)
  | [] => none
  | s::rest =>
      match distance s.start start with
      | some off =>
          let count := min width ((bounds s.size).lo-off)
          if count > 0 && off+count ≤ (bounds s.size).lo &&
              (bounds start).hi+count < UInt256.size then some (s,off,count)
          else symbolicPrefix start width rest
      | none => symbolicPrefix start width rest

/-- Remove a known prefix with ordinary natural subtraction. A symbolic
    additive form is accepted only when its constant suffix covers the prefix
    and the complete addition is proved not to wrap. -/
def dropPrefix (size : Expr) (count : Nat) : Option Expr := do
  if count == 0 then return size
  if let some n := constant size then
    guard (count ≤ n)
    return numeral (n-count)
  let (base,k) := additive size
  guard (count ≤ k && (bounds base).hi+k < UInt256.size)
  if count == k then return base
  return .binary 1 base (numeral (k-count))

/-- Resolve an entirely covered window. Padded slices are used only with
    coverage evidence. A nonconstant request may use a completely resolved
    fixed upper envelope; that fallback cannot invent adjacent zeroes. -/
def Heap.resolve (h : Heap) (start size : Expr) (fuel : Nat := 48) : Option Value :=
  if size == numeral 0 then some .empty else
  match fuel with
  | 0 => none
  | remaining+1 =>
      match cover start size h.segments with
      | some (s,off) => some (sliced s.value off size s.size)
      | none => do
          let combined := do
            let (s,off,count) ← symbolicPrefix start (bounds size).lo h.segments
            let remainder ← dropPrefix size count
            let next ← advance start count
            let first := sliced s.value off (numeral count) s.size
            let rest ← h.resolve next remainder remaining
            return Value.concat first rest
          if let some result := combined then return result
          guard (constant size).isNone
          let full ← h.resolve start (numeral (bounds size).hi) remaining
          return .slice full (numeral 0) size

end Decompiler.MemoryBytes
