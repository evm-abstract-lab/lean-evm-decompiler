import Decompiler.Memory.ByteHeapContext
import Decompiler.Memory.ByteOrder
import Decompiler.Memory.ByteWordDecoder
import Decompiler.Memory.ByteFrame

namespace Decompiler.MemoryBytes.ByteCellInvariant

open EvmSemantics

/-- A predicate about the actual current word stored at a byte address. A
    lower bound is symbolic; the upper bound is a proposed natural bound,
    which must be checked at every entry and every feedback edge. -/
inductive Predicate where
  | equal (value : Expr)
  | between (lower : Expr) (upper : Nat)
  deriving Repr,DecidableEq,Inhabited

def Predicate.expression : Predicate → Expr
  | .equal value | .between value _ => value

def Predicate.map (f : Expr → Expr) : Predicate → Predicate
  | .equal value => .equal (f value)
  | .between lower upper => .between (f lower) upper

def Predicate.accepts (facts : List Fact) (predicate : Predicate) (actual : Expr) : Bool :=
  match predicate with
  | .equal value => actual == value
  | .between lower upper => ByteQuery.scalarTotal lower &&
      ByteOrder.atMost facts lower actual && (boundsWith facts actual).hi ≤ upper

structure Cell where
  address : Expr
  predicate : Predicate
  deriving Repr,DecidableEq,Inhabited

/-- A loop seed is a proposed invariant, not a fact imported from a previous
    analysis run. The same physical header must validate all actual entries. -/
structure Seed where
  header : Nat
  ordinal : Nat
  cell : Cell
  deriving Repr,DecidableEq,Inhabited

def Cell.map (f : Expr → Expr) (cell : Cell) : Cell :=
  ⟨f cell.address,cell.predicate.map f⟩

def Cell.stableUnder (rebound : ByteFrame.Rebound) (cell : Cell) : Bool :=
  ByteFrame.stableExpr rebound cell.address &&
    ByteFrame.stableExpr rebound cell.predicate.expression

def Cell.stable (frame : ByteFrame.Frame) (cell : Cell) : Bool :=
  cell.stableUnder frame.rebinds

/-- A macro executes every producer in its hidden source range. Physical
    separation of the memory cell does not preserve an address or predicate
    that still mentions one of those producers' previous dynamic values. -/
def retireRange (first last : Nat) (cells : List Cell) : List Cell :=
  cells.filter (·.stableUnder (fun site => first ≤ site && site < last))

/-- Facts learned from completed reads describe immutable scalar samples.
    Writes alone do not invalidate them, but rebinding any sampled operand
    does. Coordinate rewriting must preserve every successful evaluation. -/
def retireFacts (rebound : ByteFrame.Rebound) (facts : List Fact) : List Fact :=
  facts.filter (fun fact => ByteFrame.stableExpr rebound fact.1)

def mapFacts (f : Expr → Expr) (facts : List Fact) : List Fact :=
  facts.map fun (expression,range) => (f expression,range)

def Cell.segment? (cell : Cell) : Option Segment :=
  match cell.predicate with
  | .equal value => some ⟨cell.address,numeral 32,.word value⟩
  | .between .. => none

/-- The sampled word is bound only after a real MLOAD. These facts describe
    that actual output; they neither invent a scalar for unknown bytes nor
    attach a stale observation to a later visit of the same instruction. -/
def Cell.readFacts (cell : Cell) (sample : Expr) : List Fact :=
  match cell.predicate with
  | .equal _ => []
  | .between lower upper => [
      (.binary 0x10 sample lower,.exact 0),
      (sample,⟨0,min upper (UInt256.size-1)⟩)]

def readFacts (cells : List Cell) (address sample : Expr) : List Fact :=
  (cells.filter (·.address == address)).flatMap (·.readFacts sample)

def separated (facts : List Fact) (cell : Cell) (point size : Expr) : Bool :=
  disjointWith facts cell.address (numeral 32) point size

/-- Partial byte writes and call output prefixes preserve a cell only under
    a checked separation from the entire possible output window. Unknown
    overlap loses this assertion, including a possibly short CALL return. -/
def erase (facts : List Fact) (cells : List Cell) (point capacity : Expr) : List Cell :=
  cells.filter (fun cell => separated facts cell point capacity)

/-- A summarized word loop uses modular word starts. A single natural
    window describes that scatter only when its complete extent fits; a
    wrapped loop must retire all cell predicates until separately modeled. -/
def wordWindowFits (facts : List Fact) (point span : Expr) : Bool :=
  (boundsWith facts point).hi+(boundsWith facts span).hi ≤ UInt256.size

def eraseWords (facts : List Fact) (cells : List Cell) (point span : Expr) : List Cell :=
  if wordWindowFits facts point span then erase facts cells point span else []

/-- A complete word store can re-establish a predicate at the same address.
    A changed allocator may temporarily lose its upper invariant; its exact
    stored expression remains in the ordinary heap and can be checked again
    at the feedback edge after subsequent successful accesses. -/
def writeWord (facts : List Fact) (cells : List Cell) (point value : Expr) : List Cell :=
  cells.filter fun cell => separated facts cell point (numeral 32) ||
    (point == cell.address && cell.predicate.accepts facts value)

def check (facts : List Fact) (heap : Heap) (lookup : ByteWordDecoder.Lookup)
    (cell : Cell) : Bool :=
  ByteQuery.scalarTotal cell.address && match heap.resolveUnder facts cell.address (numeral 32) with
  | none => false
  | some bytes => (ByteWordDecoder.decode lookup 8 bytes).any (cell.predicate.accepts facts)

/-- An incoming assertion may already follow from checked local transfers,
    or may be re-established by decoding the current complete memory word.
    Neither alternative consults the desired seed list itself. -/
def available (facts : List Fact) (heap : Heap) (lookup : ByteWordDecoder.Lookup)
    (current : List Cell) (cell : Cell) : Bool :=
  current.contains cell || check facts heap lookup cell

/-- Concrete checkpoint checker used by the reference-execution adapter.
    It reads physical memory and evaluates the current sampled environment. -/
def Cell.test (env : Environment) (memory : ByteArray) (cell : Cell) : Bool :=
  match cell.address.eval env.words with
  | none => false
  | some address =>
      let actual := MachineState.readWord memory address.toNat
      match cell.predicate with
      | .equal expected => expected.eval env.words == some actual
      | .between lower upper => (lower.eval env.words).any fun bound =>
          bound.toNat ≤ actual.toNat && actual.toNat ≤ upper

end Decompiler.MemoryBytes.ByteCellInvariant
