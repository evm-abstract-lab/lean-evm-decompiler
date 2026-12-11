import Decompiler.Memory.ByteScalarNames
import Decompiler.Memory.ByteNormalize
import Decompiler.Memory.ByteFrame

namespace Decompiler.MemoryBytes.ByteCoordinates

open EvmSemantics

/-- Each equation names an actual completed word read. Its expression may
    be different in different caller contexts; the source sample is the
    common binding. This table is separate from optional display names. -/
abbrev Names := ScalarNames.Names

def Holds (env : SSA.Ref → UInt256) (names : Names) : Prop :=
  ∀ expression site, (expression,site) ∈ names →
    expression.eval env = some (env (.word site))

/-- Keep actual equations, not asserted equalities between two callers.
    A repeated read binds a fresh word and replaces its old equation. -/
def remember (names : Names) (site : Nat) (expression : Expr) : Names :=
  ((expression,site) :: names.filter (fun item => item.2 != site)).take 128

/-- Both sides of an equation must survive a dynamic source rebinding. A
    name whose word is still allocated but whose RHS changed is insufficient. -/
def stable (frame : ByteFrame.Frame) (names : Names) : Names :=
  names.filter fun (expression,site) =>
    !frame.rebinds site && ByteFrame.stableExpr frame.rebinds expression

/-- Try only a proved natural constant displacement from a real sample.
    This handles reassociated allocator expressions such as n*32+192 versus
    n*32+160. Negative modular differences cannot disguise a size as a large
    positive offset from the allocation pointer. -/
def offset (facts : List Fact) : Names → Expr → Option Expr
  | [],_ => none
  | (key,site) :: rest,expression =>
    match ByteNormalize.distanceUnder facts key expression with
    | some gap => some (.binary 1 (.ref (.word site)) (numeral gap))
    | none => offset facts rest expression

def proposal (facts : List Fact) (names : Names) (expression : Expr) : Option Expr :=
  match ScalarNames.lookup names expression with
  | some site => some (.ref (.word site))
  | none =>
    -- In contrast to exact lookup, an offset match must establish that the
    -- complete original expression evaluates. A failed expression cannot be
    -- replaced by a total addition of a sampled word.
    if ByteQuery.scalarTotal expression then offset facts names expression else none

def name (facts : List Fact) (names : Names) : Expr → Option Expr
  | .lit _ => none
  | expression => proposal facts names expression

def scalar (facts : List Fact) (names : Names) (expression : Expr) : Expr :=
  match name facts names expression with
  | some result => result
  | none => match expression with
    | .ref reference => .ref reference
    | .lit number => .lit number
    | .sampledHash site => .sampledHash site
    | .sampledUnary site opcode argument => .sampledUnary site opcode argument
    | .unary opcode child => .unary opcode (scalar facts names child)
    | .binary opcode left right => .binary opcode (scalar facts names left) (scalar facts names right)
    | .ternary opcode first second third => .ternary opcode
        (scalar facts names first) (scalar facts names second) (scalar facts names third)

def value (facts : List Fact) (names : Names) : Value → Value
  | .empty => .empty
  | .word expression => .word (scalar facts names expression)
  | .byte expression => .byte (scalar facts names expression)
  | .zero size => .zero (scalar facts names size)
  | .source kind site start size => .source kind site (scalar facts names start) (scalar facts names size)
  | .saved site size => .saved site (scalar facts names size)
  | .region reference size => .region reference (scalar facts names size)
  | .returnedPrefix site capacity => .returnedPrefix site (scalar facts names capacity)
  | .storageWords site key count => .storageWords site (scalar facts names key) (scalar facts names count)
  | .concat left right => .concat (value facts names left) (value facts names right)
  | .slice bytes start size => .slice (value facts names bytes) (scalar facts names start) (scalar facts names size)
  | .select condition yes no => .select (scalar facts names condition)
      (value facts names yes) (value facts names no)
  | .imageWrite previous start words bytes => .imageWrite
      (value facts names previous) (scalar facts names start) words (value facts names bytes)
  | .imageSlice previous start size => .imageSlice
      (value facts names previous) (scalar facts names start) (scalar facts names size)

def segment (facts : List Fact) (names : Names) (input : Segment) : Segment :=
  ⟨scalar facts names input.start,scalar facts names input.size,value facts names input.value⟩

def heap (facts : List Fact) (names : Names) (input : Heap) : Heap :=
  ⟨input.segments.map (segment facts names)⟩

def facts (input : List Fact) (names : Names) : List Fact :=
  input.map fun (expression,range) => (scalar input names expression,range)

def sites : Expr → List Nat
  | .ref (.word site) | .sampledHash site => [site]
  | .sampledUnary site _ argument => site :: sites argument
  | .ref (.entry ..) | .lit _ => []
  | .unary _ child => sites child
  | .binary _ left right => sites left ++ sites right
  | .ternary _ first second third => sites first ++ sites second ++ sites third

end Decompiler.MemoryBytes.ByteCoordinates
