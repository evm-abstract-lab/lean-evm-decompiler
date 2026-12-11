import Decompiler.Expression
import Decompiler.Proof.Bytes

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- Byte sources are sampled at an actual producing checkpoint. In particular,
    a returndata or external-code source is never re-read after a later call. -/
inductive Source where
  | calldata | code | returndata | externalCode
  deriving Repr, DecidableEq, Inhabited

/-- A reading-only region parameter belongs to one header context and slot.
    Its binding is independent of source PCs: executing an instruction at
    `header` does not by itself rebind this parameter. Entry/backedge transfer
    must first sample all incoming byte values, then bind their region tuple. -/
structure RegionRef where
  header : Nat
  context : Nat
  slot : Nat
  deriving Repr, DecidableEq, Hashable, Inhabited

def RegionRef.text (reference : RegionRef) : String :=
  s!"region{reference.header}_{reference.context}_{reference.slot}"

/-- A finite symbolic byte value, independent of the memory address where it
    was assembled. `slice` is an exact-length, right-zero-padded slice.
    These are analysis expressions, not a new executable HIR language. -/
inductive Value where
  | empty
  | word (value : Expr)
  | byte (value : Expr)
  | zero (size : Expr)
  | source (kind : Source) (site : Nat) (offset size : Expr)
  | saved (site : Nat) (size : Expr)
  /-- A frozen incoming region version, in its own binding namespace.
      The declared size has the same right-zero-padded meaning as `saved`.
      Availability and simultaneous rebinding are frontend obligations. -/
  | region (reference : RegionRef) (size : Expr)
  /-- The bytes actually copied into caller memory at resumption. `site`
      names the completed call's immutable, full returndata snapshot. A
      short result has a short prefix: it never zero-fills the output window.
      Scope must bind this source after the call, not at its input checkpoint. -/
  | returnedPrefix (site : Nat) (capacity : Expr)
  | storageWords (snapshot : Nat) (firstKey count : Expr)
  | concat (left right : Value)
  | slice (value : Value) (offset size : Expr)
  | select (condition : Expr) (yes no : Value)
  /-- An exact finite byte comprehension over immutable producers, newest
      first. The Boolean marks word-start placement modulo 2^256; the bytes
      of an individual word still occupy ordinary natural addresses. This
      expression never reads runtime memory. Its zero background is legal
      only when analysis has retained the complete fresh-frame write history. -/
  | imageWrite (previous : Value) (start : Expr) (words : Bool) (data : Value)
  | imageSlice (image : Value) (start size : Expr)
  deriving Repr, DecidableEq, Inhabited

/-- A denotation supports arbitrarily large symbolic lengths without building
    an array during analysis. `at` makes the bytes outside the declared size
    zero, matching padded EVM byte reads. -/
structure Sequence where
  size : Nat
  get : Nat → UInt8

def Sequence.at (s : Sequence) (i : Nat) : UInt8 := if i < s.size then s.get i else 0

def Sequence.ofBytes (b : ByteArray) : Sequence := ⟨b.size,fun i => b[i]?.getD 0⟩

/-- Materialization belongs to concrete evaluation or a small regression, not
    to symbolic analysis: the latter carries the finite expression instead. -/
def Sequence.toBytes (s : Sequence) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin s.size => s.at i.val)⟩

def Sequence.zero (n : Nat) : Sequence := ⟨n,fun _ => 0⟩

def Sequence.concat (a b : Sequence) : Sequence :=
  ⟨a.size+b.size,fun i => if i < a.size then a.at i else b.at (i-a.size)⟩

def Sequence.slice (a : Sequence) (p n : Nat) : Sequence := ⟨n,fun i => a.at (p+i)⟩

def Sequence.storageWords (storage : UInt256 → UInt256) (firstKey : UInt256)
    (count : Nat) : Sequence :=
  ⟨32*count,fun i => (IR.be32 (storage (UInt256.ofNat (firstKey.toNat+i/32))))[i%32]?.getD 0⟩

/-- Locate the last word of a finite run covering a natural byte address.
    Only starts wrap: a word starting at modulus-1 also writes bytes above
    the modulus. Keeping that distinction avoids an erroneous circular RAM
    model. `modulus` is explicit so small rings exercise the same arithmetic. -/
def wordScatterIndex (modulus start length address : Nat) : Option Nat := do
  guard (0 < modulus && modulus % 32 == 0 && length % 32 == 0)
  let first := start % modulus
  let phase := first % 32
  guard (phase ≤ address)
  let wordStart := phase + 32*((address-phase)/32)
  guard (wordStart < modulus)
  let firstIndex := ((wordStart+modulus-first) % modulus)/32
  let count := length/32
  guard (firstIndex < count)
  let period := modulus/32
  let lastIndex := firstIndex + ((count-1-firstIndex)/period)*period
  return 32*lastIndex+(address-wordStart)

/-- Choose a byte from the newest captured producer that covers it. There
    are no heap lookups, source re-evaluations, or allocations in this query. -/
def Sequence.imageWrite (previous : Sequence) (start : Nat) (words : Bool)
    (value : Sequence) : Sequence :=
  let extent := if words then UInt256.size+31 else start+value.size
  ⟨max previous.size extent,fun address =>
    let offset := if words then wordScatterIndex UInt256.size start value.size address
      else if start ≤ address && address-start < value.size then some (address-start) else none
    match offset with
    | some index => value.at index
    | none => previous.at address⟩

/-- Snapshot names denote dynamic values. Their binding/lifetime is a separate
    obligation of the program analysis; a physical PC alone is not a proof that
    two executions of the same instruction produced equal values. -/
structure Environment where
  words : SSA.Ref → UInt256
  sources : Source → Nat → ByteArray
  saved : Nat → ByteArray
  storage : Nat → UInt256 → UInt256
  regionVersions : RegionRef → ByteArray := fun _ => .empty

def Value.eval (env : Environment) : Value → Option Sequence
  | .empty => some (Sequence.zero 0)
  | .word e => do return Sequence.ofBytes (IR.be32 (← e.eval env.words))
  | .byte e => do return Sequence.ofBytes ⟨#[UInt8.ofNat (← e.eval env.words).toNat]⟩
  | .zero e => do return Sequence.zero (← e.eval env.words).toNat
  | .source kind site off size => do
      let p ← off.eval env.words
      let n ← size.eval env.words
      let data := env.sources kind site
      -- RETURNDATACOPY differs from the other source copies: it checks the
      -- natural end offset even for a zero-length copy. An invalid request
      -- does not denote padded bytes; the concrete instruction fails.
      if kind == .returndata && data.size < p.toNat+n.toNat then none
      else return (Sequence.ofBytes data).slice p.toNat n.toNat
  | .saved site size => do
      return (Sequence.ofBytes (env.saved site)).slice 0 (← size.eval env.words).toNat
  | .region reference size => do
      return (Sequence.ofBytes (env.regionVersions reference)).slice 0 (← size.eval env.words).toNat
  | .returnedPrefix site capacity => do
      let n ← capacity.eval env.words
      let data := env.sources .returndata site
      return (Sequence.ofBytes data).slice 0 (min data.size n.toNat)
  | .storageWords site root count => do
      let key ← root.eval env.words
      let n ← count.eval env.words
      return Sequence.storageWords (env.storage site) key n.toNat
  | .concat a b => do return (← a.eval env).concat (← b.eval env)
  | .slice a off size => do
      return (← a.eval env).slice (← off.eval env.words).toNat (← size.eval env.words).toNat
  | .select e yes no => do
      if (← e.eval env.words).toNat == 0 then no.eval env else yes.eval env
  | .imageWrite previous start words value => do
      let old ← previous.eval env
      let p ← start.eval env.words
      let data ← value.eval env
      guard (!words || data.size % 32 == 0)
      return old.imageWrite p.toNat words data
  | .imageSlice previous start size => do
      let p ← start.eval env.words
      let n ← size.eval env.words
      return (← previous.eval env).slice p.toNat n.toNat

/-- All scalar dependencies, including lengths, remain visible to the reading
    projection so an eliminated memory producer cannot erase their definitions. -/
def Value.exprs : Value → List Expr
  | .empty => []
  | .word e | .byte e | .zero e | .saved _ e | .region _ e | .returnedPrefix _ e => [e]
  | .source _ _ p n | .storageWords _ p n => [p,n]
  | .concat a b => a.exprs ++ b.exprs
  | .slice a p n => a.exprs ++ [p,n]
  | .select e a b => e :: (a.exprs ++ b.exprs)
  | .imageWrite previous p _ value => p :: (previous.exprs ++ value.exprs)
  | .imageSlice previous p n => previous.exprs ++ [p,n]

def Value.savedSites : Value → List Nat
  | .saved pc _ => [pc]
  | .concat a b | .select _ a b => a.savedSites ++ b.savedSites
  | .slice a _ _ => a.savedSites
  | .imageWrite previous _ _ value => previous.savedSites ++ value.savedSites
  | .imageSlice previous _ _ => previous.savedSites
  | _ => []

def Value.sourceSites : Value → List Nat
  | .source _ pc _ _ | .storageWords pc _ _ | .returnedPrefix pc _ => [pc]
  | .concat a b | .select _ a b => a.sourceSites ++ b.sourceSites
  | .slice a _ _ => a.sourceSites
  | .imageWrite previous _ _ value => previous.sourceSites ++ value.sourceSites
  | .imageSlice previous _ _ => previous.sourceSites
  | _ => []

/-- Region parameters are neither source snapshots nor physical captures.
    Keep their dependencies separate through every byte-value constructor. -/
def Value.regionRefs : Value → List RegionRef
  | .region reference _ => [reference]
  | .concat a b | .select _ a b => a.regionRefs ++ b.regionRefs
  | .slice a _ _ => a.regionRefs
  | .imageWrite previous _ _ value => previous.regionRefs ++ value.regionRefs
  | .imageSlice previous _ _ => previous.regionRefs
  | _ => []

def Value.nodes : Value → Nat
  | .concat a b | .select _ a b => 1+a.nodes+b.nodes
  | .slice a _ _ => 1+a.nodes
  | .imageWrite previous _ _ value => 1+previous.nodes+value.nodes
  | .imageSlice previous _ _ => 1+previous.nodes
  | _ => 1

def Value.substitute (bind : SSA.Ref → Option Expr) : Value → Value
  | .empty => .empty
  | .word e => .word (e.substitute bind)
  | .byte e => .byte (e.substitute bind)
  | .zero e => .zero (e.substitute bind)
  | .source k pc p n => .source k pc (p.substitute bind) (n.substitute bind)
  | .saved pc n => .saved pc (n.substitute bind)
  | .region reference n => .region reference (n.substitute bind)
  | .returnedPrefix pc n => .returnedPrefix pc (n.substitute bind)
  | .storageWords pc p n => .storageWords pc (p.substitute bind) (n.substitute bind)
  | .concat a b => .concat (a.substitute bind) (b.substitute bind)
  | .slice a p n => .slice (a.substitute bind) (p.substitute bind) (n.substitute bind)
  | .select e a b => .select (e.substitute bind) (a.substitute bind) (b.substitute bind)
  | .imageWrite previous p words value =>
      .imageWrite (previous.substitute bind) (p.substitute bind) words (value.substitute bind)
  | .imageSlice previous p n => .imageSlice (previous.substitute bind) (p.substitute bind) (n.substitute bind)

def Source.text : Source → String
  | .calldata => "calldata" | .code => "code"
  | .returndata => "returndata" | .externalCode => "external_code"

mutual
/-- Source snapshots are deliberately named. A caller displaying a source must
    bind it at its actual producing checkpoint; `saved` consumes that binding. -/
partial def Value.text (showExpr : Expr → String) : Value → String
  | .empty => "empty"
  | .word e => "be32(" ++ showExpr e ++ ")"
  | .byte e => "byte(" ++ showExpr e ++ ")"
  | .zero n => "zero_bytes(" ++ showExpr n ++ ")"
  | .source .returndata pc p n => "return_data_slice_at(" ++ toString pc ++
      ", offset=" ++ showExpr p ++ ", length=" ++ showExpr n ++ ")"
  | .source k pc p n => k.text ++ "_at(" ++ toString pc ++ ")[" ++
      showExpr p ++ ", length=" ++ showExpr n ++ "]"
  | .saved pc _ => "bytes" ++ toString pc
  | .region reference _ => reference.text
  | .returnedPrefix pc n => "prefix(returndata" ++ toString pc ++ ", " ++ showExpr n ++ ")"
  | .storageWords pc p n => "storage_words_at(" ++ toString pc ++
      ", first_key=" ++ showExpr p ++ ", count=" ++ showExpr n ++ ")"
  | .concat a b => "(" ++ a.text showExpr ++ " ++ " ++ b.text showExpr ++ ")"
  | .slice a p n => "pad_slice(" ++ a.text showExpr ++ ", " ++ showExpr p ++ ", " ++ showExpr n ++ ")"
  | .select e a b => "(" ++ showExpr e ++ " != 0 ? " ++ a.text showExpr ++ " : " ++ b.text showExpr ++ ")"
  | .imageSlice previous p n =>
      let address := "(nat(" ++ showExpr p ++ ") + i)"
      -- Keep a large address formula local to this byte query. Repeating it
      -- in every older write made a single returned byte expand into a long
      -- expression tree. The binding stays inside the selected path/lambda;
      -- it never evaluates captures from an untaken branch.
      let body := if address.length > 32 then
          "(let byteAddress = " ++ address ++ "; " ++ previous.atText showExpr "byteAddress" ++ ")"
        else previous.atText showExpr address
      "bytes_generate(" ++ showExpr n ++ ", i => " ++ body ++ ")"
  | .imageWrite previous p words data =>
      let value := Value.imageWrite previous p words data
      "bytes_generate(max(length(" ++ previous.text showExpr ++ "), " ++
        (if words then "max_uint256 + 32" else "nat(" ++ showExpr p ++ ") + length(" ++ data.text showExpr ++ ")") ++ ")" ++
        ", i => " ++ value.atText showExpr "i" ++ ")"

/-- Render the query as a pure byte comprehension. Captured arrays are the
    only data sources; no `mload`, mutable buffer, or hidden memory oracle is
    introduced by this fallback. Natural address arithmetic is explicit. -/
partial def Value.atText (showExpr : Expr → String) (address : String) : Value → String
  | .empty | .zero _ => "0"
  | .imageWrite previous p words value =>
      let data := value.text showExpr
      let rest := previous.atText showExpr address
      if words then
        "(let j = word_scatter_index(" ++ showExpr p ++ ", length(" ++ data ++ "), " ++ address ++
        "); j != none ? byte_at(" ++ data ++ ", j) : " ++ rest ++ ")"
      else
        let start := showExpr p
        if start.length > 24 then
          "(let byteStart = nat(" ++ start ++ "); let byteOffset = " ++ address ++
          " - byteStart; byteStart <= " ++ address ++ " && byteOffset < length(" ++ data ++
          ") ? byte_at(" ++ data ++ ", byteOffset) : " ++ rest ++ ")"
        else
          let offset := "(" ++ address ++ " - nat(" ++ start ++ "))"
          "(nat(" ++ start ++ ") <= " ++ address ++ " && " ++ offset ++ " < length(" ++ data ++
          ") ? byte_at(" ++ data ++ ", " ++ offset ++ ") : " ++ rest ++ ")"
  | .select condition yes no =>
      "(" ++ showExpr condition ++ " != 0 ? " ++ yes.atText showExpr address ++ " : " ++ no.atText showExpr address ++ ")"
  | value => "byte_at(" ++ value.text showExpr ++ ", " ++ address ++ ")"
end

end Decompiler.MemoryBytes
