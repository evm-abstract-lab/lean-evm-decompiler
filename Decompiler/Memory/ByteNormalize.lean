import Decompiler.Memory.ByteQuery
import Decompiler.Analysis.FixedPoint

namespace Decompiler.MemoryBytes.ByteNormalize

open EvmSemantics

/-- Remove a decision only when evaluating it cannot fail. In particular,
    identical byte alternatives do not justify dropping an unsupported scalar
    operation, or evaluating a byte producer from the unselected alternative. -/
def choose (condition : Expr) (yes no : Value) : Value :=
  if yes == no && ByteQuery.scalarTotal condition then yes else
  match condition with
  | .lit n => if n.toNat == 0 then no else yes
  | _ => .select condition yes no

/-- A zero-length padded slice is empty only when evaluating its source and
    offset cannot fail. In particular, a raw returndata source still owns its
    bounds check even when the requested result contains no bytes.

    An entire padded slice is a value identity. The exact visible length is
    checked; a merely equal upper bound is insufficient. The scalar check keeps
    the original length evaluation from silently disappearing. -/
def slice (value : Value) (offset size : Expr) : Value :=
  if size == numeral 0 && ByteQuery.total value && ByteQuery.scalarTotal offset then .empty
  else if offset == numeral 0 && ByteQuery.width value == some size &&
      ByteQuery.scalarTotal size then value
  else .slice value offset size

def append (left right : Value) : Value :=
  if left == .empty then right else if right == .empty then left else .concat left right

/-- A zero-sized piece contributes no bytes. Partitioning calls this helper
    only after checking that its source value is total, so this does not erase
    an exceptional raw returndata source. -/
def piece (image : Bool) (value : Value) (start size : Nat) : Value :=
  if size == 0 then .empty else
    if image then .imageSlice value (numeral start) (numeral size)
    else slice value (numeral start) (numeral size)

/-- Split a constant query window around one linear write. The untouched
    prefix and suffix query the preceding immutable image; the overlapping
    middle comes directly from the captured producer. Repeated bottom-up
    passes can therefore combine several adjacent writes into byte values.

    This checker uses natural offsets and refuses a query crossing the word
    address modulus, because reifying a suffix start as a word would wrap it.
    Word-run writes also need the independent linear-placement check. Unknown
    positions, partial producers, and an oversized expression retain the exact
    query fallback. No bytes or runtime loop iterations are enumerated. -/
def partition (image : Value) (start size : Expr) : Option Value := do
  let .imageWrite previous position words data := image | none
  let length ← ByteQuery.width data
  guard (ByteQuery.total previous && ByteQuery.total data &&
    ByteQuery.linear position length words data)
  let query ← constant start
  let count ← constant size
  let destination ← constant position
  let width ← constant length
  guard (query+count ≤ UInt256.size)
  let first := max query destination
  let last := min (query+count) (destination+width)
  guard (first < last)
  let result := append (piece true previous query (first-query))
    (append (piece false data (first-destination) (last-first))
      (piece true previous last (query+count-last)))
  guard (result.nodes ≤ 128)
  return result

/-- Two immediately successive writes of exactly the same shape have the
    extent and bytes of the newer write. The old data must be total and its
    whole-word check must hold: an overwritten RETURNDATACOPY can still fail.
    The start may wrap; both writes use the same placement, so no disjointness
    or no-wrap assumption is required. -/
def write (previous : Value) (start : Expr) (words : Bool) (data : Value) : Value :=
  let retained := Value.imageWrite previous start words data
  match previous, ByteQuery.width data with
  | .imageWrite earlier oldStart oldWords oldData, some size =>
    if oldStart == start && oldWords == words &&
        ByteQuery.width oldData == some size && ByteQuery.scalarTotal size &&
        ByteQuery.total oldData && (!words || ByteQuery.wordSized oldData) then
      .imageWrite earlier start words data
    else retained
  | _,_ => retained

/-- Query simplification is local to the requested window. Pruning may change
    the unused extent of a whole image, so it is never applied to a bare image.
    Pushing a query through a choice exposes branch-local direct hits; a later
    normalization pass can then merge alternatives that resolve to one value. -/
def queryShape (image : Value) (start size : Expr) : Value :=
  match image with
  | .select condition yes no =>
    choose condition (.imageSlice yes start size) (.imageSlice no start size)
  | .imageWrite previous position false data =>
    if position == start && ByteQuery.width data == some size &&
        ByteQuery.total previous && ByteQuery.scalarTotal start &&
        ByteQuery.scalarTotal size then data
    else .imageSlice image start size
  | _ => .imageSlice image start size

def query (image : Value) (start size : Expr) : Value :=
  let image := ByteQuery.prune image start size
  (partition image start size).getD (queryShape image start size)

/-- One bottom-up pass over immutable byte expressions. Newly exposed query
    branches are processed by later passes. Iteration is charged by structural
    rewrites, never by runtime bytes or loop trips. -/
def pass : Value → Value
  | .concat left right =>
    append (pass left) (pass right)
  | .slice value offset size => slice (pass value) offset size
  | .select condition yes no => choose condition (pass yes) (pass no)
  | .imageWrite previous start words data => write (pass previous) start words (pass data)
  | .imageSlice image start size => query (pass image) start size
  | value => value

abbrev NormalizationReport := Analysis.FixedPoint.Result Value

/-- An explicit bounded allowance, not a theorem that every rewrite sequence
    converges within this many steps. Stable inputs stop after one pass. -/
def normalizationFuel (value : Value) : Nat := min 127 value.nodes + 1

def normalizeWithFuel (fuel : Nat) (value : Value) : NormalizationReport :=
  Analysis.FixedPoint.iterate pass fuel value

def normalizeReport (value : Value) : NormalizationReport :=
  normalizeWithFuel (normalizationFuel value) value

/-- The legacy value-only entry admits a checked fixed point or keeps the
    original exact value. Callers needing precision diagnostics use the report;
    fuel exhaustion is never silently described as completed normalization. -/
def normalize (value : Value) : Value := (normalizeReport value).accepted value

theorem normalizeReport_fixed (value : Value) (stable : (normalizeReport value).stable = true) :
    pass (normalizeReport value).candidate = (normalizeReport value).candidate :=
  Analysis.FixedPoint.stable_fixed pass (normalizationFuel value) value stable

theorem normalize_fixed_or_original (value : Value) :
    pass (normalize value) = normalize value ∨ normalize value = value :=
  Analysis.FixedPoint.accepted_fixed_or_original pass (normalizationFuel value) value

/-- An incomplete attempt is idempotent because it keeps its original input;
    the separate `stable` report remains necessary to claim a fixed point. -/
theorem normalize_idempotent (value : Value) : normalize (normalize value) = normalize value :=
  Analysis.FixedPoint.accepted_idempotent pass normalizationFuel
    (fun _ => Nat.zero_lt_succ _) value

/-- Decompose a symbolic pointer into a shared base and a constant natural
    offset. Unlike a modular subtraction, a successful decomposition may only
    cross additions whose non-wrapping bound is known on this exact path. -/
def additiveUnder (facts : List Fact) : Expr → Expr × Nat
  | .binary 1 a (.lit n) =>
      if (boundsWith facts a).hi+n.toNat < UInt256.size then
        let (base,k) := additiveUnder facts a
        (base,k+n.toNat)
      else (.binary 1 a (.lit n),0)
  | .binary 1 (.lit n) a =>
      if (boundsWith facts a).hi+n.toNat < UInt256.size then
        let (base,k) := additiveUnder facts a
        (base,k+n.toNat)
      else (.binary 1 (.lit n) a,0)
  | e => (e,0)

def distanceUnder (facts : List Fact) (start point : Expr) : Option Nat := do
  if let some known := distance start point then return known
  let (a,x) := additiveUnder facts start
  let (b,y) := additiveUnder facts point
  guard (a == b && x ≤ y)
  return y-x

/-- Refined bounds may justify a slice, but equal independently computed
    ranges never identify two byte producers or sampled scalar definitions. -/
def withinUnder (facts : List Fact) (offset : Nat) (size total : Expr) : Bool :=
  within offset size total || offset+(boundsWith facts size).hi ≤ (boundsWith facts total).lo

def linearUnder (facts : List Fact) (start size : Expr) (words : Bool) (data : Value) : Bool :=
  !words || (ByteQuery.wordSized data &&
    (boundsWith facts start).hi+(boundsWith facts size).hi ≤ UInt256.size)

def disjointUnder (facts : List Fact) (position length start size : Expr) : Bool :=
  (distanceUnder facts position start).any (fun offset => (boundsWith facts length).hi ≤ offset) ||
    (distanceUnder facts start position).any (fun offset => (boundsWith facts size).hi ≤ offset)

/-- Reify a natural pointer advance only when the word-valued expression
    denotes that same address. In particular, a suffix beyond 2^256 does not
    silently become a query at address zero. -/
def advanceUnder (facts : List Fact) (start : Expr) (count : Nat) : Option Expr := do
  guard ((boundsWith facts start).hi+count < UInt256.size)
  return Expr.foldBinary 1 start (numeral count)

def remainder (size : Expr) (offset : Nat) : Expr :=
  if offset == 0 then size else
  match size with
  | .binary 1 a (.lit n) | .binary 1 (.lit n) a =>
      if n.toNat == offset then a else Expr.foldBinary 3 size (numeral offset)
  | _ => Expr.foldBinary 3 size (numeral offset)

/-- Resolve a query against one linear latest write. The three accepted
    shapes are whole coverage, a covered suffix, and a fixed-width covered
    prefix. Prefix/suffix recursion is represented as another immutable query,
    allowing later passes to assemble adjacent fields into concatenations.

    The width and query length may remain symbolic. All discarded producers
    are checked total, so this rule cannot hide a failed RETURNDATACOPY or an
    invalid word-scatter shape. All relative offsets are natural distances.
    This does not assume an ABI, storage layout, small string, or gas bound. -/
def coveredUnder (facts : List Fact) (position length : Expr) (data : Value)
    (start size : Expr) : Option Value := do
  let offset ← distanceUnder facts position start
  guard (withinUnder facts offset size length)
  return slice data (numeral offset) size

def suffixUnder (facts : List Fact) (previous : Value) (position length : Expr)
    (data : Value) (start size : Expr) : Option Value := do
  let offset ← distanceUnder facts start position
  let rest := remainder size offset
  guard (offset < UInt256.size && offset ≤ (boundsWith facts size).lo &&
    withinUnder facts 0 rest length)
  return append (.imageSlice previous start (numeral offset))
    (slice data (numeral 0) rest)

def prefixUnder (facts : List Fact) (previous : Value) (position length : Expr)
    (data : Value) (start size : Expr) : Option Value := do
  let offset ← distanceUnder facts position start
  let width ← constant length
  guard (offset < width)
  let count := width-offset
  guard (count ≤ (boundsWith facts size).lo)
  let next ← advanceUnder facts start count
  return append (slice data (numeral offset) (numeral count))
    (.imageSlice previous next (remainder size count))

def skippedUnder (facts : List Fact) (previous : Value) (position length start size : Expr) : Option Value := do
  guard (disjointUnder facts position length start size)
  return .imageSlice previous start size

def windowUnder (facts : List Fact) (image : Value) (start size : Expr) : Option Value := do
  let .imageWrite previous position words data := image | none
  let length ← ByteQuery.width data
  guard (ByteQuery.total previous && ByteQuery.total data &&
    ByteQuery.scalarTotal position && ByteQuery.scalarTotal start &&
    ByteQuery.scalarTotal size && ByteQuery.scalarTotal length &&
    linearUnder facts position length words data)
  skippedUnder facts previous position length start size <|>
    coveredUnder facts position length data start size <|>
    suffixUnder facts previous position length data start size <|>
    prefixUnder facts previous position length data start size

def queryUnder (facts : List Fact) (image : Value) (start size : Expr) : Value :=
  if size == numeral 0 && ByteQuery.total image && ByteQuery.scalarTotal start then .empty
  else (windowUnder facts image start size).getD (query image start size)

/-- Path-local normalization keeps the original unconditioned normalizer as
    its fallback. Branch facts are supplied by the caller at the consumer;
    they are never installed globally on captures shared by other paths. -/
def passUnder (facts : List Fact) : Value → Value
  | .concat left right => append (passUnder facts left) (passUnder facts right)
  | .slice value offset size => slice (passUnder facts value) offset size
  | .select condition yes no => choose condition (passUnder facts yes) (passUnder facts no)
  | .imageWrite previous start words data =>
      write (passUnder facts previous) start words (passUnder facts data)
  | .imageSlice image start size => queryUnder facts (passUnder facts image) start size
  | value => value

def normalizeUnderWithFuel (facts : List Fact) (fuel : Nat) (value : Value) : NormalizationReport :=
  Analysis.FixedPoint.iterate (passUnder facts) fuel value

def normalizeUnderReport (facts : List Fact) (value : Value) : NormalizationReport :=
  normalizeUnderWithFuel facts (normalizationFuel value) value

def normalizeUnder (facts : List Fact) (value : Value) : Value :=
  (normalizeUnderReport facts value).accepted value

theorem normalizeUnderReport_fixed (facts : List Fact) (value : Value)
    (stable : (normalizeUnderReport facts value).stable = true) :
    passUnder facts (normalizeUnderReport facts value).candidate =
      (normalizeUnderReport facts value).candidate :=
  Analysis.FixedPoint.stable_fixed (passUnder facts) (normalizationFuel value) value stable

theorem normalizeUnder_fixed_or_original (facts : List Fact) (value : Value) :
    passUnder facts (normalizeUnder facts value) = normalizeUnder facts value ∨
      normalizeUnder facts value = value :=
  Analysis.FixedPoint.accepted_fixed_or_original (passUnder facts) (normalizationFuel value) value

theorem normalizeUnder_idempotent (facts : List Fact) (value : Value) :
    normalizeUnder facts (normalizeUnder facts value) = normalizeUnder facts value :=
  Analysis.FixedPoint.accepted_idempotent (passUnder facts) normalizationFuel
    (fun _ => Nat.zero_lt_succ _) value

end Decompiler.MemoryBytes.ByteNormalize
