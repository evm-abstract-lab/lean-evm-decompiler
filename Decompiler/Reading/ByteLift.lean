import Decompiler.Memory.ByteQueryFacts

namespace Decompiler.Reading.ByteLift

open EvmSemantics MemoryBytes

/-- One immutable byte producer, placed at its original destination. `words`
    means that *word starts* wrap modulo 2^256. Bytes within an individual
    word use natural addresses, including bytes above 2^256. A linear block
    has no implicit wrapping at all. The value is a captured producer, never
    a request to execute its SLOAD/CALL source again. -/
structure Block where
  start : Expr
  words : Bool
  data : Value
  deriving Repr, DecidableEq, Inhabited

def Block.write (block : Block) (previous : Value) : Value :=
  .imageWrite previous block.start block.words block.data

/-- A finite oldest-to-newest list of exact immutable placements. This is a
    fallback with the same semantics as the source value, not an unbounded
    per-byte interpreter printed into every consumer. -/
structure Window where
  background : Value
  blocks : List Block
  start : Expr
  size : Expr
  deriving Repr, DecidableEq, Inhabited

def Window.image (window : Window) : Value :=
  window.blocks.foldl (fun previous block => block.write previous) window.background

def Window.source (window : Window) : Value :=
  .imageSlice window.image window.start window.size

private def collect : Value → Value × List Block
  | .imageWrite previous start words data =>
    let (background,blocks) := collect previous
    (background,blocks ++ [⟨start,words,data⟩])
  | background => (background,[])

/-- Lower only a real bounded image query. Choices outside it remain lazy in
    the surrounding reader. A choice inside its background remains an exact
    background value; it is never speculatively evaluated by this pass. -/
def lower? : Value → Option Window
  | .imageSlice previous start size =>
    let (background,blocks) := collect previous
    some ⟨background,blocks,start,size⟩
  | _ => none

private theorem collect_restore (value : Value) :
    (collect value).2.foldl (fun previous block => block.write previous) (collect value).1 = value := by
  induction value <;> try rfl
  case imageWrite previous start words data ih _ =>
    simpa only [collect,List.foldl_append,List.foldl_cons,List.foldl_nil,Block.write] using
      congrArg (fun old => Value.imageWrite old start words data) ih

/-- The compact finite-block fallback reconstructs the exact original value.
    This includes evaluation failure, word-start wrapping, and above-modulus
    bytes; it is not an observationally weakened memory abstraction. -/
theorem lower_source {value : Value} {window : Window} (lowered : lower? value = some window) :
    window.source = value := by
  cases value <;> simp only [lower?] at lowered <;> try contradiction
  case imageSlice previous start size =>
    cases lowered
    simp only [Window.source,Window.image]
    rw [collect_restore]

def Window.fallback (window : Window) (env : Environment) : Option Sequence :=
  window.source.eval env

/-- A candidate keeps a suffix of the actual writes. Ordinarily consecutive
    blocks must be adjacent. `clipTail` permits the last block to replace a
    suffix of the preceding block, ending at exactly the same natural byte.
    This covers the common full-word loop plus final masked-word pattern.
    It is not specific to ABI, storage encodings, or a contract identity. -/
structure Candidate where
  skip : Nat
  clipTail : Bool := false
  /-- Reuse one earlier fully covering producer when all newer placements
      miss the query. This is independent of the contiguous-suffix case. -/
  preserve : Bool := false
  deriving Repr, DecidableEq, Inhabited

def concat : List Value → Value
  | [] => .empty
  | [value] => value
  | value :: rest => .concat value (concat rest)

def parts (clipTail : Bool) : List Block → List Value
  | [] => []
  | [block] => [block.data]
  | [previous,last] =>
    if clipTail then
      [.slice previous.data (numeral 0) (.binary 3 last.start previous.start),last.data]
    else [previous.data,last.data]
  | block :: rest => block.data :: parts clipTail rest

/-- The successful expression consists only of captured byte values,
    concatenation, and at most one bounded prefix. It contains no image query
    and performs no new state sampling. -/
def Candidate.fast (candidate : Candidate) (window : Window) : Value :=
  if candidate.preserve then
    match window.blocks[candidate.skip]? with
    | none => .empty
    | some block =>
      if window.start == block.start && ByteQuery.width block.data == some window.size then block.data
      else .slice block.data (.binary 3 window.start block.start) window.size
  else concat (parts candidate.clipTail (window.blocks.drop candidate.skip))

private def knownAdjacent (left right : Block) : Bool :=
  match ByteQuery.width left.data with
  | none => false
  | some size =>
    (constant size).any (fun width => distance left.start right.start == some width) ||
      normalize (add left.start size) == normalize right.start

/-- Shape selection bounds the number of printed guards. It is only a
    precision heuristic: every chosen candidate still runs the complete
    natural-address guard. The last replacement may have a dynamic offset. -/
private def shape (clipTail : Bool) : List Block → Bool
  | [] => false
  | [_] => !clipTail
  | [left,right] => clipTail || knownAdjacent left right
  | left :: right :: rest => knownAdjacent left right && shape clipTail (right :: rest)

private def modularBase : Expr → Expr × Nat
  | .lit n => (numeral 0,n.toNat)
  | .binary 1 value (.lit offset) | .binary 1 (.lit offset) value =>
    let (base,old) := modularBase value
    (base,(old+offset.toNat)%UInt256.size)
  | value => (value,0)

private def modularGap (left right : Expr) : Option Nat :=
  let (a,x) := modularBase left
  let (b,y) := modularBase right
  if a == b then some ((y+UInt256.size-x)%UInt256.size) else none

/-- Avoid selecting an old covering producer whose preservation guard must
    fail. Modular gaps are interpreted under that candidate's non-wrapping
    requirements. For a word run only its first word supplies an overlap
    witness; the full wrapped span is never treated as an ordinary interval.
    This selection heuristic authorizes no rewrite on its own. -/
private def certainlyOverlaps (window : Window) (block : Block) : Bool :=
  match ByteQuery.width block.data with
  | none => false
  | some size =>
    let width := if block.words then min 32 (bounds size).lo else (bounds size).lo
    let count := (bounds window.size).lo
    width > 0 && count > 0 &&
      ((modularGap window.start block.start).any (· < count) ||
        (modularGap block.start window.start).any (· < width))

/-- Prefer the fields belonging to the *last* payload run, not a preceding
    source buffer that happens to end exactly where those fields begin. A
    structural match with the query start takes precedence. This is a
    candidate-selection heuristic only; the complete guard still decides
    whether the requested bytes really are this concatenation. -/
private def bestShape (window : Window) (clipTail : Bool) : Option Nat := do
  let choices := (List.range window.blocks.length).filter (fun skip => shape clipTail (window.blocks.drop skip))
  if let some exact := choices.find? (fun skip => (window.blocks[skip]?).any (·.start == window.start)) then
    return exact
  let wrapped := (List.range window.blocks.length).filter (fun index => (window.blocks[index]?).any (·.words))
  if let some lastRun := wrapped.getLast? then
    if let some fields := choices.find? (fun skip => skip < lastRun &&
        (window.blocks[skip]?).any (fun block => !block.words) &&
        !((window.blocks.drop skip).take (lastRun-skip)).any (·.words)) then
      return fields
  choices.head?

/-- Removing an overwritten prefix must not erase an earlier failed copy or
    an unsupported scalar. `total` is deliberately checked on the *whole*
    original query, before any candidate drops part of its history. -/
def Window.candidates (window : Window) : List Candidate :=
  if !ByteQuery.total window.source then [] else
  let preserved := (List.range window.blocks.length).reverse.find? fun index =>
    (window.blocks[index]?).any fun block =>
      (ByteQuery.width block.data).any (fun size => ByteQuery.covers block.start size window.start window.size) &&
        !(window.blocks.drop (index+1)).any (certainlyOverlaps window)
  if let some index := preserved then [{skip := index, preserve := true}] else
  let ordinary := bestShape window false
  let clipped := bestShape window true
  match ordinary,clipped with
  | some first,some last =>
    let exactFirst := (window.blocks[first]?).any (·.start == window.start)
    let exactLast := (window.blocks[last]?).any (·.start == window.start)
    if exactFirst || (!exactLast && first ≤ last) then [{skip := first}]
    else [{skip := last,clipTail := true}]
  | some first,none => [{skip := first}]
  | none,some last => [{skip := last,clipTail := true}]
  | none,none => []

/-- Guard terms deliberately use natural arithmetic. Turning them back into
    256-bit additions would make the very overflow test that protects the
    successful representation ineffective. -/
inductive Natural where
  | word (value : Expr)
  | length (value : Value)
  | literal (value : Nat)
  | add (left right : Natural)
  | sub (left right : Natural)
  deriving Repr, DecidableEq, Inhabited

inductive Test where
  | equal (left right : Natural)
  | atMost (left right : Natural)
  | wordAligned (length : Natural)
  | separate (leftStart leftEnd rightStart rightEnd : Natural)
  deriving Repr, DecidableEq, Inhabited

/-- Exact dependencies of a natural guard term. Lengths retain their captured
    producer dependencies; they are not replaced by an unrelated scalar with
    the same interval. The reading projection consumes this list after layout
    recovery, rather than guessing dependencies from formatted text. -/
def Natural.exprs : Natural → List Expr
  | .word value => [value]
  | .length value => value.exprs
  | .literal _ => []
  | .add left right | .sub left right => left.exprs ++ right.exprs

def Test.exprs : Test → List Expr
  | .equal left right | .atMost left right => left.exprs ++ right.exprs
  | .wordAligned size => size.exprs
  | .separate a b c d => a.exprs ++ b.exprs ++ c.exprs ++ d.exprs

def Natural.values : Natural → List Value
  | .word _ | .literal _ => []
  | .length value => [value]
  | .add left right | .sub left right => left.values ++ right.values

/-- Scalar operands evaluated strictly by a guard. Unlike `exprs`, this does
    not descend into byte selections: their arms remain lazy value operands. -/
def Natural.words : Natural → List Expr
  | .word value => [value]
  | .length _ | .literal _ => []
  | .add left right | .sub left right => left.words ++ right.words

def Test.values : Test → List Value
  | .equal left right | .atMost left right => left.values ++ right.values
  | .wordAligned size => size.values
  | .separate a b c d => a.values ++ b.values ++ c.values ++ d.values

def Test.words : Test → List Expr
  | .equal left right | .atMost left right => left.words ++ right.words
  | .wordAligned size => size.words
  | .separate a b c d => a.words ++ b.words ++ c.words ++ d.words

def beginTerm (block : Block) : Natural := .word block.start
def endTerm (block : Block) : Natural := .add (.word block.start) (.length block.data)

def adjacencyTests (clipTail : Bool) : List Block → List Test
  | [] | [_] => []
  | [left,right] =>
    if clipTail then [.atMost (beginTerm left) (beginTerm right),
      .atMost (beginTerm right) (endTerm left),.equal (endTerm right) (endTerm left)]
    else [.equal (endTerm left) (beginTerm right)]
  | left :: right :: rest => .equal (endTerm left) (beginTerm right) :: adjacencyTests clipTail (right :: rest)

/-- Every semantic check appears explicitly in this finite guard list, shared
    by the executable checker and the renderer. There is no opaque
    `abi_layout_is_valid` predicate with an unstated meaning. -/
def Candidate.tests (candidate : Candidate) (window : Window) : List Test := Id.run do
  let blocks := window.blocks.drop candidate.skip
  let some first := blocks.head? | return [.equal (.literal 0) (.literal 1)]
  let some last := blocks.getLast? | return [.equal (.literal 0) (.literal 1)]
  let placement := blocks.flatMap fun block =>
    [.atMost (endTerm block) (.literal UInt256.size)] ++
      (if block.words then [.wordAligned (.length block.data)] else [])
  if candidate.preserve then
    let queryStart := Natural.word window.start
    let queryEnd := Natural.add queryStart (.word window.size)
    let disjoint := blocks.drop 1 |>.map fun block =>
      Test.separate (beginTerm block) (endTerm block) queryStart queryEnd
    return placement ++ [.atMost (beginTerm first) queryStart,.atMost queryEnd (endTerm first)] ++ disjoint
  return placement ++ adjacencyTests candidate.clipTail blocks ++
    [.equal (.word window.start) (beginTerm first),.atMost (beginTerm first) (endTerm last),
      .equal (.word window.size) (.sub (endTerm last) (beginTerm first))]

def Natural.eval (env : Environment) : Natural → Option Nat
  | .word value => return (← value.eval env.words).toNat
  | .length value => return (← value.eval env).size
  | .literal value => some value
  | .add left right => return (← left.eval env)+(← right.eval env)
  | .sub left right => return (← left.eval env)-(← right.eval env)

def Test.eval (env : Environment) : Test → Bool
  | .equal left right => ((do return (← left.eval env) == (← right.eval env) : Option Bool)).getD false
  | .atMost left right => ((do return (← left.eval env) ≤ (← right.eval env) : Option Bool)).getD false
  | .wordAligned length => ((do return (← length.eval env)%32 == 0 : Option Bool)).getD false
  | .separate a b c d => ((do
      let p ← a.eval env
      let endP ← b.eval env
      let q ← c.eval env
      let endQ ← d.eval env
      return endP ≤ q || endQ ≤ p : Option Bool)).getD false

def Natural.text (word : Expr → String) (value : Value → String) : Natural → String
  | .word expression => "nat(" ++ word expression ++ ")"
  | .length bytes => "length(" ++ value bytes ++ ")"
  | .literal n => if n == UInt256.size then "2^256" else toString n
  | .add left right => "(" ++ left.text word value ++ " + " ++ right.text word value ++ ")"
  | .sub left right => "(" ++ left.text word value ++ " - " ++ right.text word value ++ ")"

def Test.text (word : Expr → String) (value : Value → String) : Test → String
  | .equal left right => left.text word value ++ " == " ++ right.text word value
  | .atMost left right => left.text word value ++ " <= " ++ right.text word value
  | .wordAligned length => length.text word value ++ " % 32 == 0"
  | .separate a b c d => "(" ++ b.text word value ++ " <= " ++ c.text word value ++ " || " ++
      d.text word value ++ " <= " ++ a.text word value ++ ")"

structure EvaluatedBlock where
  start : Nat
  words : Bool
  data : Sequence

def Block.evaluate (env : Environment) (block : Block) : Option EvaluatedBlock := do
  let start ← block.start.eval env.words
  let data ← block.data.eval env
  guard (!block.words || data.size%32 == 0)
  return ⟨start.toNat,block.words,data⟩

/-- These are runtime checks on natural addresses, not bounds assumed about
    an ABI or available gas. An arbitrarily large length simply fails the
    fast-path guard and takes the exact fallback. -/
def EvaluatedBlock.fits (block : EvaluatedBlock) : Bool :=
  block.start+block.data.size ≤ UInt256.size

def EvaluatedBlock.end_ (block : EvaluatedBlock) : Nat := block.start+block.data.size

def adjacent (clipTail : Bool) : List EvaluatedBlock → Bool
  | [] | [_] => true
  | [previous,last] =>
    if clipTail then
      previous.start ≤ last.start && last.start ≤ previous.end_ && last.end_ == previous.end_
    else previous.end_ == last.start
  | first :: second :: rest => first.end_ == second.start && adjacent clipTail (second :: rest)

def Candidate.check (candidate : Candidate) (window : Window) (env : Environment) : Bool :=
  ByteQuery.total window.source && (candidate.tests window).all (Test.eval env)

/-- Evaluation of a selected candidate is explicit. This function is useful
    for independent executable oracles and does not change the executable
    HIR or the EVM gas/exception checkpoints. -/
def Window.evaluate (window : Window) (env : Environment) : Option Sequence :=
  match window.candidates.find? (fun candidate => candidate.check window env) with
  | some candidate => (candidate.fast window).eval env
  | none => window.fallback env

/-- A checked word run has exactly the ordinary linear interval selection.
    This lemma is the reason the guard includes the full end bound rather
    than merely requiring the start to be a UInt256. -/
theorem linear_checked (previous data : Sequence) (start address : Nat) (words : Bool)
    (aligned : words = true → data.size%32 = 0)
    (fits : start+data.size ≤ UInt256.size) :
    (previous.imageWrite start words data).at address =
      if start ≤ address ∧ address-start < data.size then data.at (address-start)
      else previous.at address := by
  rw [ByteQuery.imageWrite_at]
  cases words with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [ByteQuery.scatter_linear UInt256.size start data.size address
      (by decide) (by decide) (aligned rfl) fits]
    by_cases hit : start ≤ address ∧ address-start < data.size <;> simp [hit]

/-- Extending an already covered prefix by an adjacent checked block creates
    a concatenation, irrespective of the older bytes outside the prefix.
    Applying this invariant repeatedly justifies arbitrary header counts;
    it is not restricted to the two words used by a dynamic ABI value. -/
theorem append_covered (memory prefixBytes next : Sequence) (base : Nat) (words : Bool)
    (covered : ∀ i, i < prefixBytes.size → memory.at (base+i) = prefixBytes.at i)
    (aligned : words = true → next.size%32 = 0)
    (fits : base+prefixBytes.size+next.size ≤ UInt256.size) :
    ((memory.imageWrite (base+prefixBytes.size) words next).slice base
      (prefixBytes.size+next.size)).Equivalent (prefixBytes.concat next) := by
  constructor
  · rfl
  · intro i
    by_cases inside : i < prefixBytes.size+next.size
    · rw [Sequence.slice_at inside,linear_checked memory next (base+prefixBytes.size) (base+i) words aligned fits]
      by_cases beforeNext : i < prefixBytes.size
      · have misses : ¬(base+prefixBytes.size ≤ base+i ∧ base+i-(base+prefixBytes.size) < next.size) := by omega
        rw [ite_eq_right misses,covered i beforeNext,Sequence.concat_left beforeNext]
      · have hits : base+prefixBytes.size ≤ base+i ∧ base+i-(base+prefixBytes.size) < next.size := by omega
        rw [ite_eq_left hits,Sequence.concat_right (by omega) inside]
        congr 1
        omega
    · simp [Sequence.slice,Sequence.concat,Sequence.at,inside]

/-- Each later placement admitted by the preservation guard leaves every
    byte of the earlier query untouched. Repeating this lemma over the finite
    suffix justifies reusing a captured word such as an allocation pointer,
    without assuming that large copy loops can never alias it. -/
theorem preserve_checked (memory data : Sequence) (start query size : Nat) (words : Bool)
    (aligned : words = true → data.size%32 = 0)
    (fits : start+data.size ≤ UInt256.size)
    (separate : start+data.size ≤ query ∨ query+size ≤ start) :
    ((memory.imageWrite start words data).slice query size).Equivalent (memory.slice query size) := by
  constructor
  · rfl
  · intro i
    by_cases inside : i < size
    · rw [Sequence.slice_at inside,Sequence.slice_at inside,
        linear_checked memory data start (query+i) words aligned fits]
      have misses : ¬(start ≤ query+i ∧ query+i-start < data.size) := by omega
      rw [ite_eq_right misses]
    · simp [Sequence.slice,Sequence.at,inside]

/-- A covered query is an exact prefix/slice of the original data producer.
    Together with preserve_checked this is the semantic rule used by the
    preserved-window fast path, including unaligned smaller queries. -/
theorem covering_checked (memory data : Sequence) (start query size : Nat) (words : Bool)
    (aligned : words = true → data.size%32 = 0)
    (fits : start+data.size ≤ UInt256.size)
    (begins : start ≤ query) (ends : query+size ≤ start+data.size) :
    ((memory.imageWrite start words data).slice query size).Equivalent (data.slice (query-start) size) := by
  constructor
  · rfl
  · intro i
    by_cases inside : i < size
    · rw [Sequence.slice_at inside,Sequence.slice_at inside,
        linear_checked memory data start (query+i) words aligned fits]
      have hits : start ≤ query+i ∧ query+i-start < data.size := by omega
      rw [ite_eq_left hits]
      congr 1
      omega
    · simp [Sequence.slice,Sequence.at,inside]

/-- The last-word overwrite used by `clipTail` is a prefix followed by the
    replacement word. No assertion about canonical padding is needed: the
    exact replacement bytes remain visible in the successful expression. -/
theorem tail_prefix (previous data tail : Sequence) (base offset : Nat)
    (_within : offset ≤ data.size) (ends : offset+tail.size = data.size) :
    (((previous.imageWrite base false data).imageWrite (base+offset) false tail).slice base data.size).Equivalent
      ((data.slice 0 offset).concat tail) := by
  constructor
  · simp only [Sequence.slice,Sequence.concat]
    omega
  · intro i
    by_cases inside : i < data.size
    · rw [Sequence.slice_at inside,ByteQuery.imageWrite_at,ByteQuery.imageWrite_at]
      simp only [Bool.false_eq_true,↓reduceIte]
      by_cases beforeTail : i < offset
      · have inData : base ≤ base+i ∧ base+i-base < data.size := by omega
        have outsideTail : ¬(base+offset ≤ base+i ∧ base+i-(base+offset) < tail.size) := by omega
        rw [ite_eq_right outsideTail,ite_eq_left inData,Sequence.concat_left (by simpa [Sequence.slice] using beforeTail),
          Sequence.slice_at beforeTail]
        congr 1
        omega
      · have inTail : base+offset ≤ base+i ∧ base+i-(base+offset) < tail.size := by omega
        rw [ite_eq_left inTail,Sequence.concat_right (by simpa [Sequence.slice] using (show offset ≤ i by omega))
          (by simpa [Sequence.slice] using (show i < offset+tail.size by omega))]
        congr 1
        simp only [Sequence.slice]
        omega
    · have outside : ¬i < offset+tail.size := by omega
      simp [Sequence.slice,Sequence.concat,Sequence.at,inside,outside]

end Decompiler.Reading.ByteLift
