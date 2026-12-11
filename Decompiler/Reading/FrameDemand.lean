import Decompiler.SSA
import Std.Data.HashMap
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet
import Std.Data.HashSet.Lemmas

namespace Decompiler.Reading.FrameDemand

open SSA

/-- A tail demand covers every physical slot at or beyond this frontier.
    A smaller frontier subsumes a later request for a deeper slot; it does not
    assert that two visits to the same block have equal incoming values. -/
def covers (frontiers : Std.HashMap Nat Nat) (pc depth : Nat) : Bool :=
  (frontiers[pc]?).any (· ≤ depth)

/-- Beyond the finite explicit prefix, `Stack.peek` reads the original block
    tail. Natural subtraction accounts for a demand beginning inside that
    prefix: the first implicit source then starts at `skipped`. -/
def nextFrontier (stack : Stack) (frontier : Nat) : Nat :=
  stack.skipped + (frontier - stack.words.length)

/-- Only an implicit tail preserves the affine depth path used to recognize
    frame-height drift. An explicit prefix can permute a finite set of named
    slots, so revisiting a deeper slot through that prefix resets ancestry.
    The dependency itself is retained in either case. -/
def tailAncestry (stack : Stack) (pc depth : Nat) (prior : List (Nat × Nat)) :
    List (Nat × Nat) :=
  if depth < stack.words.length then [] else (pc,depth) :: prior

theorem tailAncestry_explicit (stack : Stack) (pc depth : Nat) (prior : List (Nat × Nat))
    (explicitPrefix : depth < stack.words.length) :
    tailAncestry stack pc depth prior = [] := by
  simp only [tailAncestry,explicitPrefix,↓reduceIte]

theorem tailAncestry_implicit (stack : Stack) (pc depth : Nat) (prior : List (Nat × Nat))
    (implicitTail : stack.words.length ≤ depth) :
    tailAncestry stack pc depth prior = (pc,depth) :: prior := by
  simp only [tailAncestry,Nat.not_lt.mpr implicitTail,↓reduceIte]

/-- Independently check the entire retained dependency relation. Every tail
    keeps its explicit possible sources and covers its upstream implicit tail.
    Sources are conservative liveness dependencies, not replacement values or
    an assertion about the number of dynamic evaluations. -/
def check (incoming : Nat → List Stack) (pc frontier : Nat)
    (frontiers : Std.HashMap Nat Nat) (sources : List Ref) : Bool :=
  let members := Std.HashSet.ofList sources
  covers frontiers pc frontier && frontiers.toList.all fun (at_,first) =>
    (incoming at_).all fun stack =>
      (stack.words.drop first).all members.contains &&
        covers frontiers stack.block (nextFrontier stack first)

structure Certificate (incoming : Nat → List Stack) (pc frontier : Nat) where
  frontiers : Std.HashMap Nat Nat
  sources : List Ref
  checked : check incoming pc frontier frontiers sources = true

/-- Close possible source tails without enumerating an unbounded series of
    context-free stack slots. Revisiting a block with a deeper frontier does
    no new work; a shallower frontier invalidates and reprocesses its tail.
    Exhaustion refuses the result. Even a drained queue must pass `check`
    before callers may use the returned sources to justify cleanup. -/
def close (incoming : Nat → List Stack) (pc frontier budget : Nat) :
    Option (Certificate incoming pc frontier) := Id.run do
  let mut pending := [(pc,frontier)]
  let mut frontiers : Std.HashMap Nat Nat := {}
  let mut sources : Std.HashSet Ref := {}
  for _ in [:budget] do
    let (at_,first) :: rest := pending | break
    pending := rest
    if covers frontiers at_ first then continue
    frontiers := frontiers.insert at_ first
    for stack in incoming at_ do
      for source in stack.words.drop first do sources := sources.insert source
      pending := (stack.block,nextFrontier stack first) :: pending
  if !pending.isEmpty then return none
  let retained := sources.toList
  if checked : check incoming pc frontier frontiers retained = true then
    return some ⟨frontiers,retained,checked⟩
  else return none

theorem covers_iff (frontiers : Std.HashMap Nat Nat) (pc depth : Nat) :
    covers frontiers pc depth = true ↔
      ∃ first, frontiers[pc]? = some first ∧ first ≤ depth := by
  cases found : frontiers[pc]? <;> simp [covers,found]

theorem covers_mono {frontiers : Std.HashMap Nat Nat} {pc shallow deep : Nat}
    (covered : covers frontiers pc shallow = true) (order : shallow ≤ deep) :
    covers frontiers pc deep = true := by
  obtain ⟨first,found,within⟩ := (covers_iff _ _ _).mp covered
  exact (covers_iff _ _ _).mpr ⟨first,found,Nat.le_trans within order⟩

theorem Certificate.root {incoming : Nat → List Stack} {pc frontier : Nat}
    (certificate : Certificate incoming pc frontier) :
    covers certificate.frontiers pc frontier = true :=
  (Bool.and_eq_true_iff.mp certificate.checked).1

theorem Certificate.edge {incoming : Nat → List Stack} {root frontier : Nat}
    (certificate : Certificate incoming root frontier) {pc first : Nat}
    (found : certificate.frontiers[pc]? = some first) {stack : Stack}
    (incomingEdge : stack ∈ incoming pc) :
    (∀ source ∈ stack.words.drop first, source ∈ certificate.sources) ∧
      covers certificate.frontiers stack.block (nextFrontier stack first) = true := by
  have closed := (Bool.and_eq_true_iff.mp certificate.checked).2
  have atBlock := List.all_eq_true.mp closed (pc,first)
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found)
  have atEdge := Bool.and_eq_true_iff.mp (List.all_eq_true.mp atBlock stack incomingEdge)
  refine ⟨?_,atEdge.2⟩
  intro source member
  have kept := List.all_eq_true.mp atEdge.1 source member
  simpa only [Std.HashSet.contains_ofList,List.contains_iff_mem] using kept

/-- The concrete source stack operation splits into its finite prefix and
    the implicit tail. This theorem is about the imported actual `Stack.peek`,
    not a separate stack model chosen only for the checker. -/
theorem peek_eq (stack : Stack) (depth : Nat) :
    stack.peek depth = match stack.words[depth]? with
      | some source => source
      | none => .entry stack.block (stack.skipped + (depth - stack.words.length)) := by
  induction depth generalizing stack with
  | zero =>
    cases stack with
    | mk block skipped words => cases words <;> rfl
  | succ depth ih =>
    cases stack with
    | mk block skipped words =>
      cases words with
      | nil => simpa [Stack.peek,Stack.pop,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
          using ih (Stack.mk block (skipped+1) [])
      | cons source rest => simpa [Stack.peek,Stack.pop] using ih (Stack.mk block skipped rest)

/-- Once a source slot lies in the implicit tail, any deeper request stays
    in that same tail and adds exactly the same extra depth upstream. Thus
    positive drift along an implicit-only cycle cannot be a finite explicit
    slot permutation. This uses the actual imported `Stack.peek`. -/
theorem peek_deeper_tail (stack : Stack) (depth extra : Nat)
    (implicitTail : stack.words.length ≤ depth) :
    stack.peek (depth+extra) = .entry stack.block (nextFrontier stack depth+extra) := by
  have missing : stack.words[depth+extra]? = none := List.getElem?_eq_none (by omega)
  rw [peek_eq,missing]
  apply congrArg (Ref.entry stack.block)
  simp only [nextFrontier]
  omega

private theorem explicit_member {stack : Stack} {first depth : Nat} {source : Ref}
    (within : first ≤ depth) (found : stack.words[depth]? = some source) :
    source ∈ stack.words.drop first := by
  apply List.mem_of_getElem? (i := depth-first)
  rw [List.getElem?_drop]
  simpa [Nat.add_sub_of_le within] using found

/-- Every possible source read is either explicitly retained or belongs to
    an already checked upstream tail. The alternative is a dependency cover;
    it never substitutes a union of sources for one concrete stack value. -/
theorem Certificate.peek_covered {incoming : Nat → List Stack} {root frontier : Nat}
    (certificate : Certificate incoming root frontier) {pc depth : Nat}
    (covered : covers certificate.frontiers pc depth = true) {stack : Stack}
    (incomingEdge : stack ∈ incoming pc) :
    stack.peek depth ∈ certificate.sources ∨
      ∃ upstream index, stack.peek depth = .entry upstream index ∧
        covers certificate.frontiers upstream index = true := by
  obtain ⟨first,found,within⟩ := (covers_iff _ _ _).mp covered
  have retained := certificate.edge found incomingEdge
  cases selected : stack.words[depth]? with
  | some source =>
    left
    rw [peek_eq,selected]
    exact retained.1 source (explicit_member within selected)
  | none =>
    right
    refine ⟨stack.block,stack.skipped+(depth-stack.words.length),?_,?_⟩
    · simp only [peek_eq,selected]
    · apply covers_mono retained.2
      simp only [nextFrontier]
      omega

/-- Following only implicit tails is where context-insensitive helper frames
    can grow without bound. The certificate covers every finite such route,
    including relays whose explicit producer is several predecessors away. -/
inductive ImplicitReach (incoming : Nat → List Stack) (root frontier : Nat) : Nat → Nat → Prop
  | initial {depth : Nat} (within : frontier ≤ depth) :
      ImplicitReach incoming root frontier root depth
  | upstream {pc depth : Nat} {stack : Stack}
      (reached : ImplicitReach incoming root frontier pc depth)
      (incomingEdge : stack ∈ incoming pc) (implicitTail : stack.words.length ≤ depth) :
      ImplicitReach incoming root frontier stack.block
        (stack.skipped + (depth-stack.words.length))

theorem Certificate.reachable {incoming : Nat → List Stack} {root frontier pc depth : Nat}
    (certificate : Certificate incoming root frontier)
    (reached : ImplicitReach incoming root frontier pc depth) :
    covers certificate.frontiers pc depth = true := by
  induction reached with
  | initial within => exact covers_mono certificate.root within
  | upstream _ incomingEdge _ ih =>
    obtain ⟨first,found,within⟩ := (covers_iff _ _ _).mp ih
    have next := (certificate.edge found incomingEdge).2
    apply covers_mono next
    simp only [nextFrontier]
    omega

/-- Any finite explicit prefix reached after arbitrarily many implicit
    relays remains live. This includes deeper caller words that were absent
    from the first requested slot but appear on a later dynamic visit. -/
theorem Certificate.retains_source {incoming : Nat → List Stack} {root frontier pc depth : Nat}
    (certificate : Certificate incoming root frontier)
    (reached : ImplicitReach incoming root frontier pc depth) {stack : Stack}
    (incomingEdge : stack ∈ incoming pc) {source : Ref}
    (selected : stack.words[depth]? = some source) : source ∈ certificate.sources := by
  obtain ⟨first,found,within⟩ := (covers_iff _ _ _).mp (certificate.reachable reached)
  exact (certificate.edge found incomingEdge).1 source (explicit_member within selected)

/-- A producer reached through the actual `peek` operation cannot disappear
    behind a source-tail boundary. Explicit entry references are retained too,
    and their ordinary scalar dependencies are closed by the caller. -/
theorem Certificate.retains_word {incoming : Nat → List Stack} {root frontier pc depth producer : Nat}
    (certificate : Certificate incoming root frontier)
    (reached : ImplicitReach incoming root frontier pc depth) {stack : Stack}
    (incomingEdge : stack ∈ incoming pc) (source : stack.peek depth = .word producer) :
    Ref.word producer ∈ certificate.sources := by
  obtain kept | ⟨upstream,index,entry,_⟩ :=
    certificate.peek_covered (certificate.reachable reached) incomingEdge
  · simpa only [source] using kept
  · rw [source] at entry
    contradiction

private def isProducer : Ref → Bool
  | .word _ => true
  | .entry .. => false

private def producerCovered (frontiers : Std.HashMap Nat Nat) (members : Std.HashSet Ref) :
    Ref → Bool
  | source@(.word _) => members.contains source
  | .entry pc depth => covers frontiers pc depth

/-- Check producer liveness separately from a displayed entry interface.
    An explicit entry reference is another covered source visit, not a new
    unconditional parameter demand at every predecessor. Only actual word
    producers may appear in the returned source list. The caller still owns
    the original parameter and its possible missing physical operand. -/
def checkProducers (incoming : Nat → List Stack) (pc frontier : Nat)
    (frontiers : Std.HashMap Nat Nat) (sources : List Ref) : Bool :=
  let members := Std.HashSet.ofList sources
  covers frontiers pc frontier && (sources.all isProducer &&
    frontiers.toList.all fun (at_,first) =>
      (incoming at_).all fun stack =>
        (stack.words.drop first).all (producerCovered frontiers members) &&
          covers frontiers stack.block (nextFrontier stack first))

structure ProducerCertificate (incoming : Nat → List Stack) (pc frontier : Nat) where
  frontiers : Std.HashMap Nat Nat
  sources : List Ref
  checked : checkProducers incoming pc frontier frontiers sources = true

/-- Close both implicit tails and explicit entry relays in the finite
    minimum-frontier domain. A source leaf with no incoming edge supplies no
    producer; it is never replaced by zero or by an invented caller value.
    Refusing an unfinished worklist and checking the result are independent
    of the budget used to discover it. -/
def closeProducers (incoming : Nat → List Stack) (pc frontier budget : Nat) :
    Option (ProducerCertificate incoming pc frontier) := Id.run do
  let mut pending := [(pc,frontier)]
  let mut frontiers : Std.HashMap Nat Nat := {}
  let mut sources : Std.HashSet Ref := {}
  for _ in [:budget] do
    let (at_,first) :: rest := pending | break
    pending := rest
    if covers frontiers at_ first then continue
    frontiers := frontiers.insert at_ first
    for stack in incoming at_ do
      for source in stack.words.drop first do
        match source with
        | .word _ => sources := sources.insert source
        | .entry upstream depth => pending := (upstream,depth) :: pending
      pending := (stack.block,nextFrontier stack first) :: pending
  if !pending.isEmpty then return none
  let retained := sources.toList
  if checked : checkProducers incoming pc frontier frontiers retained = true then
    return some ⟨frontiers,retained,checked⟩
  else return none

theorem ProducerCertificate.root {incoming : Nat → List Stack} {pc frontier : Nat}
    (certificate : ProducerCertificate incoming pc frontier) :
    covers certificate.frontiers pc frontier = true :=
  (Bool.and_eq_true_iff.mp certificate.checked).1

/-- The production result cannot turn an intermediate entry relay into a
    displayed parameter by returning it as a producer-liveness source. -/
theorem ProducerCertificate.only_words {incoming : Nat → List Stack} {pc frontier : Nat}
    (certificate : ProducerCertificate incoming pc frontier) {source : Ref}
    (member : source ∈ certificate.sources) : ∃ producer, source = .word producer := by
  have pureSources := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp certificate.checked).2).1
  have pureSource := List.all_eq_true.mp pureSources source member
  cases source with
  | word producer => exact ⟨producer,rfl⟩
  | entry at_ depth => simp [isProducer] at pureSource

theorem ProducerCertificate.edge {incoming : Nat → List Stack} {root frontier : Nat}
    (certificate : ProducerCertificate incoming root frontier) {pc first : Nat}
    (found : certificate.frontiers[pc]? = some first) {stack : Stack}
    (incomingEdge : stack ∈ incoming pc) :
    (∀ source ∈ stack.words.drop first, match source with
      | .word producer => Ref.word producer ∈ certificate.sources
      | .entry upstream depth => covers certificate.frontiers upstream depth = true) ∧
      covers certificate.frontiers stack.block (nextFrontier stack first) = true := by
  have closed := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp certificate.checked).2).2
  have atBlock := List.all_eq_true.mp closed (pc,first)
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found)
  have atEdge := Bool.and_eq_true_iff.mp (List.all_eq_true.mp atBlock stack incomingEdge)
  refine ⟨?_,atEdge.2⟩
  intro source member
  have kept := List.all_eq_true.mp atEdge.1 source member
  cases source with
  | word producer =>
    simpa only [producerCovered,Std.HashSet.contains_ofList,List.contains_iff_mem] using kept
  | entry upstream depth => exact kept

/-- The actual `Stack.peek` either finds a retained producer or another
    covered entry. This covers explicit permutations as well as the affine
    implicit tail; no equality between different visits is asserted. -/
theorem ProducerCertificate.peek_covered {incoming : Nat → List Stack} {root frontier : Nat}
    (certificate : ProducerCertificate incoming root frontier) {pc depth : Nat}
    (covered : covers certificate.frontiers pc depth = true) {stack : Stack}
    (incomingEdge : stack ∈ incoming pc) :
    match stack.peek depth with
    | .word producer => Ref.word producer ∈ certificate.sources
    | .entry upstream index => covers certificate.frontiers upstream index = true := by
  obtain ⟨first,found,within⟩ := (covers_iff _ _ _).mp covered
  have retained := certificate.edge found incomingEdge
  cases selected : stack.words[depth]? with
  | some source =>
    simp only [peek_eq,selected]
    exact retained.1 source (explicit_member within selected)
  | none =>
    simp only [peek_eq,selected]
    apply covers_mono retained.2
    simp only [nextFrontier]
    omega

/-- Follow actual source references through any number of stack edges.
    `peek = entry` includes both an explicit relayed entry and an implicit
    tail lookup, rather than assuming that every relay is a frame equation. -/
inductive ProducerReach (incoming : Nat → List Stack) (root frontier : Nat) : Nat → Nat → Prop
  | initial {depth : Nat} (within : frontier ≤ depth) :
      ProducerReach incoming root frontier root depth
  | relay {pc depth upstream index : Nat} {stack : Stack}
      (reached : ProducerReach incoming root frontier pc depth)
      (incomingEdge : stack ∈ incoming pc) (source : stack.peek depth = .entry upstream index) :
      ProducerReach incoming root frontier upstream index

theorem ProducerCertificate.reachable {incoming : Nat → List Stack} {root frontier pc depth : Nat}
    (certificate : ProducerCertificate incoming root frontier)
    (reached : ProducerReach incoming root frontier pc depth) :
    covers certificate.frontiers pc depth = true := by
  induction reached with
  | initial within => exact covers_mono certificate.root within
  | relay _ incomingEdge source ih =>
    simpa only [source] using certificate.peek_covered ih incomingEdge

/-- Every real word producer reached after arbitrary explicit-entry and
    implicit-tail relays remains live. This theorem certifies the returned
    producer set, not the feasibility of every path in the supplied graph or
    a value substitution for the caller's original source parameter. -/
theorem ProducerCertificate.retains_word {incoming : Nat → List Stack}
    {root frontier pc depth producer : Nat}
    (certificate : ProducerCertificate incoming root frontier)
    (reached : ProducerReach incoming root frontier pc depth) {stack : Stack}
    (incomingEdge : stack ∈ incoming pc) (source : stack.peek depth = .word producer) :
    Ref.word producer ∈ certificate.sources := by
  simpa only [source] using certificate.peek_covered (certificate.reachable reached) incomingEdge

end Decompiler.Reading.FrameDemand
