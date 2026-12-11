import Std.Data.HashSet
import Std.Data.HashSet.Lemmas

namespace Decompiler.Reading.SnapshotScope

/-- A missing successor description is unresolved control flow, not a halt.
    The existing frontend supplies this function from its source rows and
    checked jump targets; this module does not construct another CFG. -/
abbrev Next := Nat → Option (List Nat)

/-- A new visit to the producer refreshes its snapshot equation. The current
    consumer reads the old equation before its own instruction executes. -/
def boundary (producer consumer site : Nat) : Bool :=
  site == producer || site == consumer

def covered (producer consumer : Nat) (visited : Std.HashSet Nat) (site : Nat) : Bool :=
  boundary producer consumer site || visited.contains site

/-- Independently validate the explored relation, in the same style as
    `Reading.Finalize` and `Reading.FrameDemand`. Merely draining a worklist
    is not a coverage proof: both initial and transitive successors must be
    covered, and every visited definition must be absent from the dependency
    set. Unknown successors cannot pass this check. -/
def closed (next : Next) (producer consumer : Nat) (dependencies : List Nat)
    (visited : Std.HashSet Nat) : Bool :=
  (next producer).any (fun initial => initial.all (covered producer consumer visited)) &&
    visited.toList.all (fun site => !dependencies.contains site &&
      (next site).any (fun successors => successors.all (covered producer consumer visited)))

structure Certificate (next : Next) (producer consumer : Nat) (dependencies : List Nat) where
  visited : Std.HashSet Nat
  checked : closed next producer consumer dependencies visited = true

/-- The production traversal is bounded, keeps an explicit visited set, and
    stops only at the consumer or a fresh producer visit. Exhaustion and
    unresolved control flow return no certificate. Its independent final
    check also rejects any accidentally omitted successor or pending node. -/
def close (next : Next) (producer consumer : Nat) (dependencies : List Nat)
    (budget : Nat) : Option (Certificate next producer consumer dependencies) := Id.run do
  let some initial := next producer | return none
  let mut todo := initial
  let mut visited : Std.HashSet Nat := {}
  for _ in [:budget] do
    let site :: rest := todo | break
    todo := rest
    if boundary producer consumer site || visited.contains site then continue
    if dependencies.contains site then return none
    visited := visited.insert site
    let some successors := next site | return none
    todo := successors ++ todo
  if !todo.isEmpty then return none
  if checked : closed next producer consumer dependencies visited = true then
    return some ⟨visited,checked⟩
  else return none

/-- Empty dependencies require no snapshot lifetime. All nonempty requests
    use the very same checked traversal consumed by the reading frontend. -/
def check (next : Next) (producer consumer : Nat) (dependencies : List Nat)
    (budget : Nat) : Bool :=
  dependencies.isEmpty || (close next producer consumer dependencies budget).isSome

/-- Reach an instruction after the original producer, before crossing either
    boundary. The boundary itself may be reached, but cannot extend a path.
    Every edge is explicitly present in the supplied successor relation. -/
inductive Reaches (next : Next) (producer consumer : Nat) : Nat → Prop
  | first {initial : List Nat} {site : Nat} :
      next producer = some initial → site ∈ initial → Reaches next producer consumer site
  | step {site target : Nat} {successors : List Nat} :
      Reaches next producer consumer site → site ≠ producer → site ≠ consumer →
      next site = some successors → target ∈ successors → Reaches next producer consumer target

private theorem boundary_false {producer consumer site : Nat}
    (afterProducer : site ≠ producer) (beforeConsumer : site ≠ consumer) :
    boundary producer consumer site = false := by
  simp [boundary,afterProducer,beforeConsumer]

private theorem Certificate.root {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} (certificate : Certificate next producer consumer dependencies)
    {initial : List Nat} (known : next producer = some initial) {site : Nat}
    (member : site ∈ initial) : covered producer consumer certificate.visited site = true := by
  have checked := (Bool.and_eq_true_iff.mp certificate.checked).1
  simp only [known,Option.any_some,List.all_eq_true] at checked
  exact checked site member

private theorem Certificate.at_ {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} (certificate : Certificate next producer consumer dependencies)
    {site : Nat} (member : certificate.visited.contains site = true) :
    site ∉ dependencies ∧ ∃ successors, next site = some successors ∧
      ∀ target ∈ successors, covered producer consumer certificate.visited target = true := by
  have all := (Bool.and_eq_true_iff.mp certificate.checked).2
  have inList : site ∈ certificate.visited.toList := by
    simpa only [Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains] using member
  have atSite := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all site inList)
  have absent : site ∉ dependencies := by
    simpa using atSite.1
  refine ⟨absent,?_⟩
  cases known : next site with
  | none => simp [known] at atSite
  | some successors =>
      refine ⟨successors,rfl,?_⟩
      simpa only [known,Option.any_some,List.all_eq_true] using atSite.2

/-- Certificate coverage includes every supplied-CFG path, regardless of
    traversal order, cycles, duplicate edges, or backwards source offsets. -/
theorem Certificate.reaches {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} (certificate : Certificate next producer consumer dependencies)
    {site : Nat} (path : Reaches next producer consumer site) :
    covered producer consumer certificate.visited site = true := by
  induction path with
  | first known member => exact certificate.root known member
  | @step previous target nexts _ afterProducer beforeConsumer known member ih =>
      have boundary := boundary_false afterProducer beforeConsumer
      have visited : certificate.visited.contains previous = true := by
        simpa only [covered,boundary,Bool.false_or] using ih
      obtain ⟨_,successors,found,covered⟩ := certificate.at_ visited
      have same := Option.some.inj (known.symm.trans found)
      subst successors
      exact covered _ member

/-- No dependency is redefined on an admitted intermediate instruction.
    The producer and consumer boundaries are intentionally excluded. -/
theorem Certificate.safe {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} (certificate : Certificate next producer consumer dependencies)
    {site : Nat} (path : Reaches next producer consumer site)
    (afterProducer : site ≠ producer) (beforeConsumer : site ≠ consumer) :
    site ∉ dependencies := by
  have reached := certificate.reaches path
  have boundary := boundary_false afterProducer beforeConsumer
  have visited : certificate.visited.contains site = true := by
    simpa only [covered,boundary,Bool.false_or] using reached
  exact (certificate.at_ visited).1

/-- Unknown transfers are rejected even when they precede every dependency.
    They are not silently treated as a path ending at a successful halt. -/
theorem Certificate.known {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} (certificate : Certificate next producer consumer dependencies)
    {site : Nat} (path : Reaches next producer consumer site)
    (afterProducer : site ≠ producer) (beforeConsumer : site ≠ consumer) :
    ∃ successors, next site = some successors := by
  have reached := certificate.reaches path
  have boundary := boundary_false afterProducer beforeConsumer
  have visited : certificate.visited.contains site = true := by
    simpa only [covered,boundary,Bool.false_or] using reached
  obtain ⟨_,successors,known,_⟩ := certificate.at_ visited
  exact ⟨successors,known⟩

/-- Soundness of the actual Boolean API called by Projection. A separate
    frontend obligation must establish that all relevant concrete EVM edges
    occur in `next`; this theorem makes no unproved EVM-to-CFG assertion. -/
theorem check_safe {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} {budget : Nat}
    (accepted : check next producer consumer dependencies budget = true)
    {site : Nat} (path : Reaches next producer consumer site)
    (afterProducer : site ≠ producer) (beforeConsumer : site ≠ consumer) :
    site ∉ dependencies := by
  cases dependencies with
  | nil => simp
  | cons first rest =>
    simp only [check,List.isEmpty_cons,Bool.false_or] at accepted
    cases result : close next producer consumer (first :: rest) budget with
    | none => simp [result] at accepted
    | some certificate => exact certificate.safe path afterProducer beforeConsumer

/-- Nonempty requests cannot succeed through the empty-dependency shortcut.
    Their actual production result contains a checked closure certificate. -/
theorem check_certificate {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} {budget : Nat}
    (accepted : check next producer consumer dependencies budget = true)
    (nonempty : dependencies ≠ []) :
    ∃ certificate, close next producer consumer dependencies budget = some certificate := by
  cases dependencies with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest =>
    simp only [check,List.isEmpty_cons,Bool.false_or] at accepted
    cases result : close next producer consumer (first :: rest) budget with
    | none => simp [result] at accepted
    | some certificate => exact ⟨certificate,rfl⟩

/-- A successful nonempty check knows every intermediate transfer on every
    covered path. An unresolved dynamic jump cannot masquerade as a halt. -/
theorem check_known {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} {budget : Nat}
    (accepted : check next producer consumer dependencies budget = true)
    (nonempty : dependencies ≠ []) {site : Nat}
    (path : Reaches next producer consumer site)
    (afterProducer : site ≠ producer) (beforeConsumer : site ≠ consumer) :
    ∃ successors, next site = some successors := by
  obtain ⟨certificate,_⟩ := check_certificate accepted nonempty
  exact certificate.known path afterProducer beforeConsumer

/-- The producer's own outgoing description is required too. This prevents
    accepting an empty explored relation after an unknown initial transfer. -/
theorem check_known_root {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} {budget : Nat}
    (accepted : check next producer consumer dependencies budget = true)
    (nonempty : dependencies ≠ []) : ∃ initial, next producer = some initial := by
  obtain ⟨certificate,_⟩ := check_certificate accepted nonempty
  have root := (Bool.and_eq_true_iff.mp certificate.checked).1
  cases known : next producer with
  | none => simp [known] at root
  | some initial => exact ⟨initial,rfl⟩

/-- A reachable resampling site forces refusal for every analysis budget;
    a larger budget cannot change an invalid lifetime into a certificate. -/
theorem check_rejects_dependency {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} {site budget : Nat}
    (path : Reaches next producer consumer site)
    (afterProducer : site ≠ producer) (beforeConsumer : site ≠ consumer)
    (redefined : site ∈ dependencies) :
    check next producer consumer dependencies budget = false := by
  cases accepted : check next producer consumer dependencies budget with
  | false => rfl
  | true => exact False.elim (check_safe accepted path afterProducer beforeConsumer redefined)

/-- Unknown intermediate control flow also forces refusal, independently of
    how large a work budget the caller supplies. -/
theorem check_rejects_unknown {next : Next} {producer consumer : Nat}
    {dependencies : List Nat} {site budget : Nat}
    (nonempty : dependencies ≠ []) (path : Reaches next producer consumer site)
    (afterProducer : site ≠ producer) (beforeConsumer : site ≠ consumer)
    (unknown : next site = none) :
    check next producer consumer dependencies budget = false := by
  cases accepted : check next producer consumer dependencies budget with
  | false => rfl
  | true =>
    obtain ⟨successors,known⟩ := check_known accepted nonempty path afterProducer beforeConsumer
    simp [unknown] at known

end Decompiler.Reading.SnapshotScope
