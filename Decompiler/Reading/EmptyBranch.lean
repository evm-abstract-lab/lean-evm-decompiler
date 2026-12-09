import Decompiler.Region
import Decompiler.Reading.Finalize
import Decompiler.Reading.CopyDemand
import Decompiler.Reading.InvariantCopies
import Decompiler.Memory.ByteQueryFacts

namespace Decompiler.Reading.EmptyBranch

open EvmSemantics SSA MemoryBytes

/-- Source-addressed reading candidates. Controls are the original JUMPI and,
    for a diamond, its literal skip JUMP. Body sites include every instruction
    and label in both arms. No executable instruction is removed by this data. -/
structure Candidate where
  site : Nat
  join : Nat
  bodySites : List Nat
  controls : List Nat
  deriving DecidableEq, BEq, Repr, Inhabited

private def instructionSites (pc : Nat) : List Instr → List Nat
  | [] => []
  | instruction :: rest => pc :: instructionSites (pc+instruction.size) rest

/-- This first adapter accepts only straight bodies and sequences. Nested
    controls, failures, loops and opaque transfers must retain their own
    reading obligations. Labels are included for entry-demand inspection. -/
private def straightSites (pc : Nat) : Region → Option (List Nat)
  | .payloadCases _ body => straightSites pc body
  | .ops code =>
      if code.all (fun instruction => !SSA.boundaryAfter instruction) then
        some (instructionSites pc code.toList)
      else none
  | .seq first rest => do
      return (← straightSites pc first) ++ (← straightSites (pc+first.size) rest)
  | _ => none

/-- Offsets and literal transfers use the existing Region encoding. A failed
    encoding or any unsupported body refuses a candidate. A live computation
    is not assumed empty merely because its physical opcode is pure. -/
def candidate? (pc : Nat) (tree : Region) : Option Candidate := do
  match tree with
  | .single key@(.literal _) body =>
      let site := pc+key.bytes
      let sites ← straightSites (site+1) body
      guard ((tree.encode pc).isSome)
      return ⟨site,pc+tree.size,sites,[site]⟩
  | .diamond key@(.literal _) width no yes =>
      let site := pc+key.bytes
      let label := site+1+no.size+width+2
      let noSites ← straightSites (site+1) no
      let yesSites ← straightSites (label+1) yes
      guard ((tree.encode pc).isSome)
      return ⟨site,pc+tree.size,noSites ++ label :: yesSites,[site,label-1]⟩
  | _ => none

/-- Inspect the supplied source region, including inner ordinary branches.
    Do not enter a failure, recurrence, dispatch, or opaque-transfer region. -/
def candidates (pc : Nat) : Region → List Candidate
  | .payloadCases _ body => candidates pc body
  | .seq first rest => candidates pc first ++ candidates (pc+first.size) rest
  | tree@(.single key body) =>
      (candidate? pc tree).toList ++ candidates (pc+key.bytes+1) body
  | tree@(.diamond key width no yes) =>
      (candidate? pc tree).toList ++ candidates (pc+key.bytes+1) no ++
        candidates (pc+key.bytes+1+no.size+width+3) yes
  | _ => []

/-- The condition is checked with the existing actual scalar evaluator's
    totality checker. Body observation and join demand are explicit frontend
    inputs, not conclusions inferred from the condition losing its readers. -/
def Candidate.check (candidate : Candidate) (hasObservation hasJoinDemand : Nat → Bool)
    (condition : Expr) : Bool :=
  ByteQuery.scalarTotal condition && !hasJoinDemand candidate.join &&
    candidate.bodySites.all (fun site => !hasObservation site)

structure Certificate (candidate : Candidate) (hasObservation hasJoinDemand : Nat → Bool)
    (condition : Expr) : Type where
  checked : candidate.check hasObservation hasJoinDemand condition = true

/-- Keep the semantic evidence indexed by the very candidate and Boolean
    observations used in the production check. -/
def Candidate.certify (candidate : Candidate) (hasObservation hasJoinDemand : Nat → Bool)
    (condition : Expr) : Option (Certificate candidate hasObservation hasJoinDemand condition) :=
  if checked : candidate.check hasObservation hasJoinDemand condition = true then
    some ⟨checked⟩ else none

private def acceptedSites (choices : List Candidate) (hasObservation hasJoinDemand : Nat → Bool)
    (conditionAt : Nat → Option Expr) : List Nat :=
  choices.flatMap fun candidate =>
    match conditionAt candidate.site with
    | none => []
    | some condition => if candidate.check hasObservation hasJoinDemand condition then
        candidate.controls else []

/-- The finalizer and renderer consume the same selected controls. Missing
    conditions and failed obligations never add a control site to this set. -/
def controls (choices : List Candidate) (hasObservation hasJoinDemand : Nat → Bool)
    (conditionAt : Nat → Option Expr) : Std.HashSet Nat :=
  Std.HashSet.ofList (acceptedSites choices hasObservation hasJoinDemand conditionAt)

/-- Every omitted source control has an actual accepted candidate, rather
    than a liveness cycle in which a branch justifies deleting itself. -/
theorem controls_witness {choices : List Candidate} {hasObservation hasJoinDemand : Nat → Bool}
    {conditionAt : Nat → Option Expr} {site : Nat}
    (omitted : (controls choices hasObservation hasJoinDemand conditionAt).contains site = true) :
    ∃ candidate ∈ choices, ∃ condition, conditionAt candidate.site = some condition ∧
      candidate.check hasObservation hasJoinDemand condition = true ∧ site ∈ candidate.controls := by
  have member : site ∈ acceptedSites choices hasObservation hasJoinDemand conditionAt := by
    simpa only [controls,Std.HashSet.contains_ofList,List.contains_iff_mem] using omitted
  obtain ⟨candidate,present,selected⟩ := List.mem_flatMap.mp member
  refine ⟨candidate,present,?_⟩
  cases found : conditionAt candidate.site with
  | none => simp [found] at selected
  | some condition =>
      by_cases checked : candidate.check hasObservation hasJoinDemand condition = true
      · exact ⟨condition,rfl,checked,by simpa [found,checked] using selected⟩
      · simp [found,checked] at selected

theorem Certificate.total {candidate : Candidate} {hasObservation hasJoinDemand : Nat → Bool}
    {condition : Expr} (certificate : Certificate candidate hasObservation hasJoinDemand condition)
    (env : Ref → UInt256) : ∃ value, condition.eval env = some value :=
  ByteQuery.scalarTotal_sound env condition
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp certificate.checked).1).1

theorem Certificate.noJoin {candidate : Candidate} {hasObservation hasJoinDemand : Nat → Bool}
    {condition : Expr} (certificate : Certificate candidate hasObservation hasJoinDemand condition) :
    hasJoinDemand candidate.join = false := by
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp certificate.checked).1).2
  simpa using checked

theorem Certificate.silent {candidate : Candidate} {hasObservation hasJoinDemand : Nat → Bool}
    {condition : Expr} (certificate : Certificate candidate hasObservation hasJoinDemand condition)
    {site : Nat} (member : site ∈ candidate.bodySites) : hasObservation site = false := by
  have all := (Bool.and_eq_true_iff.mp certificate.checked).2
  have checked := List.all_eq_true.mp all site member
  simpa using checked

/-- A frontend that accounts for all retained observation events can discard
    this body's observation list. This uses the real checked source-site list;
    it does not postulate an unrelated empty conditional language. -/
theorem Certificate.noEvents {candidate : Candidate} {hasObservation hasJoinDemand : Nat → Bool}
    {condition : Expr} (certificate : Certificate candidate hasObservation hasJoinDemand condition)
    {Event : Type} (events : Nat → List Event)
    (accounted : ∀ site ∈ candidate.bodySites, hasObservation site = false → events site = []) :
    candidate.bodySites.flatMap events = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro site member
  exact accounted site member (certificate.silent member)

/-- The actual simultaneous-copy evaluator cannot change an observed value
    when all its writes target this undemanded join. RHS values are still read
    from the pre-copy environment; no sequential-assignment assumption enters
    the branch elimination contract. -/
theorem Certificate.parallel_observed {candidate : Candidate} {hasObservation hasJoinDemand : Nat → Bool}
    {condition : Expr} (certificate : Certificate candidate hasObservation hasJoinDemand condition)
    {Value : Type} (env : Ref → Value) (rows : List (Ref × CopyDemand.Source Ref Value))
    (atJoin : ∀ row ∈ rows, ∃ depth, row.1 = .entry candidate.join depth)
    {observed : Ref}
    (demanded : ∀ depth, observed = .entry candidate.join depth → hasJoinDemand candidate.join = true) :
    CopyDemand.parallel env rows observed = env observed := by
  have kept := CopyDemand.commit_filter_at Prod.fst (fun row => row.2.eval env) rows
    (fun _ => false) env observed (by
      intro row member same
      obtain ⟨depth,target⟩ := atJoin row member
      have live := demanded depth (same.symm.trans target)
      rw [certificate.noJoin] at live
      cases live)
  have filtered : rows.filter (fun _ => false) = [] := by simp
  simpa only [filtered,CopyDemand.commit,CopyDemand.parallel] using kept.symm

/-- A subsequent scalar reading with only demanded references sees the same
    environment whether these original parallel join copies execute or not. -/
theorem Certificate.parallel_expression {candidate : Candidate} {hasObservation hasJoinDemand : Nat → Bool}
    {condition : Expr} (certificate : Certificate candidate hasObservation hasJoinDemand condition)
    (env : Ref → UInt256) (rows : List (Ref × CopyDemand.Source Ref UInt256))
    (atJoin : ∀ row ∈ rows, ∃ depth, row.1 = .entry candidate.join depth)
    (expression : Expr)
    (demanded : ∀ ref ∈ Finalize.refs expression, ∀ depth,
      ref = .entry candidate.join depth → hasJoinDemand candidate.join = true) :
    expression.eval (CopyDemand.parallel env rows) = expression.eval env := by
  apply Finalize.eval_eq_of_agrees
  intro ref member
  exact certificate.parallel_observed env rows atJoin (demanded ref member)

/-- Apply the same law directly to the existing SSA argument-row adapter.
    There is no caller-supplied guess about which variables the tuple writes. -/
theorem Certificate.parallel_arguments {candidate : Candidate} {hasObservation hasJoinDemand : Nat → Bool}
    {condition : Expr} (certificate : Certificate candidate hasObservation hasJoinDemand condition)
    {Value : Type} (env : Ref → Value) (depths : List Nat) (stack : Stack)
    {observed : Ref}
    (demanded : ∀ depth, observed = .entry candidate.join depth → hasJoinDemand candidate.join = true) :
    CopyDemand.parallel env (InvariantCopies.edgeRows Value candidate.join depths stack) observed =
      env observed := by
  apply certificate.parallel_observed env _ ?_ demanded
  intro row member
  obtain ⟨pair,_,rfl⟩ := List.mem_map.mp member
  exact ⟨pair.1,rfl⟩

/-- Production root projection. Definitions and dependency edges remain
    unchanged; only the selected control operation stops demanding operands. -/
def operationInputs (omitted : Std.HashSet Nat) (site : Nat)
    (original : List Finalize.Dependency) : List Finalize.Dependency :=
  if omitted.contains site then [] else original

def suppressRoots (omitted : Std.HashSet Nat) (graph : Finalize.Graph) : Finalize.Graph :=
  {graph with roots := graph.roots.map fun (site,inputs) => (site,operationInputs omitted site inputs)}

theorem operationInputs_kept (omitted : Std.HashSet Nat) (site : Nat)
    (original : List Finalize.Dependency) (kept : omitted.contains site = false) :
    operationInputs omitted site original = original := by
  simp only [operationInputs,kept,Bool.false_eq_true,↓reduceIte]

theorem suppressRoots_inputs (omitted : Std.HashSet Nat) (graph : Finalize.Graph) :
    (suppressRoots omitted graph).inputs = graph.inputs := rfl

/-- Every operand of a retained operation remains a root of the actual
    projected graph, including repeated inputs. Branch erasure does not remove
    an independently observable use of the same condition or its producers. -/
theorem suppressRoots_kept {omitted : Std.HashSet Nat} {graph : Finalize.Graph}
    {site : Nat} {inputs : List Finalize.Dependency}
    (root : (site,inputs) ∈ graph.roots) (kept : omitted.contains site = false)
    {input : Finalize.Dependency} (used : input ∈ inputs) :
    Finalize.Reachable (suppressRoots omitted graph) input := by
  apply Finalize.Reachable.root
  apply List.mem_flatMap.mpr
  refine ⟨(site,inputs),?_,used⟩
  apply List.mem_map.mpr
  exact ⟨(site,inputs),root,by simp [operationInputs,kept]⟩

/-- Deleting a control root introduces no new demand. Existing input edges
    propagate surviving demands exactly as before. -/
theorem suppressRoots_subset {omitted : Std.HashSet Nat} {graph : Finalize.Graph}
    {input : Finalize.Dependency} (reached : Finalize.Reachable (suppressRoots omitted graph) input) :
    Finalize.Reachable graph input := by
  induction reached with
  | root member =>
      obtain ⟨pair,present,used⟩ := List.mem_flatMap.mp member
      rcases pair with ⟨site,inputs⟩
      obtain ⟨prior,root,equal⟩ := List.mem_map.mp present
      rcases prior with ⟨source,original⟩
      cases equal
      by_cases dropped : omitted.contains site = true
      · simp [operationInputs,dropped] at used
      · apply Finalize.Reachable.root
        apply List.mem_flatMap.mpr
        exact ⟨(site,original),root,by simpa [operationInputs,dropped] using used⟩
  | input _ member ih => exact .input ih member

end Decompiler.Reading.EmptyBranch
