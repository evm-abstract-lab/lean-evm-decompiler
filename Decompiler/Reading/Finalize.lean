import Decompiler.Simplify
import Decompiler.Memory.ByteValue
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.HashSet.Lemmas

namespace Decompiler.Reading.Finalize

open EvmSemantics SSA

/-- Semantic scalar dependencies retain a sample's checkpoint. Its displayed
    argument belongs to the checkpoint's own definition, not a fresh evaluation
    at every consumer. The projection supplies those definition dependencies. -/
def refs : Expr → List Ref
  | .ref ref => [ref]
  | .sampledHash pc | .sampledUnary pc _ _ => [.word pc]
  | .lit _ => []
  | .unary _ a => refs a
  | .binary _ a b => refs a ++ refs b
  | .ternary _ a b c => refs a ++ refs b ++ refs c

/-- The actual scalar evaluator depends only on the checkpoint identities in
    `refs`. This includes unsuccessful evaluation of unsupported operators. -/
theorem eval_eq_of_agrees (a b : Ref → UInt256) (e : Expr)
    (agree : ∀ ref ∈ refs e, a ref = b ref) : e.eval a = e.eval b := by
  induction e with
  | ref ref => simp only [Expr.eval]; rw [agree ref (by simp [refs])]
  | sampledHash pc | sampledUnary pc op arg =>
    simp only [Expr.eval]; rw [agree (.word pc) (by simp [refs])]
  | lit => rfl
  | unary op x ih =>
    have hx := ih (fun ref h => agree ref h)
    simp only [Expr.eval,hx]
  | binary op x y ih jh =>
    have hx := ih (fun ref h => agree ref (by simp only [refs,List.mem_append]; exact Or.inl h))
    have hy := jh (fun ref h => agree ref (by simp only [refs,List.mem_append]; exact Or.inr h))
    simp only [Expr.eval,hx,hy]
  | ternary op x y z ih jh kh =>
    have hx := ih (fun ref h => agree ref (by simp only [refs,List.mem_append]; exact Or.inl (Or.inl h)))
    have hy := jh (fun ref h => agree ref (by simp only [refs,List.mem_append]; exact Or.inl (Or.inr h)))
    have hz := kh (fun ref h => agree ref (by simp only [refs,List.mem_append]; exact Or.inr h))
    simp only [Expr.eval,hx,hy,hz]

/-- Re-run the proved word rewrites after substitution. In particular, a byte
    capture can expose a cancellation absent from the original physical uses. -/
def normalize : Expr → Expr
  | .unary op a => (Expr.reduceUnary op (normalize a)).val
  | .binary op a b => (Expr.reduceBinary op (normalize a) (normalize b)).val
  | .ternary op a b c => Expr.foldTernary op (normalize a) (normalize b) (normalize c)
  | .sampledUnary pc op a => .sampledUnary pc op (normalize a)
  | e => e

theorem normalize_eval (env : Ref → UInt256) (e : Expr) :
    (normalize e).eval env = e.eval env := by
  induction e with
  | ref | sampledHash | sampledUnary | lit => rfl
  | unary op a ih =>
    exact (Expr.reduceUnary op (normalize a)).property env |>.trans (by simp only [Expr.eval,ih])
  | binary op a b ih jh =>
    exact (Expr.reduceBinary op (normalize a) (normalize b)).property env |>.trans
      (by simp only [Expr.eval,ih,jh])
  | ternary op a b c ih jh kh =>
    exact (Expr.eval_foldTernary env op (normalize a) (normalize b) (normalize c)).trans
      (by simp only [Expr.eval,ih,jh,kh])

/-- Restore an already sampled scalar to its actual source binding. This never
    moves or re-executes a source effect; the sample and reference have the same
    denotation under every checkpoint valuation. -/
def pin (sites : Std.HashSet Nat) : Expr → Expr
  | .sampledHash pc => if sites.contains pc then .ref (.word pc) else .sampledHash pc
  | .sampledUnary pc op a => if sites.contains pc then .ref (.word pc)
      else .sampledUnary pc op (pin sites a)
  | .unary op a => .unary op (pin sites a)
  | .binary op a b => .binary op (pin sites a) (pin sites b)
  | .ternary op a b c => .ternary op (pin sites a) (pin sites b) (pin sites c)
  | e => e

theorem pin_eval (env : Ref → UInt256) (sites : Std.HashSet Nat) (e : Expr) :
    (pin sites e).eval env = e.eval env := by
  induction e with
  | ref | lit => rfl
  | sampledHash pc => simp only [pin]; split <;> rfl
  | sampledUnary pc op a => simp only [pin]; split <;> rfl
  | unary | binary | ternary => simp_all only [pin,Expr.eval]

/-- Scalar words, saved byte arrays, and loop-region parameters have separate
    definition namespaces. A header PC cannot stand in for a region binding. -/
inductive Dependency where
  | scalar (ref : Ref)
  | capture (pc : Nat)
  | region (reference : MemoryBytes.RegionRef)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Dependency closure and multiplicity are separate. A definition is explored
    once, while repeated uses at a consumer remain repeated entries. -/
structure Graph where
  roots : List (Nat × List Dependency) := []
  inputs : Std.HashMap Dependency (List Dependency) := {}
  /-- A phi's dependencies are evaluated on its selected predecessor, not
      at the header. This table preserves those actual use sites without
      counting a second root occurrence of the same evaluation. -/
  inputSites : Std.HashMap Dependency (List (Nat × List Dependency)) := {}

def Graph.rootRefs (graph : Graph) : List Dependency := graph.roots.flatMap Prod.snd

def Graph.closed (graph : Graph) (live : List Dependency) : Bool :=
  let members := Std.HashSet.ofList live
  graph.rootRefs.all members.contains &&
    live.all (fun ref => (graph.inputs.getD ref []).all members.contains) &&
    live.all (fun ref => match ref with
      | .region _ => graph.inputs.contains ref
      | _ => true) &&
    live.all (fun ref => match graph.inputSites[ref]? with
      | none => true
      | some sites => sites.flatMap Prod.snd == graph.inputs.getD ref [])

structure Certificate (graph : Graph) where
  live : List Dependency
  checked : graph.closed live = true

theorem Certificate.roots {graph : Graph} (certificate : Certificate graph)
    {ref : Dependency} (root : ref ∈ graph.rootRefs) : ref ∈ certificate.live := by
  have h := certificate.checked
  simp only [Graph.closed,Bool.and_eq_true,List.all_eq_true] at h
  simpa only [Std.HashSet.contains_ofList,List.contains_iff_mem] using h.1.1.1 ref root

theorem Certificate.inputs {graph : Graph} (certificate : Certificate graph)
    {ref input : Dependency} (used : ref ∈ certificate.live)
    (dependency : input ∈ graph.inputs.getD ref []) : input ∈ certificate.live := by
  have h := certificate.checked
  simp only [Graph.closed,Bool.and_eq_true,List.all_eq_true] at h
  simpa only [Std.HashSet.contains_ofList,List.contains_iff_mem] using h.1.1.2 ref used input dependency

/-- A live region reference is backed by an explicit tuple definition. The
    default empty list returned for an absent graph key cannot certify it. -/
theorem Certificate.region_defined {graph : Graph} (certificate : Certificate graph)
    (reference : MemoryBytes.RegionRef) (used : .region reference ∈ certificate.live) :
    graph.inputs.contains (.region reference) = true := by
  have h := certificate.checked
  simp only [Graph.closed,Bool.and_eq_true,List.all_eq_true] at h
  exact h.1.2 (.region reference) used

/-- Use-site metadata is checked against the very inputs used for closure,
    preventing a missing edge occurrence from silently changing demand. -/
theorem Certificate.input_sites {graph : Graph} (certificate : Certificate graph)
    (ref : Dependency) (used : ref ∈ certificate.live)
    (sites : List (Nat × List Dependency)) (found : graph.inputSites[ref]? = some sites) :
    sites.flatMap Prod.snd = graph.inputs.getD ref [] := by
  have h := certificate.checked
  simp only [Graph.closed,Bool.and_eq_true,List.all_eq_true] at h
  simpa only [found,beq_iff_eq] using h.2 ref used

inductive Reachable (graph : Graph) : Dependency → Prop
  | root {ref} : ref ∈ graph.rootRefs → Reachable graph ref
  | input {ref next} : Reachable graph ref → next ∈ graph.inputs.getD ref [] → Reachable graph next

theorem Certificate.reachable {graph : Graph} (certificate : Certificate graph)
    {ref : Dependency} (reached : Reachable graph ref) : ref ∈ certificate.live := by
  induction reached with
  | root h => exact certificate.roots h
  | input _ h ih => exact certificate.inputs ih h

/-- Filtering bindings changes neither a retained expression nor its original
    evaluation. An independently checked closure establishes which bindings may
    be dropped; applying the same cleanup again is exactly idempotent. -/
def retain (live : List Ref) (definitions : List (Ref × Expr)) : List (Ref × Expr) :=
  let members := Std.HashSet.ofList live
  definitions.filter (fun (ref,_) => members.contains ref)

theorem retain_idempotent (live : List Ref) (definitions : List (Ref × Expr)) :
    retain live (retain live definitions) = retain live definitions := by
  simp only [retain,List.filter_filter,Bool.and_self]

theorem retained_unchanged {live : List Ref} {definitions : List (Ref × Expr)}
    {ref : Ref} {expression : Expr} (kept : (ref,expression) ∈ retain live definitions) :
    (ref,expression) ∈ definitions := (List.mem_filter.mp kept).1

/-- Work exhaustion produces no deletion certificate. The final checker is
    independent of worklist order and rejects a missed dependency or requeue. -/
def close (graph : Graph) (budget : Nat) : Option (Certificate graph) := Id.run do
  let mut todo := graph.rootRefs
  let mut live : Std.HashSet Dependency := {}
  for _ in [:budget] do
    let ref :: rest := todo | break
    todo := rest
    if live.contains ref then continue
    live := live.insert ref
    todo := graph.inputs.getD ref [] ++ todo
  if !todo.isEmpty then return none
  let result := live.toList
  if checked : graph.closed result = true then return some ⟨result,checked⟩ else return none

structure Uses where
  count : Std.HashMap Dependency Nat := {}
  consumer : Std.HashMap Dependency Nat := {}

private def addUses (uses : Uses) (pc : Nat) (inputs : List Dependency) : Uses :=
  inputs.foldl (fun uses ref =>
    {count := uses.count.insert ref (uses.count.getD ref 0+1)
     consumer := if uses.consumer.contains ref then uses.consumer else uses.consumer.insert ref pc}) uses

def uses (graph : Graph) (live : List Dependency) : Uses := Id.run do
  let mut result : Uses := {}
  for (pc,inputs) in graph.roots do result := addUses result pc inputs
  for ref in live do
    if let some sites := graph.inputSites[ref]? then
      for (pc,inputs) in sites do result := addUses result pc inputs
    else
      let pc := match ref with
        | .scalar (.word pc) | .scalar (.entry pc _) | .capture pc => pc
        | .region reference => reference.header
      result := addUses result pc (graph.inputs.getD ref [])
  return result

inductive Status where
  | closed
  | incomplete
  deriving DecidableEq, Repr, Inhabited

structure Report where
  status : Status := .incomplete
  limited : Bool := false
  rounds : Nat := 0
  definitions : Nat := 0
  removed : Nat := 0
  pinned : Nat := 0
  unresolved : Nat := 0
  deriving Repr, Inhabited

end Decompiler.Reading.Finalize
