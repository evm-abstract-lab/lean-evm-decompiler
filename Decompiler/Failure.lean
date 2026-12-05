import Decompiler.SSA

namespace Decompiler.Failure

inductive Node where
  | revert
  | next (targets : List Nat)
  deriving DecidableEq, Inhabited, Repr

def successors (nodes : Array Node) (i : Nat) : List Nat :=
  match nodes[i]? with | some (.next ts) => ts | _ => []

/-- A completed normal control path. A malformed graph can end out of bounds
    or at an empty non-reverting block, so reversal needs a real certificate. -/
inductive Finishes (nodes : Array Node) : Nat → Nat → Prop where
  | leaf (i : Nat) : successors nodes i = [] → Finishes nodes i i
  | step {i t end_ : Nat} : t ∈ successors nodes i →
      Finishes nodes t end_ → Finishes nodes i end_

private def validAt (nodes : Array Node) (i : Nat) : Bool :=
  match nodes[i]? with
  | some .revert => true
  | some (.next ts) => !ts.isEmpty && ts.all (fun t => i < t && t < nodes.size)
  | none => false

def valid (nodes : Array Node) : Bool := (List.range nodes.size).all (validAt nodes)

private theorem atNode {g : Array Node} (ok : valid g = true) {i : Nat} (hi : i < g.size) :
    validAt g i = true := (List.all_eq_true.mp ok) i (List.mem_range.mpr hi)

theorem edge_increases {g : Array Node} (ok : valid g = true) {i t : Nat} (h : i < g.size)
    (edge : t ∈ successors g i) : i < t ∧ t < g.size := by
  have cert := atNode ok h
  cases at_ : g[i]? with
  | none => simp [validAt,at_] at cert
  | some node =>
    cases node with
    | revert => simp [successors,at_] at edge
    | next xs =>
      simp [successors,at_] at edge
      simp [validAt,at_] at cert
      exact cert.2 t edge

theorem ends_in_revert {g : Array Node} (ok : valid g = true) {i end_ : Nat} (h : i < g.size)
    (path : Finishes g i end_) : g[end_]? = some .revert := by
  induction path with
  | leaf i empty =>
    have cert := atNode ok h
    cases at_ : g[i]? with
    | none => simp [validAt,at_] at cert
    | some node =>
      cases node with
      | revert => rfl
      | next xs =>
        simp [successors,at_] at empty
        simp [validAt,at_,empty] at cert
  | step edge _ ih => exact ih (edge_increases ok h edge).2

/-- Every source fallthrough and both JUMPI outcomes are included. Literal
    transfers must name a real JUMPDEST inside this body. A transfer through
    an unknown word cannot establish a closed failure region. -/
def parse (pc : Nat) (ops : Array Instr) : Option (Array Node) := do
  guard (!ops.isEmpty)
  let mut labels : Std.HashMap Nat Nat := {}
  let mut pos := pc
  for (i,n) in ops.toList.zipIdx do
    if i == op 0x5b then labels := labels.insert pos n
    pos := pos+i.size
  let mut result := #[]
  let mut previous : Option Nat := none
  for (i,n) in ops.toList.zipIdx do
    let node : Node ← match i.opcode with
      | 0xfd => some Node.revert
      | 0x56 | 0x57 => do
        let dest ← previous.bind (labels[·]?)
        pure (.next (if i.opcode == 0x56 then [dest] else [dest,n+1]))
      | _ => do
        guard (!SSA.boundaryAfter i)
        pure (.next [n+1])
    result := result.push node
    previous := if i == op 0x5f || i.pushSize?.isSome then some i.pushedValue else none
  return result

def closed (pc : Nat) (ops : Array Instr) : Bool := (parse pc ops).any valid

theorem closed_ends_in_revert {pc : Nat} {ops : Array Instr} {g : Array Node}
    (source : parse pc ops = some g) (ok : closed pc ops = true)
    {i end_ : Nat} (entry : i < g.size) (path : Finishes g i end_) :
    g[end_]? = some .revert := by
  apply ends_in_revert _ entry path
  simpa [closed,source] using ok

/-- Bounded backward closure on basic-block successors. Cycles, open transfers
    and successful terminals never acquire a failure rank. -/
def ranks (succ pred : Array (List Nat)) (reverts : Array Bool) : Array (Option Nat) := Id.run do
  let n := succ.size
  let mut result : Array (Option Nat) := Array.replicate n none
  let mut left := succ.map (·.length)
  let mut height := Array.replicate n 0
  let mut queue := []
  for i in [:n] do
    if reverts[i]?.getD false then
      result := result.set! i (some 0)
      queue := i :: queue
  for _ in [:n] do
    let t :: rest := queue | break
    queue := rest
    let rank := (result[t]?.join).getD 0
    for p in pred[t]?.getD [] do
      if (result[p]?.join).isSome then continue
      left := left.modify p (·-1)
      height := height.modify p (max (rank+1))
      if left[p]! == 0 then
        result := result.set! p (some height[p]!)
        queue := p :: queue
  return result

end Decompiler.Failure
