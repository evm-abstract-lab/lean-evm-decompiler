import DecompilerBase.Formal.Derive
import Std.Data.HashSet.Basic

/-!
Static history for the *accepted* formal fragment. This module never supplies
operands or an observation to the semantic checker. Replaying the checker's
local transitions avoids a second (and potentially divergent) implementation
of 256-bit evaluation or memory expansion in the navigation layer.
-/

namespace Decompiler.High.Provenance
open DecompilerBase.Formal

structure Origin where
  pc : Nat
  first : Nat
  past : Nat
  kind : String
  deriving BEq, Repr

def siteOrigin (row : Row) (kind : String) : Origin :=
  ⟨row.pc, row.pc, row.pc + 1, kind⟩

private structure Node where
  origin : Origin
  inputs : List Nat

private structure Flow where
  stack : List Nat := []
  writers : Std.HashMap Nat Nat := {}
  extent : Option Nat := none
  -- Most recent first. A definition only depends on earlier rows, so the
  -- backward slice needs one traversal even when a value has many uses.
  history : List Node := []

private def readWriters (memory : Std.HashMap Nat Nat) (start len : Nat) : List Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut result := []
  for i in [:len] do
    if let some pc := memory[start+i]? then
      unless seen.contains pc do
        seen := seen.insert pc
        result := pc :: result
  return result

private def backward (nodes : List Node) (roots : List Nat) : List Origin := Id.run do
  let mut needed := Std.HashSet.ofList roots
  let mut result := []
  for node in nodes do
    if needed.contains node.origin.pc then
      result := node.origin :: result
      for parent in node.inputs do needed := needed.insert parent
  return result

private def traceMore (flow : Flow) (row : Row) (before after : Local)
    (arity : Nat) : Option Flow := do
  let b := row.opcode
  let pc := row.pc
  let mut stack := flow.stack.drop arity
  let mut writers := flow.writers
  let mut inputs := flow.stack.take arity
  let mut source := siteOrigin row "computed-value"
  if 0x5f ≤ b && b ≤ 0x7f then
    source := if row.width == 1 then siteOrigin row "zero"
              else ⟨pc,pc+1,pc+row.width,"immediate"⟩
    stack := pc :: flow.stack
  else if 0x80 ≤ b && b ≤ 0x8f then
    let parent ← flow.stack[b-0x80]?
    source := siteOrigin row "stack-copy"
    inputs := [parent]
    stack := pc :: flow.stack
  else if 0x90 ≤ b && b ≤ 0x9f then
    -- Both results pass through the same SWAP site. Including both
    -- predecessors is conservative; don't claim minimal data dependence.
    let depth := b-0x8f
    let top ← flow.stack[0]?
    let other ← flow.stack[depth]?
    inputs := [top,other]
    source := siteOrigin row "stack-permutation"
    stack := (flow.stack.set 0 pc).set depth pc
  else if b == 0x52 || b == 0x53 then
    let addr ← before.stack[0]?
    let len := if b == 0x52 then 32 else 1
    source := siteOrigin row "memory-writer"
    for i in [:len] do writers := writers.insert (addr.toNat+i) pc
  else if b == 0x5e then
    let dst::src::n::_ := before.stack | none
    guard (n.toNat ≤ 4096)
    -- MCOPY must read the previous memory version, including for overlap.
    inputs := inputs ++ readWriters flow.writers src.toNat n.toNat
    source := siteOrigin row "memory-copy"
    for i in [:n.toNat] do writers := writers.insert (dst.toNat+i) pc
  else if b == 0x51 || b == 0x20 then
    let addr ← before.stack[0]?
    let len ← if b == 0x51 then some 32 else before.stack[1]?.map (·.toNat)
    guard (len ≤ 4096)
    inputs := inputs ++ readWriters flow.writers addr.toNat len
    source := siteOrigin row (if b == 0x51 then "memory-reader" else "keccak")
    stack := pc :: stack
  else if b == 0x59 then
    source := siteOrigin row "memory-extent"
    inputs := flow.extent.toList
    stack := pc :: stack
  else if b == 0x50 || b == 0x5b then
    pure ()
  else if (0x01 ≤ b && b ≤ 0x0b) || (0x10 ≤ b && b ≤ 0x1e) || b == 0x58 then
    stack := pc :: stack
  else
    -- New acceptance rules must not silently inherit an incorrect mapping.
    none
  guard (stack.length == after.stack.length)
  let grew := after.words != before.words
  if grew then inputs := inputs ++ flow.extent.toList
  return ⟨stack,writers,(if grew then some pc else flow.extent),⟨source,inputs⟩ :: flow.history⟩

/-- The PC/width/opcode/cost row must reproduce the same underlying local
    transition. Missing support is explicit, never an invented definition. -/
def resultOrigins (src : ByteArray) (rows : List Row) : Option (List Origin) := do
  let mut state : Local := {}
  let mut flow : Flow := {}
  for row in rows do
    let some site := site? src state | none
    let some effect := effect? state site.imm site.op | none
    guard (row.pc == state.pc.toNat && row.opcode == site.byte.toNat &&
           row.width == site.width && row.cost == effect.cost)
    match effect.change with
    | .more after =>
      flow ← traceMore flow row state after site.op.operation.popArity
      state := after
    | .exit _ .stop => return []
    | .exit _ _ =>
      let addr::size::_ := state.stack | none
      guard (size.toNat ≤ 4096)
      let writers := readWriters flow.writers addr.toNat size.toNat
      return backward flow.history (flow.stack.take 2 ++ writers)
  none

end Decompiler.High.Provenance
