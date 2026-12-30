import Decompiler.Graph.Flow
import Decompiler.Proof.Targets
import Decompiler.High.Flow.ControlContext

namespace Decompiler.High.Flow
open EvmSemantics EVM

/-- Dominance only proposes a shared continuation. Each incoming branch
    and that continuation must subsequently pass the language proof rules. -/
def joins (src : ByteArray) : Std.HashMap Nat Nat := Id.run do
  let img := Graph.index src (decode src.data.toList)
  let flow := Graph.shapeFacts (Graph.analyze img)
  let mut result := {}
  for b in img.blocks, i in [:img.blocks.size] do
    let some last := b.lines.back? | continue
    unless last.instruction.opcode == 0x57 do continue
    let ordinary := flow.postdom[i]?.bind fun j => img.blocks[j]?
    let normal := flow.normalPostdom[i]?.bind fun j => img.blocks[j]?
    let some target := ordinary <|> normal | continue
    if target.pc != b.pc then result := result.insert last.pc target.pc
  return result

structure SourceInfo (src : ByteArray) where
  targets : IR.Targets
  compiled : targets = IR.Targets.compile src
  joins : Std.HashMap Nat Nat
  contexts : Context.Plans
  excluded : Std.HashSet Nat := {}

theorem SourceInfo.target {src} (g : SourceInfo src) {pc} (h : g.targets.accepts pc = true) :
    Decode.isValidJumpDest src pc = true := by
  rw [g.compiled,IR.Targets.accepts_compile] at h; exact h

/-- Determine the stack convention at one candidate join. This bounded
    exploration supplies constants and arity only. Its answer is untrusted;
    the producer checks actual transfers on both arms afterwards. -/
def incoming (src : ByteArray) (targets : IR.Targets) (target left right : Nat) (initial : List Arg) :
    Option (List Arg) × Nat := Id.run do
  let words := Context.words initial
  let mut queue : Array Context.Cursor := #[⟨left,words⟩,⟨right,words⟩]
  let mut visited : Std.HashSet (Nat × Nat) := {}
  let mut i := 0
  for _ in [:384] do
    let some cursor := queue[i]? | break
    let pc := cursor.pc
    let stk := cursor.stack
    i := i+1
    if pc == target then return (some (Context.operands stk),i)
    if pc ≥ src.size || visited.contains (pc,stk.length) then continue
    visited := visited.insert (pc,stk.length)
    let some (op,imm) := DecompilerBase.Formal.decode src pc | continue
    for after in Context.next src targets cursor op imm do queue := queue.push after
  return (none,i)

end Decompiler.High.Flow
