import Decompiler.Graph.Flow
import Decompiler.Proof.Targets
import Decompiler.High.Flow.Arithmetic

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

theorem SourceInfo.target {src} (g : SourceInfo src) {pc} (h : g.targets.accepts pc = true) :
    Decode.isValidJumpDest src pc = true := by
  rw [g.compiled,IR.Targets.accepts_compile] at h; exact h

private structure Cursor where
  pc : Nat
  stack : List (Option UInt256)

/-- Determine the stack convention at one candidate join. This bounded
    exploration supplies constants and arity only. Its answer is untrusted;
    the producer checks actual transfers on both arms afterwards. -/
def incoming (src : ByteArray) (targets : IR.Targets) (target left right : Nat) (initial : List Arg) :
    Option (List Arg) := Id.run do
  let words := initial.map fun a => match a with | .literal w => some w | .local _ => none
  let mut queue : Array Cursor := #[⟨left,words⟩,⟨right,words⟩]
  let mut visited : Std.HashSet (Nat × Nat) := {}
  let mut i := 0
  for _ in [:384] do
    let some cursor := queue[i]? | break
    let pc := cursor.pc
    let stk := cursor.stack
    i := i+1
    if pc == target then return some (stk.map fun a => a.elim (.local 0) Arg.literal)
    if pc ≥ src.size || visited.contains (pc,stk.length) then continue
    visited := visited.insert (pc,stk.length)
    let some (op,imm) := DecompilerBase.Formal.decode src pc | continue
    if op.popArity > stk.length then continue
    let nextPC := pc+1+pushWidth (src[pc]?.getD 0)
    let tail := stk.drop op.popArity
    match op with
    | .Push p =>
      let value := if p.width.val = 0 then some 0 else imm.map Prod.fst
      queue := queue.push ⟨nextPC,value::stk⟩
    | .Dup k =>
      if let some a := stk[k.idx.val]? then queue := queue.push ⟨nextPC,a::stk⟩
    | .Swap k =>
      if let some changed := stk.exchange 0 (k.idx.val+1) then queue := queue.push ⟨nextPC,changed⟩
    | .StackMemFlow .JUMP | .StackMemFlow .JUMPI =>
      let cond := if op == .JUMP then some (1 : UInt256) else (stk[1]?).join
      if cond != some 0 then
        if let some dst := stk.head?.join then
          if targets.accepts dst.toNat then queue := queue.push ⟨dst.toNat,tail⟩
      if op == .JUMPI && (cond.isNone || cond == some 0) then queue := queue.push ⟨nextPC,tail⟩
    | .STOP | .RETURN | .REVERT | .INVALID | .SELFDESTRUCT => pure ()
    | _ =>
      let const := if op == .PC then some (UInt256.ofNat pc) else if op == .CODESIZE then some (UInt256.ofNat src.size)
        else do
          let algebra ← operator? op
          let args ← (stk.take op.popArity).mapM id
          return algebra.value args
      queue := queue.push ⟨nextPC,if op.pushArity == 0 then tail else const::tail⟩
  return none

end Decompiler.High.Flow
