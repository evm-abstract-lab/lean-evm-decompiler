import Decompiler.Proof.Targets
import Decompiler.Proof.Execution
import Decompiler.IR.Code

namespace Decompiler.Proof

open EvmSemantics EVM IR

/-- Normal in-frame successors, identified by byte offsets. Calls also expose
    their continuation. New call frames and exceptional exits have separate
    semantics. An indirect match shares the image's immutable list. -/
def successorsOf (pc : UInt256) (op : Option Operation) (width : Nat) (labels : Targets) : List Nat :=
  match op with
  | none | some .STOP | some .RETURN | some .REVERT | some .SELFDESTRUCT | some .INVALID => []
  | some .JUMP => (Branch.mk false pc.succ.toNat).successors labels
  | some .JUMPI => (Branch.mk true pc.succ.toNat).successors labels
  | some (.Push p) =>
    [if p.width.val == 0 then pc.succ.toNat else (pc + UInt256.ofNat (width+1)).toNat]
  | some (.DupN _) | some (.SwapN _) | some (.Exchange _) => [(pc + UInt256.ofNat 2).toNat]
  | _ => [pc.succ.toNat]

def sourceSuccessors (c : Code) (pc : UInt256) (fork : Fork := .Osaka) : List Nat :=
  let site := c.operationAt pc fork
  successorsOf pc (site.map Prod.fst) ((site.bind Prod.snd).map Prod.snd |>.getD 0) c.targets

private theorem controls (s t : State) (step : StepRunning s t) (live : t.halt = .Running)
    (frame : t.callStack.length = s.callStack.length) :
    t.pc.toNat ∈ successorsOf s.pc s.decodedOp
      (((s.decoded.bind Prod.snd).map Prod.snd).getD 0) (Targets.compile s.executionEnv.code) := by
  cases step <;> try contradiction
  all_goals try (simp only [*] at frame; exact (Nat.succ_ne_self _ frame).elim)
  all_goals try (simp only [*]; exact List.mem_cons_self ..)
  case pushN k data width pos decoded _ _ =>
    have nz : k.val ≠ 0 := Nat.ne_of_gt pos
    simp [State.decodedOp, decoded, successorsOf, nz]
  case jump dest rest op gas stack valid _ =>
    simpa [op, successorsOf, Branch.successors, Targets.mem_compile] using valid
  case jumpi_taken dest test rest op gas stack cond valid _ =>
    simp [op, successorsOf, Branch.successors, (Targets.mem_compile _ _).mpr valid]

private theorem pad_control (s t : State) :
    (Osaka.padFinalPush s t).pc = t.pc ∧ (Osaka.padFinalPush s t).halt = t.halt ∧
    (Osaka.padFinalPush s t).callStack = t.callStack := by
  simp only [Osaka.padFinalPush, Id.run]
  repeat' first | exact ⟨rfl,rfl,rfl⟩ | split

theorem successor_mem (c : Code) (s t : State) (image : c.source = s.executionEnv.code)
    (step : Osaka.Step s t) (running : s.halt = .Running) (live : t.halt = .Running)
    (frame : t.callStack.length = s.callStack.length) :
    t.pc.toNat ∈ sourceSuccessors c s.pc s.fork := by
  obtain ⟨raw,h,rfl⟩ := step
  obtain ⟨pc,halt,frames⟩ := pad_control s raw
  rw [pc]; rw [halt] at live; rw [frames] at frame
  have decoded : c.operationAt s.pc s.fork = s.decoded := instruction_eq c s image
  rw [sourceSuccessors, decoded, c.targets_ok, image]
  cases h with
  | running _ _ st => exact controls s raw st live frame
  | precompileSuccess => contradiction
  | precompileOog => contradiction
  | returning h => cases h <;> simp_all

end Decompiler.Proof
