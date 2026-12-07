import Decompiler.IR.ValueTransfer
import Std.Data.HashMap

namespace Decompiler.MemoryValue
open EvmSemantics IR Flow

abbrev Point := Nat × Shape

def branchTargets (branch : Branch) (labels : Targets) (target condition : Option Nat) : List Nat :=
  let taken := match target with
    | none => labels.pcs
    | some t => if labels.accepts t then [t] else []
  if branch.conditional then match condition with
    | none => branch.fallthrough :: taken
    | some 0 => [branch.fallthrough]
    | some (_+1) => taken
  else taken

/-- Every legal successor of the successful instruction is considered.
    Faulting transfers have no normal continuation. -/
def destinations (b : Body) (pc : Nat) (s : Shape) (i : Instruction) (extra := 0) : List Nat := Id.run do
  let height := s.stack.length + extra
  if height < i.required || height + i.produced > 1024+i.required then return []
  let fall := ((UInt256.ofNat pc)+UInt256.ofNat i.span).toNat
  match i.action with
  | .stop | .invalid | .unavailable | .system .RETURN | .system .REVERT
  | .system .SELFDESTRUCT | .system .INVALID => return []
  | .branch cond =>
    let number := fun (index : Nat) => (s.stack[index]?.bind Word.number).map UInt256.toNat
    return branchTargets ⟨cond,fall⟩ b.image.targets (number 0) (number 1)
  | _ => return [fall]

def outgoing (b : Body) (q : Point) (extra := 0) : List Point := Id.run do
  let (pc,s) := q
  let i := b.atPC (UInt256.ofNat pc)
  let after := s.transfer i () ()
  return (destinations b pc s i extra).filterMap fun dst =>
    if dst < b.statements.size then some (dst,after.edge b.image.targets pc dst (fun _ => ())) else none

/-- A linear run keeps the original abstract state at each instruction. Only
    entry states are stored in the worklist. A bound on span length also covers
    long straight-line bytecode without introducing a new abstract join. -/
structure Span where
  interior : List Point
  last : Point

def Span.points (span : Span) : List Point := span.interior ++ [span.last]

def linearNext (b : Body) (q : Point) (extra := 0) : Option Point := do
  if (b.atPC (UInt256.ofNat q.1)).action matches .branch _ then none else
    match outgoing b q extra with
    | [d] => if q.1 < d.1 && !b.image.targets.accepts d.1 then some d else none
    | _ => none

def walk (b : Body) (q : Point) (fuel : Nat) (extra := 0) : Span :=
  match fuel with
  | 0 => ⟨[],q⟩
  | n+1 => match linearNext b q extra with
    | none => ⟨[],q⟩
    | some d => let rest := walk b d n extra; ⟨q :: rest.interior,rest.last⟩

def spanFuel := 63

end Decompiler.MemoryValue
