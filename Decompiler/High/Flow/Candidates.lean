import Decompiler.Graph.Flow
import Decompiler.Memory.PackedHashScan
import Decompiler.Memory.ObjectFrames
import Decompiler.Proof.Targets
import Decompiler.High.Flow.ControlContext
import Decompiler.High.Flow.StorageKeys

namespace Decompiler.High.Flow
open EvmSemantics EVM

/-- Resolve the language type explicitly alongside the source expression type. -/
abbrev Expr := EvmLang.High.Expr

def sourceRow (src : ByteArray) (pc : UInt256) (op : Operation) : DecompilerBase.Formal.Row :=
  let b := src[pc.toNat]?.getD 0
  ⟨pc.toNat,1+pushWidth b,b.toNat,Gas.baseCost .Osaka op⟩

/-- A proposed straight-line sequence of memory instructions, ending
    at one indexed read. Every site is decoded again by the builder. -/
structure TableWindow where
  sites : List Nat
  stores : Nat
  load : Nat
  via : Option (Nat × Nat) := none

structure SourceInfo (src : ByteArray) where
  targets : IR.Targets
  compiled : targets = IR.Targets.compile src
  contexts : Context.Plans
  ratios : Context.Divisions := {}
  exits : Context.Plans := {}
  excluded : Std.HashSet Nat := {}
  guards : Context.Guards := {}
  errors : Std.HashMap Nat MemoryPresentation.ErrorFrame.Frame := {}
  errorExits : Std.HashMap Nat Nat := {}
  packed : MemoryPresentation.PackedHash.Plan := {}
  frames : Std.HashMap Nat MemoryObjects.WordFrame := {}
  keys : StorageKeys.Schedule := {}
  nameWords : Std.HashSet Nat := {}
  allowIndirect : Bool := false
  scaledTargets : Bool := false
  tableWindows : Std.HashMap Nat TableWindow := {}
  sharedReturns : Std.HashMap (Nat × Nat) (List Nat) := {}
  /-- Keep operand refinements from changing the syntax of a shared
      return body. Each caller still checks its own target set. -/
  uniformReturns : Bool := false
  continuations : Std.HashSet Context.Key := {}
  joinAtBranch : Bool := false

theorem SourceInfo.target {src} (g : SourceInfo src) {pc} (h : g.targets.accepts pc = true) :
    Decode.isValidJumpDest src pc = true := by
  rw [g.compiled,IR.Targets.accepts_compile] at h; exact h

theorem SourceInfo.notTarget {src} (g : SourceInfo src) {pc} (h : ¬g.targets.accepts pc = true) :
    Decode.isValidJumpDest src pc = false := by
  rw [g.compiled,IR.Targets.accepts_compile] at h
  exact Bool.eq_false_iff.mpr h

/-- A JUMP immediately followed by its saved return label is a potential
    internal call. Look for a matching context with up to four result words
    above the preserved stack suffix. The region must prove all transfers. -/
def SourceInfo.returnsAt {src} (g : SourceInfo src) (dest : UInt256) (rest : List Arg) :
    Option (List Arg × Nat) := do
  guard (!g.continuations.isEmpty && g.targets.accepts dest.toNat && !g.excluded.contains dest.toNat)
  let part := rest.dropWhile (· != .literal dest)
  let _::suffix := part | none
  for count in [1,0,2,3,4] do
    let stack := List.replicate count (.local 0) ++ suffix
    if g.continuations.contains (Context.slotKey g.targets dest.toNat stack) then return (stack,suffix.length)
  none

end Decompiler.High.Flow
