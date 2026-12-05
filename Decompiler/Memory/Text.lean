import Decompiler.IR.Memory
import Std.Data.HashSet

namespace Decompiler.IR

def MemoryMode.writers : MemoryMode → Std.HashSet Nat
  | .concrete => {}
  | .words uses => uses.foldl (fun set use =>
      (use.first ++ use.second).foldl (fun set pc => set.insert pc) set) {}

private def originText (sites : List Nat) :=
  let refs := sites.map fun pc => s!"word@{pc}"
  if let [x] := refs then x else "phi(" ++ String.intercalate ", " refs ++ ")"

/-- Source-site names refer to dynamic definitions carried by the current
    memory argument. 'otherwise' covers a missing, overlapping or stale origin. -/
def MemoryMode.accessText (mode : MemoryMode) (writers : Std.HashSet Nat) (opc : UInt8)
    (pc : Nat) (args : List String) (lhs : String) : Option String := Id.run do
  let p := args[0]?.getD "?"
  let v := args[1]?.getD "?"
  if opc == 0x52 && writers.contains pc then
    return some s!"word@{pc} = {v}  // memory[{p}, length=32]"
  let use := mode.useAt pc
  if use.first.isEmpty then return none
  let a := originText use.first
  if opc == 0x51 then return some (lhs ++ s!"forward({a}, otherwise = memory.word({p}))")
  if opc == 0x20 then
    let words := "be32(" ++ a ++ ")" ++
      (if use.second.isEmpty then "" else " ++ be32(" ++ originText use.second ++ ")")
    return some (lhs ++ s!"keccak256(preimage({words}, otherwise = memory[{p}, length={v}]))")
  return none

end Decompiler.IR
