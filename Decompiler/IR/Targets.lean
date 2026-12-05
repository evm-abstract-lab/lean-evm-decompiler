import EvmSemantics.EVM.Decode
import Std.Data.HashSet.Basic

namespace Decompiler.IR

open EvmSemantics.EVM

/-- The shared set of legal block entries in one immutable code image. -/
structure Targets where
  pcs : List Nat
  index : Std.HashSet Nat
  deriving Inhabited

namespace Targets

def scan (code : ByteArray) (pc : Nat) (acc : List Nat) : Nat → List Nat
  | 0 => acc.reverse
  | fuel + 1 =>
    if h : pc < code.size then
      let found := if code[pc] == 0x5b then pc :: acc else acc
      scan code (pc + 1 + Decode.pushDataSize code pc) found fuel
    else acc.reverse

def compile (code : ByteArray) : Targets :=
  let labels := scan code 0 [] (code.size + 1)
  ⟨labels, Std.HashSet.ofList labels⟩

def accepts (t : Targets) (dest : Nat) : Bool := t.index.contains dest

end Targets
end Decompiler.IR
