import Decompiler.Graph.State
import Decompiler.SSA

namespace Decompiler.Graph

variable {α β : Type}

/-- Equality of addresses is used only for forwarding the last write.
    Distinct symbols may alias. Arithmetic is modulo 2^256. -/
inductive Address (α : Type) where
  | variable (v : α)
  | environment (opcode : UInt8)
  | calldata (offset : Nat)
  | offset (base : Address α) (delta : Nat)
  deriving BEq, Repr

def Address.add (a : Address α) (d : Nat) : Address α :=
  match a with
  | .offset base n => .offset base ((n+d) % EvmSemantics.UInt256.size)
  | a => if d == 0 then a else .offset a (d % EvmSemantics.UInt256.size)

def Address.mapM (f : α → Option β) : Address α → Option (Address β)
  | .variable v => (f v).map Address.variable
  | .environment o => some (.environment o)
  | .calldata n => some (.calldata n)
  | .offset a d => (a.mapM f).map (·.add d)

structure Aliases (α : Type) where
  memory : Option (Address α × Words) := none
  storage : Option (Address α × Words) := none
  transient : Option (Address α × Words) := none
  deriving BEq, Inhabited

def Aliases.translate (a : Aliases α) (f : Address α → Option (Address β)) : Aliases β :=
  let change (v : Option (Address α × Words)) := v.bind (fun (k,w) => (f k).map (·,w))
  ⟨change a.memory,change a.storage,change a.transient⟩

def Aliases.merge [BEq α] (a b : Aliases α) : Aliases α :=
  let merge (x y : Option (Address α × Words)) := do
    let (k,w) ← x
    let (l,v) ← y
    guard (k == l)
    return (k,if w == v then w else w.join v)
  ⟨merge a.memory b.memory,merge a.storage b.storage,merge a.transient b.transient⟩

def Aliases.read [BEq α] (a : Aliases α) (op : UInt8) (key : Address α) : Words :=
  let cell := match op with
    | 0x51 => a.memory | 0x54 => a.storage | 0x5c => a.transient | _ => none
  (cell.filter (fun (k,_) => k == key)).map (·.2) |>.getD .any

def Aliases.write (a : Aliases α) (op : UInt8) (cell : Option (Address α × Words)) : Aliases α :=
  match op with
  | 0x52 => {a with memory := cell}
  | 0x55 => {a with storage := cell}
  | 0x5d => {a with transient := cell}
  | 0x37 | 0x39 | 0x3c | 0x3e | 0x53 | 0x5e | 0xfa => {a with memory := none}
  | 0xf1 | 0xf2 | 0xf4 => {}
  | 0xf0 | 0xf5 => {a with storage := none, transient := none}
  | _ => a

end Decompiler.Graph
