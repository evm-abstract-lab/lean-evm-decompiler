import Decompiler.IR.Scalar
import EvmSemantics.State.Account

namespace Decompiler.IR.Flow
open EvmSemantics

/-- Runtime SSA arguments carry their actual value. Static transfer uses the
    same constructors with Unit payloads, so input data cannot become a literal. -/
inductive Word (α β : Type) where
  | param (v : α)
  | lit (v : UInt256)
  | caller (a : β)
  | payment (v : α)
  | input (offset : Nat) (v : α)
  deriving DecidableEq, Hashable, Inhabited, Repr

abbrev Atom := Word Unit Unit
abbrev BoundWord := Word UInt256 AccountAddress

def Word.shape {α β} : Word α β → Atom
  | .lit v => .lit v | .param _ => .param () | .caller _ => .caller ()
  | .payment _ => .payment () | .input p _ => .input p ()

def Word.number {α β} : Word α β → Option UInt256
  | .lit v => some v | _ => none

def Word.raw : BoundWord → UInt256
  | .lit v | .payment v | .input _ v | .param v => v
  | .caller a => a.toUInt256

def addressMask : UInt256 := UInt256.ofNat (2^160-1)

/-- This operation is shared by the static interpreter and the executable
    point specializer. Unfold only expressions whose operands justify the rule. -/
def Word.fold {α β} : Scalar → List (Word α β) → Option (Word α β)
  | .unary op, [.lit a] => some (.lit (op.apply a))
  | .binary op, [.lit a,.lit b] => some (.lit (op.apply a b))
  | .binary .and, [.lit mask,.caller a] | .binary .and, [.caller a,.lit mask] =>
    if mask = addressMask then some (.caller a) else none
  | .ternary op, [.lit a,.lit b,.lit c] => some (.lit (op.apply a b c))
  | _, _ => none

/-- Static signatures erase the writer payload. Executable cells retain the
    actual defining store without splitting abstract contexts by site. -/
structure Cell (α β : Type) where
  offset : Nat
  value : Word α β
  writer : Option α := none
  deriving DecidableEq, Hashable, Inhabited, Repr

abbrev Cells (α β : Type) := List (Cell α β)

def Cells.find {α β} (cs : Cells α β) (p : Nat) : Option (Word α β) :=
  (cs.find? (fun c => c.offset == p)).map Cell.value

def Cells.store {α β} (cs : Cells α β) (p v : Word α β) (writer : Option α := none) : Cells α β :=
  match p.number with
  | none => []
  | some addr =>
    (⟨addr.toNat,v,writer⟩ :: cs.filter (fun c => c.offset+32 ≤ addr.toNat || addr.toNat+32 ≤ c.offset)).take 32

def Cells.load {α β} (cs : Cells α β) (p : Word α β) := p.number.bind fun a => Cells.find cs a.toNat

def Cells.words {α β} (cs : Cells α β) (p n : Word α β) : Option (List (Word α β)) := do
  let offset := (← p.number).toNat
  let size := (← n.number).toNat
  guard (size ≤ 256 && size % 32 == 0)
  (List.range' offset (size/32) 32).mapM (Cells.find cs)

/-- A parameter is the reaching scalar carried with this byte range on the
    chosen predecessor. It is defined even when different edges pass different words. -/
inductive Operand where
  | literal (v : UInt256) | caller | payment | input (p : Nat) | argument (offset : Nat)
  deriving DecidableEq, Inhabited, Repr

def Word.operand {α β} (offset : Nat) : Word α β → Operand
  | .lit v => .literal v | .caller _ => .caller | .payment _ => .payment
  | .input p _ => .input p | .param _ => .argument offset

def wordOperands {α β} (p : Nat) : List (Word α β) → List Operand
  | [] => []
  | w :: ws => w.operand p :: wordOperands (p+32) ws

def Operand.admits (claim : Operand) (p : Nat) (local_ : Operand) : Bool :=
  claim == local_ || claim == .argument p

def admitsWords (p : Nat) : List Operand → List Operand → Bool
  | [], [] => true
  | x :: xs, w :: ws => x.admits p w && admitsWords (p+32) xs ws
  | _, _ => false

/-- The caller byte interval selected by an offset and a size. Either
    coordinate can be unknown. A zero size is empty at every offset. -/
structure Window where
  offset : Option Nat := none
  size : Option Nat := none
  deriving BEq, DecidableEq, Repr, Inhabited

def Window.disjoint (w : Window) (p n : Nat) : Bool :=
  w.size == some 0 || n == 0 || w.offset.any fun start =>
    p+n ≤ start || w.size.any (fun len => start+len ≤ p)

def Window.ofArgs {α β} (args : List (Word α β)) (index : Nat) : Window :=
  let at_ (k : Nat) := (args[k]?.bind Word.number).map UInt256.toNat
  ⟨at_ index,at_ (index+1)⟩

def Cells.outside {α β} (cs : Cells α β) (w : Window) : Cells α β :=
  cs.filter fun c => w.disjoint c.offset 32

structure CallWindows where
  input : Window
  output : Window
  deriving BEq, DecidableEq, Repr, Inhabited

def callInputIndex : Operation.SystemOps → Option Nat
  | .CALL | .CALLCODE => some 3
  | .DELEGATECALL | .STATICCALL => some 2
  | _ => none

def CallWindows.ofArgs {α β} (op : Operation.SystemOps) (args : List (Word α β)) : Option CallWindows :=
  (callInputIndex op).map fun index => ⟨Window.ofArgs args index,Window.ofArgs args (index+2)⟩

/-- A compiled memory operand is unconditional within its incoming block
    signature. A missing operand keeps the general byte semantics. -/
structure Rule where
  word : Option Operand := none
  bytes : Option (List Operand) := none
  offset : Option Nat := none
  size : Option Nat := none
  stored : Option Operand := none
  call : Option CallWindows := none
  wordSource : Option Nat := none
  byteSources : List (Option Nat) := []
  internalStore : Bool := false
  parameters : List Nat := []
  deriving BEq, DecidableEq, Repr, Inhabited

end Decompiler.IR.Flow
