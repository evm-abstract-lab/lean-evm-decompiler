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

abbrev Cells (α β : Type) := List (Nat × Word α β)

def Cells.find {α β} (cs : Cells α β) (p : Nat) : Option (Word α β) :=
  (cs.find? (fun c => c.1 == p)).map Prod.snd

def Cells.store {α β} (cs : Cells α β) (p v : Word α β) : Cells α β :=
  match p.number with
  | none => []
  | some addr =>
    (⟨addr.toNat,v⟩ :: cs.filter (fun c => c.1+32 ≤ addr.toNat || addr.toNat+32 ≤ c.1)).take 32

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

/-- A compiled memory operand is unconditional within its incoming block
    signature. A missing operand keeps the general byte semantics. -/
structure Rule where
  word : Option Operand := none
  bytes : Option (List Operand) := none
  offset : Option Nat := none
  size : Option Nat := none
  stored : Option Operand := none
  internalStore : Bool := false
  parameters : List Nat := []
  deriving BEq, DecidableEq, Repr, Inhabited

end Decompiler.IR.Flow
