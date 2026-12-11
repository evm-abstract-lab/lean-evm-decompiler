import Decompiler.IR.ValueShape
import Decompiler.IR.Body

namespace Decompiler.IR.Flow
open EvmSemantics EVM

structure Frame (α β : Type) where
  stack : List (Word α β) := []
  cells : Cells α β := []
  deriving DecidableEq, Hashable, Inhabited, Repr

abbrev Shape := Frame Unit Unit
abbrev Bindings := Frame UInt256 AccountAddress

def Frame.args {α β} (s : Frame α β) (i : Instruction) := s.stack.take i.required

def resultWord {α β} (act : Action) (args : List (Word α β)) (cs : Cells α β)
    (other : α) (sender : β) : Word α β :=
  match act,args with
  | .constant v,_ => .lit v
  | .environment .CALLER,_ => .caller sender
  | .environment .CALLVALUE,_ => .payment other
  | .environment .CALLDATALOAD,.lit p :: _ => .input p.toNat other
  | .expression f,xs => (Word.fold f xs).getD (.param other)
  | .state .memoryLoad,p :: _ => (Cells.load cs p).getD (.param other)
  | _,_ => .param other

/-- A write at an unresolved address may overlap every tracked word. A call
    can replace bytes in its caller output window. -/
def Frame.nextCells {α β} (s : Frame α β) (act : Action) (args : List (Word α β)) : Cells α β :=
  match act,args with
  | .state .memoryStore,p :: v :: _ => Cells.store s.cells p v
  | .state .memoryStore,_ | .state .memoryByte,_ | .state .memoryCopy,_ => []
  | .environment .CALLDATACOPY,_ | .environment .CODECOPY,_ | .environment .EXTCODECOPY,_
  | .environment .RETURNDATACOPY,_ => []
  | .system op,_ => ((CallWindows.ofArgs op args).map fun w => s.cells.outside w.output).getD []
  | _,_ => s.cells

def Frame.transfer {α β} (s : Frame α β) (i : Instruction) (other : α) (sender : β) : Frame α β :=
  let port := i.specialize s.stack
  let cs := s.nextCells i.action port.inputs
  match i.action with
  | .checkpoint _ => ⟨port.parallel.getD [],cs⟩
  | _ =>
    let stack := if i.produced == 1 then resultWord i.action port.inputs s.cells other sender :: port.remaining
      else port.remaining
    ⟨stack,cs⟩

def Frame.rule {α β} (s : Frame α β) (i : Instruction) : Rule := Id.run do
  let args := s.args i
  let at_ := fun (j : Nat) => (args[j]?.bind Word.number).map (·.toNat)
  if i.action == .state .memoryLoad then
    if let some p := at_ 0 then
      if let some w := Cells.find s.cells p then return {word := some (w.operand p),offset := some p}
  if i.action matches .hash | .log _ | .system .RETURN | .system .REVERT then
    if let p :: n :: _ := args then
      if let some words := Cells.words s.cells p n then
        let start := (at_ 0).getD 0
        return {
          bytes := some (wordOperands start words)
          offset := at_ 0, size := at_ 1}
  if i.action == .state .memoryStore then
    let stored := args[1]?.bind fun w => match w with
      | .param _ => none
      | _ => some (w.operand 0)
    return {offset := at_ 0,stored}

  if let .system op := i.action then return {call := CallWindows.ofArgs op args}
  if let .expression f := i.action then
    if let some v := Word.fold f args then
      return {word := some (v.operand 0)}
  return {}

/-- A back edge widens large numerical inductions. Return labels remain
    distinct. Forgetting a literal changes its type, never its SSA value. -/
def Word.widen {α β} (labels : Targets) (forget : UInt256 → α) (w : Word α β) : Word α β :=
  match w with
  | .lit v =>
    if labels.accepts v.toNat || v.toNat ≤ 128 then w else .param (forget v)
  | _ => w

def Frame.edge {α β} (s : Frame α β) (labels : Targets) (fromPC toPC : Nat) (forget : UInt256 → α) : Frame α β :=
  if fromPC < toPC then s else
    ⟨s.stack.map (Word.widen labels forget),
     (s.cells.filter (·.offset ≤ 128)).map fun c => {c with value := c.value.widen labels forget}⟩

end Decompiler.IR.Flow
