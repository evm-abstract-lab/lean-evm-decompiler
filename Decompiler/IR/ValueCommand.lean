import Decompiler.IR.ValueTransfer
import Decompiler.IR.MemoryOp
import Decompiler.IR.BufferOp

namespace Decompiler.IR.Flow
open EvmSemantics EVM

inductive Event where
  | bind (v : BoundWord)
  | load (p : BoundWord)
  | store (p v : BoundWord)
  | hash (p n : BoundWord)
  | log (p n : BoundWord) (fields : Array UInt256)
  | finish (kind : HaltKind) (p n : BoundWord)
  | native (cmd : MemoryCommand)

def Event.erase : Event → MemoryCommand
  | .bind v => .bind v.raw
  | .load p => .load p.raw.toNat
  | .store p v => .store p.raw.toNat v.raw
  | .hash p n => .hash p.raw.toNat n.raw.toNat
  | .log p n fields => .log p.raw.toNat n.raw.toNat fields
  | .finish kind p n => .finish kind p.raw.toNat n.raw.toNat
  | .native cmd => cmd

/-- Only static literals, immutable inputs and already bound SSA words reach
    this stage. No concrete machine value is reclassified as a guessed literal. -/
def localEvent (op : LocalOp) (caller : AccountAddress) (args : List BoundWord) (c : MemoryCommand) : Event :=
  match op,c,args with
  | .literal w,.bind _,_ => .bind (.lit w)
  | .caller,.bind _,_ => .bind (.caller caller)
  | .callvalue,.bind v,_ => .bind (.payment v)
  | .calldataLoad,.bind v,.lit off :: _ => .bind (.input off.toNat v)
  | .scalar f,.bind v,xs => .bind ((Word.fold f xs).getD (.param v))
  | .load,.load _,p :: _ => .load p
  | .store,.store ..,p :: v :: _ => .store p v
  | .hash,.hash ..,p :: n :: _ => .hash p n
  | _,_,_ => .native c

def bufferEvent (op : BufferOp) (args : List BoundWord) (c : MemoryCommand) : Event :=
  match op,c,args with
  | .log _,.log _ _ fields,p :: n :: _ => .log p n fields
  | .finish _,.finish kind _ _,p :: n :: _ => .finish kind p n
  | _,_,_ => .native c

end Decompiler.IR.Flow
