import Decompiler.High.Flow.Message

/-! Actual stack order and view positions of a CALL-family request. -/
namespace Decompiler.High.Track.Transfer
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow

structure Params where
  gas : UInt256
  target : UInt256
  amount : UInt256
  i : UInt256
  n : UInt256
  o : UInt256
  size : UInt256

def Params.words (a : Params) : Message → List UInt256
  | .call | .callcode => [a.gas,a.target,a.amount,a.i,a.n,a.o,a.size]
  | .staticCall | .delegate => [a.gas,a.target,a.i,a.n,a.o,a.size]

theorem Params.length (a : Params) (k : Message) : (a.words k).length = k.op.popArity := by
  cases k <;> rfl

theorem Params.output (a : Params) (k : Message) :
    Message.output (a.words k) = (a.o.toNat,a.size.toNat) := by cases k <;> rfl

def Params.views (a : Params) (vs : List Scalar) : Prop :=
  vs.reverse.take 2 = [.view a.o a.size,.view a.i a.n]

def recognize : String → Option Message
  | "evm.call_into" => some .call
  | "evm.callcode_into" => some .callcode
  | "evm.staticcall_into" => some .staticCall
  | "evm.delegatecall_into" => some .delegate
  | _ => none

end Decompiler.High.Track.Transfer
