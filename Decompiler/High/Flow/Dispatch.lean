import Decompiler.High.Flow.Predicate
import Decompiler.High.Flow.Calldata
import Decompiler.High.Flow.BoundsArithmetic

/-!
Only try a specialized recognizer where it can possibly succeed. Each
omitted case below reduces to failure in the actual recognizer. A change
to its supported operations must therefore keep the filter up to date.
-/
namespace Decompiler.High.Flow
open EvmSemantics EVM
open Dispatcher (Valid)

@[inline] def branchCandidate : Operation → Bool
  | .ISZERO | .XOR | .SUB | .EQ | .LT | .GT => true
  | _ => false

@[inline] def loadCandidate : Operation → Bool
  | .CALLDATALOAD | .ADD | .MUL => true
  | _ => false

@[inline] def comparisonCandidate : Operation → Bool
  | .CompBit _ => true
  | _ => false

theorem Predicate.notCandidate {src} (graph : SourceInfo src) (pc : UInt256) (op : Operation)
    (slots : List Arg) (miss : branchCandidate op = false) :
    Predicate.recognize graph pc op slots = none := by
  cases op <;> try rfl
  case StopArith kind => cases kind <;> first | rfl | contradiction
  case CompBit kind => cases kind <;> first | rfl | contradiction

theorem Calldata.notCandidate (src : ByteArray) (pc : UInt256) (op : Operation)
    (slots : List Arg) (id : Nat) (miss : loadCandidate op = false) :
    Calldata.recognize src pc op slots id = none := by
  cases op <;> try rfl
  case StopArith kind => cases kind <;> first | rfl | contradiction
  case Env kind => cases kind <;> first | rfl | contradiction

theorem Bounds.notComparison {src pc op} (port : Option Port) (slots : List Arg)
    (site : Valid src pc op none) (miss : comparisonCandidate op = false) :
    Bounds.fixedComparison? (port := port) slots site = none := by
  cases op <;> first | rfl | contradiction

end Decompiler.High.Flow
