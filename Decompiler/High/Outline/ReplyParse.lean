import Decompiler.High.Outline.ReplyBuffer

namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Simplify Flow DecompilerBase.Structured

def amounts (fs : List Fee) : List Nat :=
  fs.filterMap fun | .fixed n => some n | _ => none

/-- Reject unrelated bindings before inspecting the choice. The proposal
    leaves the positions and operands of dynamic fees to the equality check. -/
def propose? (n : Nat) (first second : EvmLang.High.Expr) : Option Site := do
  let .meter fs (.apply "evm.returndatasize" [] []) := first | none
  let .meter test (.branch _ (.meter empty (.tuple [_,.literal (.uint absent)])) rest) := second | none
  let .bind _ _ (.meter cursor _) (.bind _ _ (.meter sample _) rest) := rest | none
  let .seq (.meter alloc _) (.bind _ _ _ (.seq (.meter hdr _) rest)) := rest | none
  let .bind _ _ _ (.bind _ _ (.meter offset _) (.seq _ (.meter last _))) := rest | none
  return ⟨n,fs,⟨amounts test,amounts empty,amounts cursor,amounts sample,
    amounts alloc,amounts hdr,amounts offset,amounts last,absent⟩⟩

/-- Certify just the two right-hand sides, independently of the continuation. -/
def parse? (n : Nat) (first second : EvmLang.High.Expr) : Option Site :=
  (propose? n first second).filter fun p =>
    decide (p.localId = n ∧ first = .meter p.prefixFees lengthRead ∧
      second = sourceChoice n p.costs)

theorem parsed {n first second p} (hit : parse? n first second = some p)
    (v : EvmLang.High.Expr) :
    p.source v = .bind false [some n] first (.bind false (oldNames n) second v) := by
  obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true (Option.filter_eq_some_iff.mp hit).2
  rfl

theorem recognizes (p : Site) :
    parse? p.localId (.meter p.prefixFees lengthRead) (sourceChoice p.localId p.costs) = some p := by
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_,decide_eq_true ⟨rfl,rfl,rfl⟩⟩
  simp [propose?,lengthRead,sourceChoice,payload,localBind,commit,num,amounts,fixed,
    List.filterMap_append,List.filterMap_map,Function.comp_def,cursorFee,storeFee]

end Decompiler.High.Outline.ReplyBuffer
