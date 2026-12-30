import Decompiler.High.Outline.ReplyBuffer
import Decompiler.High.Outline.ReplySize
import Decompiler.High.Outline.ReplyCells
import Decompiler.High.Outline.ReplyFees

namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Simplify Flow DecompilerBase.Structured

theorem tupleValues {d : Document} {s : State} {x : Locals} {a : List Kont}
    {es : List EvmLang.High.Expr} {vs : List Scalar} {limit : Nat}
    (live : s.isDone = false) (ok : simpleList limit es = true) (read : computeList x es = some vs) :
    Silent d (machine s x a (.eval (.tuple es))) (machine s x a (.values vs)) := by
  have args := evaluateList (d := d) false x a live .tuple [] es ok
  change Arrives _ _ ((computeList x es).map _) at args
  rw [read] at args
  refine (silentStep live rfl).then (Silent.then args (silentStep live ?_))
  simp only [transition,List.append_nil,List.reverse_reverse]
  rfl

/-- Both arms return two words to the caller. The helper also returns
    the source memory image for the caller to install. -/
theorem doneTuple {s : State} {x y : Locals} {n ptr : UInt256}
    {es fs : List EvmLang.High.Expr} {l r : Nat}
    (src : simpleList l es = true) (dst : simpleList r fs = true)
    (left : computeList x es = some [.uint n,.uint ptr])
    (right : computeList y fs = some [.uint n,.uint ptr,contents s.memory]) :
    Together s x y (.tuple es) (.tuple fs) (Done n ptr) := by
  intro d d' buf pc a b R live top after
  exact before (tupleValues live src left) (tupleValues (s := held s buf pc) live dst right)
    (after live top ⟨rfl,rfl⟩)

theorem doneWords {s : State} {x y : Locals} {i j : Nat} {n ptr : UInt256}
    (left : x.lookup i = some (.uint n)) (address : x.lookup j = some (.uint ptr))
    (right : y.lookup 0 = some (.uint n)) (arg : y.lookup 3 = some (.uint ptr))
    (out : y.lookup 10 = some (contents s.memory)) :
    Together s x y (.tuple [.var i,.var j]) (.tuple [.var 0,.var 3,.var 10]) (Done n ptr) := by
  apply doneTuple (l := i+j+1) (r := 11)
  · simp [simpleList,admissibleList,admissible]
    omega
  · rfl
  · simp only [computeList,readTerms,readTerm,left,address]
    rfl
  · simp only [computeList,readTerms,readTerm,right,arg,out]
    rfl

/-- The guard tests the sampled word even if the byte count wrapped. -/
theorem selectReply {d : Document} {s : State} {x : Locals} {a : List Kont}
    {u v : EvmLang.High.Expr} {i : Nat} {n : UInt256}
    (live : s.isDone = false) (read : x.lookup i = some (.uint n)) :
    Silent d (machine s x a (.eval (.branch (check i) u v)))
      (machine s x a (.eval (if n == 0 then u else v))) := by
  have ok : simple (i+1) (check i) = true := by
    simp [simple,admissible,admissibleList,show unaryOutput "==" [] = true from rfl]
  have value : compute x (check i) = some (.boolean (n == 0)) := by
    simp only [compute,readTerm,readTerms,read]
    rfl
  have test := evaluate (d := d) x (.choose u v::a) live (check i) ok
  rw [value] at test
  exact (silentStep live rfl).then (Silent.then test (silentStep live rfl))

/-- Pay the test fees before selecting an arm. Only a zero sample pays
    the empty-arm fees and returns the original image with the absent pointer. -/
theorem choice (i : Nat) (c : Costs)
    (produce : ∀ {t : State} {x y : Locals} {n : UInt256},
      UInt256.ofNat t.returnData.size = n → x.lookup i = some (.uint n) →
      y.lookup 0 = some (.uint n) → y.lookup 1 = some (contents t.memory) →
      y.lookup 2 = some (contents t.returnData) →
      Together t x y (payload i c) (build c) (Done n (cursor t)))
    {s : State} {x y : Locals} {n : UInt256} (len : UInt256.ofNat s.returnData.size = n)
    (left : x.lookup i = some (.uint n)) (right : y.lookup 0 = some (.uint n))
    (buf : y.lookup 1 = some (contents s.memory)) (data : y.lookup 2 = some (contents s.returnData)) :
    Together s x y (sourceChoice i c) (body c) (Done n (if n == 0 then c.absent else cursor s)) := by
  intro d d' saved pc a b R live top after
  unfold sourceChoice body
  apply Bills.enter (Bills.fixed c.test) live top
  intro t active clear mem reply
  apply before (selectReply active left) (selectReply (s := held t saved pc) active right)
  by_cases zero : (n == 0) = true
  · simp only [ite_eq_left zero] at after ⊢
    apply Bills.enter (Bills.fixed c.empty) active clear
    intro z running empty kept _
    refine doneTuple (l := i+1) (r := 2) (n := n) (ptr := c.absent) ?_ rfl ?_ ?_ running empty after
    · simp [simpleList,admissibleList,admissible]
    · simp only [computeList,readTerms,readTerm,left]
      rfl
    · simp only [computeList,readTerms,readTerm,right,buf,kept,mem]
      rfl
  · simp only [ite_eq_right zero] at after ⊢
    rw [show cursor s = cursor t by simp only [cursor,mem]] at after
    exact produce (t := t) (by rw [reply,len]) left right
      (by rw [mem]; exact buf) (by rw [reply]; exact data) active clear after

end Decompiler.High.Outline.ReplyBuffer
