import Decompiler.High.Outline.ReplyBuffer
import Decompiler.High.Outline.ReplySize

namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Simplify Flow DecompilerBase.Structured

open private storeImage from Decompiler.High.Outline.Return

/-- The caller installs the returned image through the original sample's
    slot. Only the length and pointer remain visible to the successor. -/
theorem finish {q : Simplify.Scope} {s : State} {x y : Locals} {a b : List Kont}
    {d d' : Document} {u v : EvmLang.High.Expr}
    (p : Site) (live : s.isDone = false) (top : s.callStack = [])
    (active : q.tracks = true) (clean : q.subst.isEmpty = true)
    (n ptr : UInt256) (buf : ByteArray) (pc : UInt256) (env : Locals) :
    Pair d d' (Resume q (p.next q) x y a b u v)
      (machine s ((p.localId,.uint n)::x) (.bind (oldNames p.localId) u::.pop 1::a)
        (.values [.uint n,.uint ptr]))
      (machine (held s buf pc) env (.restore y::afterCall p.localId v::b)
        (.values [.uint n,.uint ptr,contents s.memory])) := by
  let i := p.localId
  let xs : Locals := [(i+1,.uint n),(i+2,.uint ptr),(i,.uint n)]
  let ys : Locals := [(i+1,.uint n),(i+2,.uint ptr),(i,contents s.memory)]
  have ext : Extension q (p.next q) xs ys := by
    refine restored (bound := [i+1,i+2,i]) (live := [i+1,i+2]) active clean rfl
      (fun _ mem => mem) ?_ (by simp)
    intro k mem
    simp at mem
    rcases mem with rfl | rfl <;>
      simp (disch := omega) [xs,ys,List.lookup,beq_eq_false_iff_ne.mpr]
  have read : (ys++y).lookup i = some (contents s.memory) := by
    simp (disch := omega) [ys,List.lookup,beq_eq_false_iff_ne.mpr]
  have running : (held s buf pc).isDone = false := live
  have install := storeImage (d := d') (b := .pop 3::b) (v := v) running read
  rw [show withMemory (held s buf pc) s.memory = raw s pc [] from rfl] at install
  refine ⟨machine s (xs++x) (.pop 2::.pop 1::a) (.eval u),_,.one ?_,
    (returnFrom running _ 0).then ((Silent.one ?_).then install),
    live,live,.success (.assembled 2 1 pc ext rfl top)⟩
  · rw [step_live live]
    rfl
  · rw [step_live running]
    rfl

end Decompiler.High.Outline.ReplyBuffer
