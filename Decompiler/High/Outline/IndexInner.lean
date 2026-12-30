import Decompiler.High.Outline.IndexRun
import Decompiler.High.Outline.IndexEntry

namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

open private storeImage Decompiler.High.Outline.returned from Decompiler.High.Outline.Return

/-- Keep the two helper results local to the right-hand side. Only the
    original scalar reaches the enclosing expression. -/
def inside (n id : Nat) (ns : List Nat) :=
  Expr.bind false [some n,some (n+1)] (.invoke id (.buffer::ns.map Expr.var))
    (.seq (.setBuffer (.var (n+1))) (.var n))

private def innerFrame (n : Nat) : Kont :=
  .bind [some n,some (n+1)] (.seq (.setBuffer (.var (n+1))) (.var n))

private theorem finishInner {d : Document} {s : State} {y z : Locals} {b : List Kont}
    (live : s.isDone = false) (n : Nat) (w : Scalar) (mem : ByteArray) :
    Silent d (machine s z (.restore y::innerFrame n::b) (.values [w,contents mem]))
      (machine (withMemory s mem) y b (.values [w])) := by
  let env : Locals := (n,w)::(n+1,contents mem)::y
  have image : env.lookup (n+1) = some (contents mem) := by
    simp [env,List.lookup,beq_eq_false_iff_ne.mpr (Nat.succ_ne_self n)]
  have word : select env [n] = some [w] := by
    rw [select_cons,show env.lookup n = some w by simp [env,List.lookup]]
    rfl
  have active : (withMemory s mem).isDone = false := live
  apply (returnFrom live _ 0).then
  refine (Silent.one ?_).then ((storeImage live image).then
    ((Decompiler.High.Outline.returned (a := .pop 2::b) active word).then (.one ?_)))
  · rw [step_live live]; rfl
  · rw [step_live active]; rfl

/-- The temporary names may shadow caller locals. Captures are evaluated
    before the binding and both locals are dropped on return. -/
theorem Lowered.share {q : Scope} {p : Site} {ns : List Nat} (t : Lowered p ns)
    (id : Nat) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (known : ∀ n ∈ ns, q.visible n = true)
    (found : q.table.find? (·.name == id) = some (t.declaration id))
    (u v : Expr) : Fragment q q p.source (inside p.index id ns) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    obtain ⟨values,original,actual⟩ := capture active clean agree known
    have inputs := initial_matches s.memory original
    have params : (t.declaration id).params.map Prod.fst = 0 :: List.range' 1 ns.length := by
      simp [Lowered.declaration,Parameters.signature,Parameters.others,Function.comp_def]
    let ks := innerFrame p.index::b
    have start : Segment (language d') (Prepared s y b (inside p.index id ns) pre) []
        (machine s y (gather id ns ks) (.eval .buffer)) :=
      Outline.enter (prices := []) (head := .buffer) live pre
    have call := Outline.invoke (d := d') (b := ks) (f := t.declaration id) live actual params
      (by rw [← table]; exact found)
    have target := call.then (enterNew true live (cursor ns) p.seed t.condition t.payload _ _ s.memory (inputs.buffer rfl))
    obtain ⟨_ | n,source⟩ := enterOld (d := d) live p.index p.seed p.rhs x a
    · cases source
    obtain ⟨m,entry⟩ := start
    obtain ⟨k,body⟩ := target
    refine ⟨_,_,⟨n,source⟩,⟨k+m,entry.append body⟩,live,live,.success (.repeats (t.run true live inputs ?_))⟩
    intro doc doc' state running w mem
    exact ⟨_,_,⟨0,.nil _⟩,finishInner running p.index w mem,running,running,.success (.inr .returned)⟩

end Decompiler.High.Outline.IndexLoop
