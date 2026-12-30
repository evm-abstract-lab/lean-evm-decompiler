import Decompiler.High.Outline.ChoiceValues

namespace Decompiler.High.Outline.ImageChoice
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

variable {d d' : Document} {s : State} {q : Scope} {x y z : Locals}
  {a b : List Kont} {u v : Expr} {ns : List Nat} {p : Site}

/-- A branch is chosen before any charge or byte operation in either
    arm. Both choices return to exactly the same caller continuation. -/
private theorem choose (c : Compiled p ns) (out : Destination)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true) (live : s.isDone = false)
    (matched : Matches (initial ns) x z s.memory)
    (yes : out.count = p.yes.values.length) (no : out.count = p.no.values.length) :
    Pair d d' (Resume q (out.next q) x y a b u v)
      (machine s x (out.left u a) (.eval p.source))
      (machine s z (.restore y::out.right v b) (.eval c.body)) := by
  let left := out.left u a
  let right := Kont.restore y::out.right v b
  have first : d.step (machine s x left (.eval p.source)) =
      some (machine s x (.choose p.yes.source p.no.source::left) (.eval p.test),[]) := by
    rw [step_live live]; rfl
  have second : d'.step (machine s z right (.eval c.body)) =
      some (machine s z (.choose c.yes.body c.no.body::right) (.eval c.test.term),[]) := by
    rw [step_live live]; rfl
  apply before (.one first) (.one second)
  apply termValue (m := s.memory) live matched.lookup (fun _ => matched.buffer rfl) c.test
  intro w
  rw [show withMemory s s.memory = s from rfl]
  cases w <;> try exact stuck (by exact live) (by exact live) (by rw [step_live live]; rfl)
  case boolean flag =>
    cases flag
    · apply before _ _ (c.no.run out active clean live matched no) <;>
        apply Silent.one <;> rw [step_live live] <;> rfl
    · apply before _ _ (c.yes.run out active clean live matched yes) <;>
        apply Silent.one <;> rw [step_live live] <;> rfl

theorem Compiled.share {fs : List Fee} {f : Func} (c : Compiled p ns) (out : Destination)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (yes : out.count = p.yes.values.length) (no : out.count = p.no.values.length)
    (known : ∀ n ∈ ns, q.visible n = true) (bill : fs.all q.keepFee = true)
    (found : q.table.find? (·.name == f.name) = some f)
    (params : f.params.map Prod.fst = 0 :: List.range' 1 ns.length)
    (body : f.body = c.body) (u v : Expr) :
    Fragment q (out.next q) (out.source (Meters fs p.source) u)
      (out.install (call f.name fs .buffer ns) v) u v where
  statement := by cases out <;> rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    obtain ⟨words,original,actual⟩ := capture active clean agree known
    let left := machine s x (out.left u a) (.eval (Meters fs p.source))
    let right := machine s y (gather f.name ns (out.right v b)) (.eval (Meters fs .buffer))
    have begin : d.step (machine s x a (.eval (out.source (Meters fs p.source) u))) =
        some (left,[]) := by cases out <;> rw [step_live live] <;> rfl
    have start : Segment (language d') (Prepared s y b
        (out.install (call f.name fs .buffer ns) v) pre) [] right := out.enter live pre
    have paired : Pair d d' (Resume q (out.next q) x y a b u v) left right := by
      apply firstPrices live agree bill
      intro t ready
      have entered := invoke (d := d') (b := out.right v b) ready actual params
        (by rw [← table]; exact found)
      rw [body] at entered
      exact before ⟨0,.nil _⟩ entered (choose c out active clean ready (initial_matches _ original) yes no)
    obtain ⟨l,r,⟨_,ls⟩,⟨n,rs⟩,result⟩ := paired
    obtain ⟨m,path⟩ := start
    exact ⟨l,r,⟨_,Steps.cons begin ls⟩,⟨n+m,by simpa only [Nat.add_succ,List.nil_append] using path.append rs⟩,result⟩

end Decompiler.High.Outline.ImageChoice
