import Decompiler.High.Outline.GuardedFailure
import Decompiler.High.Outline.ReplyChoice

/-!
After a successful first check the decision produces two words and
a branch flag. Pay the last check’s prices before returning the
original triple. The caller evaluates exactly that check.
-/
namespace Decompiler.High.Outline.Guarded
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

variable {d d' : Document} {s : State} {q : Scope} {x y z : Locals} {a b flag : Scalar}
  {ks ls : List Kont} {u v : Expr} {p : Site} {ns : List Nat} {err : Nat}

private theorem matched (t : Slots) (n : Nat) :
    Reads (afterNames t n) (t.values a b flag ++ x) (localWords n a b flag ++ z) := by
  intro i j hit
  simp only [afterNames,List.lookup] at hit
  by_cases first : i = t.a
  · subst i
    simp at hit
    subst j
    exact ⟨by simp [afterNames],a,by simp [Slots.values],by simp [localWords]⟩
  · rw [beq_eq_false_iff_ne.mpr first] at hit
    by_cases second : i = t.b
    · subst i
      simp at hit
      subst j
      exact ⟨by simp [afterNames],b,
        by simp [Slots.values,List.lookup,beq_eq_false_iff_ne.mpr first],
        by simp [localWords,List.lookup,beq_eq_false_iff_ne.mpr (Nat.succ_ne_self n)]⟩
    · rw [beq_eq_false_iff_ne.mpr second] at hit; contradiction

theorem Compiled.zero (c : Compiled p ns) (s : State) :
    readTerm (image s true) (p.slots.values (.uint 0) (.uint 0) (.boolean false) ++ y) p.after =
      some (.boolean false) := by
  have eq := c.back.equal (m := s.memory) (matched (x := y) (z := [])
    (a := .uint 0) (b := .uint 0) (flag := .boolean false) p.slots ns.length) (by simp)
  rw [List.append_nil] at eq
  exact eq.trans c.rejects

private theorem returned (c : Compiled p ns) (live : s.isDone = false) :
    Silent d (machine s (localWords ns.length a b flag ++ z) ks (.eval c.output))
      (machine s (localWords ns.length a b flag ++ z) ks
        (.values [a,b,flag])) := by
  let n := ns.length
  let env := localWords n a b flag ++ z
  have getA : env.lookup n = some a := by simp [env,localWords]
  have getB : env.lookup (n+1) = some b := by
    simp [env,localWords,List.lookup,beq_eq_false_iff_ne.mpr (Nat.succ_ne_self n)]
  have getC : env.lookup (n+2) = some flag := by
    simp [env,localWords,List.lookup,beq_eq_false_iff_ne.mpr (by omega : n+2 ≠ n),
      beq_eq_false_iff_ne.mpr (by omega : n+2 ≠ n+1)]
  let args := [Expr.var n,.var (n+1),.var (n+2)]
  have pure : simpleList (n+3) args = true := by
    simp [args,simpleList,admissibleList,admissible]
  have got : computeList env args = some [a,b,flag] := by
    simp only [args,computeList,readTerms,readTerm,getA,getB,getC]
    rfl
  exact ReplyBuffer.tupleValues live pure got

private theorem finish (c : Compiled p ns) (live : s.isDone = false)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (stable : Chooses p y false) (found : d'.functions.find? (·.name == err) = some (c.errors err)) (a b flag : Scalar) :
    let xs := p.slots.values a b flag
    let env := localWords ns.length a b flag ++ z
    Pair d d' (Resume q (p.slots.next q) x y ks ls u v)
      (machine s (xs++x) (.next u::.pop xs.length::ks) (.eval p.right))
      (machine s env (.pop 3::.restore y::p.bind err v::ls) (.eval c.output)) := by
  intro xs env
  let left := Kont.next u::.pop xs.length::ks
  let rest := Kont.choose (.literal .unit) p.second.source::left
  let right := Kont.pop 3::.restore y::p.bind err v::ls
  have choose : d.step (machine s (xs++x) left (.eval p.right)) =
      some (machine s (xs++x) rest (.eval p.after),[]) := by rw [step_live live]; rfl
  apply before (.one choose) ⟨0,.nil _⟩
  have evaluated := evaluateWith (d := d) true (xs++x) rest live p.after c.back.source
  have same : readTerm (image s true) (xs++x) p.after = compute env c.back.term :=
    c.back.equal (m := s.memory) (matched p.slots ns.length) (by simp)
  have again : readTerm (image s true) (xs++y) p.after = compute env c.back.term :=
    c.back.equal (m := s.memory) (matched p.slots ns.length) (by simp)
  rw [same] at evaluated
  cases result : compute env c.back.term with
  | none =>
    rw [result] at evaluated
    obtain ⟨_,steps,running,stuck⟩ := evaluated
    exact ⟨_,_,steps,⟨0,.nil _⟩,running,live,.stuck stuck⟩
  | some w =>
    rw [result] at evaluated
    apply before evaluated (returned (d := d') (ks := right) (a := a) (b := b)
      (flag := flag) (z := z) c live)
    cases w <;> try exact stuck (by exact live) (by exact live) (by rw [step_live live]; rfl)
    case boolean ok =>
      cases ok
      · have no : d.step (machine s (xs++x) rest (.values [.boolean false])) =
          some (machine s (xs++x) left (.eval p.second.source),[]) := by rw [step_live live]; rfl
        exact before (.one no) (returnFromWith live _ 0 [3]) (c.reject false live stable found a b flag (again.trans result))
      · have yes : d.step (machine s (xs++x) rest (.values [.boolean true])) =
          some (machine s (xs++x) left (.eval (.literal .unit)),[]) := by rw [step_live live]; rfl
        exact before (.one yes) (returnFromWith live _ 0 [3]) (c.pass active clean live a b flag (again.trans result))

theorem Compiled.after (c : Compiled p ns) (live : s.isDone = false)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (stable : Chooses p y false) (found : d'.functions.find? (·.name == err) = some (c.errors err)) (a b flag : Scalar) :
    let xs := p.slots.values a b flag
    let env := localWords ns.length a b flag ++ z
    Pair d d' (Resume q (p.slots.next q) x y ks ls u v)
      (machine s (xs++x) (.pop xs.length::ks) (.eval (p.resume u)))
      (machine s env (.pop 3::.restore y::p.bind err v::ls) (.eval c.last)) := by
  intro xs env
  have start : d.step (machine s (xs++x) (.pop xs.length::ks) (.eval (p.resume u))) =
      some (machine s (xs++x) (.next u::.pop xs.length::ks) (.eval p.back),[]) := by
    rw [step_live live]; rfl
  apply before (.one start) ⟨0,.nil _⟩
  apply c.bill.run (m := s.memory) (matched p.slots ns.length) live
  intro t ready same
  rw [← same,show withMemory t t.memory = t from rfl]
  exact finish c ready active clean stable found a b flag

end Decompiler.High.Outline.Guarded
