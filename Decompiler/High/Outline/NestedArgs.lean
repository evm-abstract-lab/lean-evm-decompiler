import Decompiler.High.Outline.Nested

namespace Decompiler.High.Outline.Nested
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open private ImageChoice.Destination.reload from Decompiler.High.Outline.ChoiceDeliver
open private Selection.enter from Decompiler.High.Outline.Selection

variable {p : Site} {d : Document} {s : State} {x y z xs : Locals}
  {m : ByteArray} {vs : List Scalar} {u : Expr} {a : List Kont} {id : Nat}

private theorem readFront (p : Site) (m : ByteArray) (read : select x p.inputs = some vs) :
    ∃ ws, select x p.args = some ws ∧
      select (capturedEnv p.inputs vs m) p.inner = some (contents m::ws) := by
  unfold select Site.inputs at read
  rw [List.mapM_append] at read
  simp only [bind,Option.bind_eq_some_iff] at read
  obtain ⟨ws,left,tail,_,final⟩ := read
  cases final
  refine ⟨ws,left,?_⟩
  have size : p.args.length = ws.length := select_length left
  let more := (List.range' (1+1*p.args.length) p.extra.length).zip tail
  have equal : capturedEnv p.inputs (ws++tail) m = p.inner.zip (contents m::ws) ++ more := by
    unfold capturedEnv Site.inputs Site.inner more
    rw [List.length_append,← List.range'_append,List.zip_append (by simpa using size),
      List.range'_succ (s := 0)]
    rfl
  rw [equal]
  exact ImageChoice.Destination.reload (List.nodup_range' 1) (by simp [Site.inner,size])

theorem Compiled.enter (c : Compiled p) (live : s.isDone = false)
    (read : select x p.inputs = some vs)
    (present : d.functions.find? (·.name == id) = some (c.producer id)) :
    ∃ env, Matches (initial p.args) x env s.memory ∧
      Silent d (machine s (capturedEnv p.inputs vs s.memory) a (.eval (p.invoke id)))
        (machine s env (.restore (capturedEnv p.inputs vs s.memory)::a)
          (.eval (c.producer id).body)) := by
  obtain ⟨values,first,loaded⟩ := readFront p s.memory read
  let args := contents s.memory::values
  have params : (c.producer id).params.map Prod.fst = List.range' 0 p.inner.length := by
    simp [Compiled.producer,Parameters.signature,Parameters.others,Site.inner,List.range'_succ,
      List.map_map,Function.comp_def]
  have steps := Selection.enter (f := c.producer id) (d := d) (b := a) live loaded params present
  have equal : scalarEnv p.inner args = capturedEnv p.args values s.memory := by
    simp [scalarEnv,Site.inner,args,List.range'_succ,capturedEnv]
  refine ⟨_,initial_matches s.memory first,?_⟩
  rw [show scalarEnv p.inner (contents s.memory::values) = _ from equal] at steps
  apply Silent.then _ steps
  apply Silent.one
  rw [step_live live]
  rfl

def passed (p : Site) (w : Scalar) (m : ByteArray) (z : Locals) :=
  (p.fresh,w)::(p.fresh+1,contents m)::z

/-- The consumer can read the returned word, the producer image and
    the unshadowed captures. No other producer local is in scope. -/
theorem Compiled.matchesAfter (c : Compiled p)
    (start : Matches (initial p.inputs) x z s.memory)
    (bound : xs.map Prod.fst = boundNames p.front) {w : Scalar}
    (got : (xs++x).lookup p.word = some w) :
    Matches p.seed (xs++x) (passed p w m z) m where
  buffer := by
    intro _
    simp [Site.seed,Names.save,Names.write,passed,Site.fresh,List.lookup,
      beq_eq_false_iff_ne.mpr (Nat.succ_ne_self _)]
  bound := by simp [Site.seed,Names.write]
  lookup := by
    intro i j hit
    change ((p.word,p.fresh)::(initial p.inputs).refs).lookup i = _ at hit
    by_cases eq : i = p.word
    · subst i
      simp at hit
      subst j
      exact ⟨by simp [Site.seed,Names.save,Names.write,Site.fresh]; omega,w,got,by simp [passed]⟩
    simp only [List.lookup,beq_eq_false_iff_ne.mpr eq] at hit
    obtain ⟨small,val,old,assigned⟩ := start.lookup i j hit
    have known : i ∈ p.inputs := by
      by_contra missing
      have no : (initial p.inputs).refs.lookup i = none := by
        apply List.lookup_eq_none_iff.mpr
        intro item mem
        have used : item.1 ∈ p.inputs := (List.of_mem_zip mem).1
        exact bne_iff_ne.mpr (fun h => missing (h.symm ▸ used))
      rw [no] at hit
      contradiction
    have miss : i ∉ xs.map Prod.fst := by rw [bound]; exact c.clean i known
    have less : j < p.fresh := small
    refine ⟨Nat.lt_succ_of_lt (Nat.lt_succ_of_lt less),val,(outside miss x).trans old,?_⟩
    simp [passed,List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less),
      beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_of_lt less)),assigned]

end Decompiler.High.Outline.Nested
