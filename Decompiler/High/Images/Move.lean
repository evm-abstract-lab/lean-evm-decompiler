import Decompiler.High.Images.Relation

namespace Decompiler.High.Images
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

variable {h : Bool} {d : Document} {s t : State} {a b : List Kont}
  {u v : Expr} {x : Locals}

theorem start (stack : Stack d false a b) (term : Edit d false u v) :
    Advances d (machine s x a (.start u)) (machine s x b (.start v)) := by
  cases live : s.isDone with
  | true => exact Advances.inactive live
  | false =>
    cases active : precompileActive s with
    | false =>
      apply Advances.both live live (es := []) _ _ (.eval (s := s) (x := x) .same stack term)
      all_goals simp only [transition,active,Bool.false_eq_true,ite_false]; rfl
    | true =>
      cases answer : dispatchPrecompile s with
      | none =>
        apply Advances.stuck
        rw [step_live live]
        simp [transition,active,answer]
      | some pair =>
        obtain ⟨r,es⟩ := pair
        apply Advances.both live live (es := es) _ _ (.values (s := r) (x := x) (vs := []) .same stack)
        all_goals simp [transition,active,answer]

theorem runLoop {l r} (st : States h s t) (stack : Stack d h a b) (loop : Mode d h l r) :
    Advances d (machine s x a (.runLoop l)) (machine t x b (.runLoop r)) := by
  cases live : s.isDone with
  | true => exact Advances.inactive live
  | false =>
    have rt := st.done.symm.trans live
    cases loop with
    | body e =>
      exact Advances.both live rt rfl rfl
        (.eval (x := x) st (.push (.boundary (.body e)) stack) e)
    | @range n i m u v e =>
      by_cases cmp : i < m
      · apply Advances.both live rt (es := []) _ _
          (.eval (x := (n,.uint (.ofNat i))::x) st
            (.push (.pop (n := 1)) (.push (.boundary (.range (n := n) (i := i+1) (m := m) e)) stack)) e)
        all_goals simp [transition,cmp]; rfl
      · apply Advances.both live rt (es := []) _ _ (.values (x := x) (vs := [.unit]) st stack)
        all_goals simp [transition,cmp]; rfl

theorem transfer {vs} (st : States h s t) (stack : Stack d h a b) :
    Advances d (machine s x a (.transfer vs)) (machine t x b (.transfer vs)) := by
  cases live : s.isDone with
  | true => exact Advances.inactive live
  | false =>
    have rt := st.done.symm.trans live
    cases stack with
    | nil | barrier => exact Advances.stuck (by rw [step_live live]; rfl)
    | @push _ k l a b f stack =>
      cases f with
      | restore => exact Advances.stuck (by rw [step_live live]; rfl)
      | boundary mode =>
        cases vs with
        | none => exact Advances.both live rt rfl rfl (.run (x := x) st stack mode)
        | some vals => exact Advances.both live rt rfl rfl (.values (x := x) (vs := vals) st stack)
      | @pop n => exact Advances.both live rt rfl rfl (.transfer (x := x.drop n) (result := vs) st stack)
      | freeze => exact Advances.both live rt rfl rfl (.transfer (x := x.drop 1) (result := vs) st stack)
      | _ => exact Advances.both live rt rfl rfl (.transfer (x := x) (result := vs) st stack)

private theorem effect {c : Control} {name reply} (live : s.isDone = false)
    (stack : Stack d false a b)
    (go : ∀ ks, transition d (machine s x ks c) = afterNative (machine s x ks c) name reply) :
    Advances d (machine s x a c) (machine s x b c) := by
  rcases reply with _|⟨state,values,events⟩
  · exact Advances.stuck (by rw [step_live live,go]; rfl)
  · have move (ks) : d.step (machine s x ks c) =
        some (machine state x ks (if state.callStack.isEmpty then .values values else .child name),events) := by
      rw [step_live live,go]; rfl
    apply Advances.one (move a) (move b)
    cases state.callStack.isEmpty <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact .child stack
    · exact .values .same stack

theorem child {name} (stack : Stack d false a b) :
    Advances d (machine s x a (.child name)) (machine s x b (.child name)) := by
  cases live : s.isDone with
  | true => exact Advances.inactive live
  | false => exact effect (name := name) (reply := nested name s) live stack (fun _ => rfl)

private theorem primitive {name fs vs} (live : s.isDone = false) (st : States h s t)
    (stack : Stack d h a b) (ok : Trusted h (.prim name fs)) :
    Advances d (machine s x a (.args (.prim name fs) vs [])) (machine t x b (.args (.prim name fs) vs [])) := by
  let c := Control.args (.prim name fs) vs []
  have go (r ks) : transition d (machine r x ks c) =
      (match pureTypes name fs with
      | some _ => do
        let value ← pureValues name fs vs.reverse
        some (machine r x ks (.values value),[])
      | none => do
        guard fs.isEmpty
        afterNative (machine r x ks c) name (native name vs.reverse r)) := by rfl
  cases kind : pureTypes name fs with
  | none =>
    have no : h = false := by cases h <;> simp_all [Trusted]
    subst h
    cases st
    cases fields : fs.isEmpty with
    | false =>
      apply Advances.stuck
      rw [step_live live,go,kind]; simp [fields,guard]
    | true =>
      apply effect (name := name) (reply := native name vs.reverse s) live stack
      intro ks
      rw [go,kind]; simp [fields,guard,c]
  | some types =>
    cases result : pureValues name fs vs.reverse with
    | none =>
      apply Advances.stuck
      rw [step_live live,go,kind]; simp [result]
    | some vals =>
      apply Advances.both live (st.done.symm.trans live) (es := []) _ _
        (.values (x := x) (vs := vals) st stack)
      all_goals rw [go,kind]; simp [result]

private theorem invoke {n vs} (live : s.isDone = false) (stack : Stack d false a b) :
    Advances d (machine s x a (.args (.fn n) vs [])) (machine s x b (.args (.fn n) vs [])) := by
  have go (ks) : transition d (machine s x ks (.args (.fn n) vs [])) = (do
        let f ← d.functions.find? (·.name == n)
        guard (f.params.length == vs.reverse.length)
        some (machine s ((f.params.map Prod.fst).zip vs.reverse) (.restore x::ks) (.eval f.body),[])) := rfl
  cases hit : d.functions.find? (·.name == n) with
  | none =>
    exact Advances.stuck (by rw [step_live live,go,hit]; rfl)
  | some f =>
    cases fits : f.params.length == vs.reverse.length with
    | false =>
      exact Advances.stuck (by rw [step_live live,go,hit]; simp [guard] <;> simpa using fits)
    | true =>
      simp at fits
      apply Advances.both live live (es := []) _ _
        (.eval (s := s) (x := (f.params.map Prod.fst).zip vs.reverse) .same (.push (.restore (x := x) rfl) stack)
          (.refl d f.body))
      all_goals rw [go,hit]; simp [guard,fits]

theorem arguments {tag vs es} (st : States h s t) (stack : Stack d h a b)
    (ok : Trusted h tag) (args : Arguments h es) :
    Advances d (machine s x a (.args tag vs es)) (machine t x b (.args tag vs es)) := by
  cases live : s.isDone with
  | true => exact Advances.inactive live
  | false =>
    have rt := st.done.symm.trans live
    cases es with
    | cons e rest =>
      have parts (p : h = true) := Bool.and_eq_true _ _ |>.mp (args p)
      exact Advances.both live rt rfl rfl
        (.eval (x := x) st (.push (.collect (vs := vs) ok (es := rest) (fun p => (parts p).2)) stack)
          (.same (e := e) (fun p => (parts p).1)))
    | nil =>
      cases tag with
      | tuple => exact Advances.both live rt rfl rfl (.values (x := x) (vs := vs.reverse) st stack)
      | prim => exact primitive live st stack ok
      | fn =>
        change h = false at ok
        subst h
        cases st
        exact invoke live stack

end Decompiler.High.Images
