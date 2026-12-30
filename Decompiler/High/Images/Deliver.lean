import Batteries.Tactic.OpenPrivate
import Decompiler.High.Images.Install

namespace Decompiler.High.Images
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private EvmLang.High.replaceLocal from EvmLang.Machine

variable {h : Bool} {d : Document} {s t : State} {a b : List Kont}
  {x : Locals} {vs : List Scalar} {n : Nat}

private theorem assign (live : s.isDone = false) (st : States h s t)
    (stack : Stack d h a b) :
    Advances d (machine s x (.assign n::a) (.values vs)) (machine t x (.assign n::b) (.values vs)) := by
  match vs with
  | [] | _::_::_ => exact Advances.stuck (by rw [step_live live]; rfl)
  | [w] =>
    have go (r ks) (active : State.isDone r = false) :
        d.step (machine r x (.assign n::ks) (.values [w])) =
          (do let y ← EvmLang.High.replaceLocal n w x
              some (machine r y ks (.values [.unit]),[])) :=
      (step_live active).trans rfl
    cases hit : EvmLang.High.replaceLocal n w x with
    | none => exact Advances.stuck (by rw [go s a live,hit]; rfl)
    | some y =>
      exact Advances.one (es := []) (by rw [go s a live,hit]; rfl)
        (by rw [go t b (st.done.symm.trans live),hit]; rfl)
        (.values (x := y) (vs := [.unit]) st stack)

private theorem freeze (live : s.isDone = false) (st : States h s t)
    (stack : Stack d h a b) :
    Advances d (machine s x (.freeze n::a) (.values vs)) (machine t x (.freeze n::b) (.values vs)) := by
  cases x with
  | nil => exact Advances.stuck (by rw [step_live live]; rfl)
  | cons p rest =>
    obtain ⟨k,w⟩ := p
    cases w <;> try exact Advances.stuck (by rw [step_live live]; rfl)
    case bytes data =>
      have go (r ks) : transition d (machine r ((k,.bytes data)::rest) (.freeze n::ks) (.values vs)) = (do
          guard (k == n)
          some (machine r rest ks (.values [.bytes data]),[])) := rfl
      by_cases eq : k = n
      · apply Advances.both live (st.done.symm.trans live) (es := []) _ _
          (.values (x := rest) (vs := [.bytes data]) st stack)
        all_goals rw [go]; simp [eq,guard]
      · exact Advances.stuck (by rw [step_live live,go]; simp [eq,guard])

private theorem range {u v} (live : s.isDone = false) (st : States h s t)
    (stack : Stack d h a b) (next : Edit d h u v) :
    Advances d (machine s x (.range n u::a) (.values vs)) (machine t x (.range n v::b) (.values vs)) := by
  match vs with
  | [] | _::_::_ => exact Advances.stuck (by rw [step_live live]; rfl)
  | [w] =>
    have go (r ks body) : transition d (machine r x (.range n body::ks) (.values [w])) = (do
        let count ← w.numeric
        some (machine r x ks (.runLoop (.range n 0 count.toNat body)),[])) := rfl
    cases num : w.numeric with
    | none => exact Advances.stuck (by rw [step_live live,go,num]; rfl)
    | some count =>
      apply Advances.both live (st.done.symm.trans live) (es := []) _ _
        (.run (x := x) st stack (.range (n := n) (i := 0) (m := count.toNat) next))
      all_goals rw [go,num]; rfl

theorem deliver (st : States h s t) (stack : Stack d h a b) :
    Advances d (machine s x a (.values vs)) (machine t x b (.values vs)) := by
  cases live : s.isDone with
  | true => exact Advances.inactive live
  | false =>
    have rt := st.done.symm.trans live
    cases stack with
    | nil => exact Advances.stuck (by rw [step_live live]; rfl)
    | @barrier y u v a b sink tail stack =>
      exact Advances.both live rt rfl rfl (.commit (x := y) (vs := vs) sink st stack tail)
    | @push _ k l a b f stack =>
      cases f with
      | @bind ns u v term =>
        cases hit : bindings ns vs with
        | none => exact Advances.stuck (by rw [bindStep live,hit]; rfl)
        | some ys =>
          exact Advances.one (es := []) (by rw [bindStep live,hit]; rfl) (by rw [bindStep rt,hit]; rfl)
            (.eval (x := ys++x) st (.push (.pop (n := ys.length)) stack) term)
      | assign => exact assign live st stack
      | freeze => exact freeze live st stack
      | range term => exact range live st stack term
      | @pop n => exact Advances.both live rt rfl rfl (.values (x := x.drop n) (vs := vs) st stack)
      | next term => exact Advances.both live rt rfl rfl (.eval (x := x) st stack term)
      | @restore saved _ => exact Advances.both live rt rfl rfl (.values (x := saved) (vs := vs) st stack)
      | boundary mode => exact Advances.both live rt rfl rfl (.run (x := x) st stack mode)
      | leave => exact Advances.both live rt rfl rfl (.transfer (x := x) (result := some vs) st stack)
      | @collect tag rev rest ok args =>
        match vs with
        | [] | _::_::_ => exact Advances.stuck (by rw [step_live live]; rfl)
        | [w] => exact Advances.both live rt rfl rfl (.args (x := x) (vs := w::rev) st stack ok args)
      | choose yes no =>
        cases vs with
        | nil => exact Advances.stuck (by rw [step_live live]; rfl)
        | cons w tail =>
          cases w <;> try exact Advances.stuck (by rw [step_live live]; rfl)
          case boolean flag =>
            cases tail with
            | cons => exact Advances.stuck (by rw [step_live live]; rfl)
            | nil =>
              cases flag
              · exact Advances.both live rt rfl rfl (.eval (x := x) st stack no)
              · exact Advances.both live rt rfl rfl (.eval (x := x) st stack yes)
      | store eq =>
        subst h
        cases st
        cases vs with
        | nil => exact Advances.stuck (by rw [step_live live]; rfl)
        | cons w tail =>
          cases w <;> try exact Advances.stuck (by rw [step_live live]; rfl)
          case bytes data =>
            cases tail with
            | cons => exact Advances.stuck (by rw [step_live live]; rfl)
            | nil =>
              exact Advances.both live rt rfl rfl (.values (s := Outline.withMemory s ⟨data.toArray⟩)
                (x := x) (vs := [.unit]) .same stack)
      | @build id u v term =>
        cases vs with
        | nil => exact Advances.stuck (by rw [step_live live]; rfl)
        | cons w tail =>
          cases w <;> try exact Advances.stuck (by rw [step_live live]; rfl)
          case bytes data =>
            cases tail with
            | cons => exact Advances.stuck (by rw [step_live live]; rfl)
            | nil =>
              exact Advances.both live rt rfl rfl
                (.eval (x := (id,.bytes data)::x) st (.push (.freeze (n := id)) stack) term)

end Decompiler.High.Images
