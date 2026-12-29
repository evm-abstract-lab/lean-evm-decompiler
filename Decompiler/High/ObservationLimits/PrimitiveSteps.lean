import Decompiler.High.ObservationLimits.NativeRecords

namespace Decompiler.High.ObservationLimits
open EvmSemantics EVM EvmLang EvmLang.High EvmLang.Pure
open private EvmLang.High.operation EvmLang.High.nativeInputs
  EvmLang.High.invoke from EvmLang.Native

private theorem sameKinds {ks ls : List Kind} (ok : (ks == ls) = true) : ks = ls := by
  induction ks generalizing ls with
  | nil => cases ls with
    | nil => rfl
    | cons => contradiction
  | cons k ks ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      change ((k == l) && (ks == ls)) = true at ok
      obtain ⟨h,tail⟩ := Bool.and_eq_true _ _ |>.mp ok
      have eq : k = l := by cases k <;> cases l <;> first | rfl | contradiction
      rw [eq,ih tail]

private theorem collect_events {op : Operation} {s t : State} {es out : List Event}
    {values : List Scalar} (h : collect op s es = some (t,values,out)) : out = es := by
  unfold collect at h
  split at h
  · split at h <;> cases hx : s.stack.head? <;> (try rw [hx] at h) <;> cases h <;> rfl
  · cases h; rfl

private theorem invoke_checked {name : String} {args values : List Scalar}
    {s t : State} {es : List Event}
    (ran : EvmLang.High.invoke name args s = some (t,values,es)) :
    Checked (Blocked (EvmLang.High.operation name)) es := by
  unfold EvmLang.High.invoke at ran
  simp only [bind,Option.bind_eq_some_iff] at ran
  obtain ⟨op,pick,_,valid,⟨input,scratch⟩,staged,emit⟩ := ran
  have types : EvmLang.High.nativeInputs name op = args.map ScalarKind := by
    apply sameKinds
    by_cases eq : (EvmLang.High.nativeInputs name op == args.map ScalarKind) = true
    · exact eq
    · simp [guard,eq] at valid
  have size := invoke_arity pick types staged
  rw [collect_events emit,pick]
  exact op_checked _ size

/-- Even a syntactically arbitrary call argument list goes through the
    native signature and staging checks before a call record can exist. -/
theorem native_checked {name : String} {args values : List Scalar}
    {s t : State} {es : List Event} (ran : native name args s = some (t,values,es)) :
    Checked (Blocked (EvmLang.High.operation name)) es := by
  unfold native at ran
  split at ran
  all_goals first
    | exact invoke_checked ran
    | (cases ran; exact Checked.exit _ True.intro)
    | (cases ran; exact Checked.empty True.intro)
    | skip
  all_goals
    simp only [bind,Option.bind_eq_some_iff] at ran
    obtain ⟨_,_,ran⟩ := ran
    first
      | (cases ran; exact Checked.exit _ True.intro)
      | (cases ran; exact Checked.empty True.intro)
      | (obtain ⟨_,_,ran⟩ := ran
         exact (invoke_checked ran).map fun _ => True.intro)

/-- Any child control not preceded by an attempt is inert. This uses
    the guard in the actual child interpreter at an arbitrary EVM state. -/
theorem nested_blocked {name : String} (s : State)
    (inactive : Blocked (EvmLang.High.operation name)) : nested name s = none := by
  by_cases ready : (!s.callStack.isEmpty) = true
  · unfold nested
    rw [show guard ((!s.callStack.isEmpty) = true) = (some () : Option Unit) by simp [guard,ready]]
    simp only [bind,Option.bind_some]
    cases pick : EvmLang.High.operation name with
    | none => rfl
    | some op =>
      rw [pick] at inactive
      cases op <;> try rfl
      case System k => cases k <;> first | rfl | contradiction
  · simp only [nested,guard,ite_eq_right ready]
    rfl

end Decompiler.High.ObservationLimits
