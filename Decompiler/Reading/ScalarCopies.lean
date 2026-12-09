import Decompiler.Memory.ByteValue

namespace Decompiler.Reading.ScalarCopies

open EvmSemantics

abbrev Lookup := Nat → Option Expr

/-- Resolve only already accepted literals and copies. A nontrivial inline
    expression has no standalone name and is not made into a new evaluation
    by this pass. Cycles and exhaustion refuse the new alias. Each copy step
    asks the frontend whether its replacement retains the source snapshot. -/
def resolve (lookup : Lookup) (unchanged : Nat → Nat → Expr → Bool) :
    Nat → Nat → Nat → Option Expr
  | 0,_,_ => none
  | fuel+1,consumer,producer =>
    match lookup producer with
    | none => some (.ref (.word producer))
    | some (.lit word) => some (.lit word)
    | some (.ref (.entry block depth)) =>
      let value := Expr.ref (.entry block depth)
      if unchanged producer consumer value then some value else none
    | some (.ref (.word next)) =>
      if next = producer then none else
        match resolve lookup unchanged fuel producer next with
        | none => none
        | some value => if unchanged producer consumer value then some value else none
    | some _ => none

/-- A successfully published word names a terminal definition. It cannot
    refer to a PUSH literal, copy, or complex expression which the actual
    view has already selected for substitution instead of declaration. -/
theorem resolve_word_terminal (lookup : Lookup) (unchanged : Nat → Nat → Expr → Bool)
    (fuel consumer producer target : Nat)
    (found : resolve lookup unchanged fuel consumer producer = some (.ref (.word target))) :
    lookup target = none := by
  induction fuel generalizing consumer producer with
  | zero => simp [resolve] at found
  | succ fuel ih =>
    cases original : lookup producer with
    | none =>
      simp only [resolve,original,Option.some.injEq,Expr.ref.injEq,SSA.Ref.word.injEq] at found
      simpa only [← found] using original
    | some expression =>
      cases expression with
      | ref reference =>
        cases reference with
        | entry block depth => simp only [resolve,original] at found; split at found <;> cases found
        | word next =>
          simp only [resolve,original] at found
          split at found
          · cases found
          · cases followed : resolve lookup unchanged fuel producer next with
            | none => simp only [followed] at found; cases found
            | some value =>
              simp only [followed] at found
              split at found
              · cases found
                exact ih producer next followed
              · cases found
      | lit | unary | binary | ternary | sampledHash | sampledUnary =>
        simp only [resolve,original] at found
        cases found

/-- The numerical equations are explicit premises about the source
    snapshots. Scope/lifetime checks only restrict which equations are
    forwarded; their Boolean success does not manufacture the equations. -/
theorem resolve_eval (lookup : Lookup) (unchanged : Nat → Nat → Expr → Bool)
    (env : SSA.Ref → UInt256)
    (agrees : ∀ producer expression, lookup producer = some expression →
      expression.eval env = some (env (.word producer)))
    (fuel consumer producer : Nat) (value : Expr)
    (found : resolve lookup unchanged fuel consumer producer = some value) :
    value.eval env = some (env (.word producer)) := by
  induction fuel generalizing consumer producer value with
  | zero => simp [resolve] at found
  | succ fuel ih =>
    cases original : lookup producer with
    | none =>
      simp only [resolve,original,Option.some.injEq] at found
      subst value
      rfl
    | some expression =>
      cases expression with
      | lit word =>
        simp only [resolve,original,Option.some.injEq] at found
        subst value
        exact agrees producer (.lit word) original
      | ref reference =>
        cases reference with
        | entry block depth =>
          simp only [resolve,original] at found
          split at found
          · cases found
            exact agrees producer (.ref (.entry block depth)) original
          · cases found
        | word next =>
          simp only [resolve,original] at found
          split at found
          · cases found
          · cases followed : resolve lookup unchanged fuel producer next with
            | none => simp only [followed] at found; cases found
            | some result =>
              simp only [followed] at found
              split at found
              · cases found
                exact (ih producer next _ followed).trans
                  (agrees producer (.ref (.word next)) original)
              · cases found
      | unary | binary | ternary | sampledHash | sampledUnary =>
        simp only [resolve,original] at found
        cases found

end Decompiler.Reading.ScalarCopies
