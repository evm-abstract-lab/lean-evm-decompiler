import Decompiler.Reading.LayoutFacts
import Decompiler.Reading.ByteLiftFacts

namespace Decompiler.Reading.LayoutFacts

open EvmSemantics MemoryBytes ByteLift

def ConditionalAlias.Holds (env : Environment) (identity : ConditionalAlias) : Prop :=
  identity.when_.all (Test.eval env) = true →
    identity.read.eval env.words = identity.equals.eval env.words

def AliasesHold (env : Environment) (aliases : List (Expr × Expr)) : Prop :=
  ∀ pair ∈ aliases, pair.1.eval env.words = pair.2.eval env.words

/-- The semantic premises of a consumer's actual analysis context. These are
    deliberately explicit: closure of a work queue does not establish source
    range validity, same-sample aliases, or the currentness of their scopes. -/
structure Context.Holds (env : Environment) (context : Context) : Prop where
  ranges : FactsHold env.words context.ranges
  assumptions : context.assumptions.all (Test.eval env) = true
  aliases : AliasesHold env context.aliases
  conditional : ∀ identity ∈ context.conditional, identity.Holds env

theorem Plan.raw_eval (env : Environment) (value : Value) :
    (Plan.raw value).eval env = value.eval env := by
  induction value with
  | concat left right ih jh => simp [Plan.raw,Plan.eval,Value.eval,ih,jh]
  | slice bytes offset size ih => simp [Plan.raw,Plan.eval,Value.eval,ih]
  | select condition yes no ih jh => simp [Plan.raw,Plan.eval,Value.eval,ih,jh]
  | imageSlice previous start size ih =>
    cases lowered : lower? (Value.imageSlice previous start size) with
    | none => simp [Plan.raw,lowered,Plan.eval]
    | some window =>
      simp only [Plan.raw,lowered,Plan.eval,Window.fallback]
      rw [lower_source lowered]
  | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords | imageWrite => rfl

private theorem binding_sound (env : Environment) (aliases : List (Expr × Expr))
    (valid : AliasesHold env aliases) (ref : SSA.Ref) (replacement : Expr)
    (found : ((aliases.find? (·.1 == .ref ref)).map (·.2)) = some replacement) :
    replacement.eval env.words = some (env.words ref) := by
  cases selected : aliases.find? (·.1 == .ref ref) with
  | none => simp [selected] at found
  | some pair =>
    have equal : pair.2 = replacement := by simpa [selected] using found
    subst replacement
    have member := List.mem_of_find?_eq_some selected
    have matched : pair.1 = .ref ref := by
      simpa using List.find?_some (p := fun pair : Expr × Expr => pair.1 == .ref ref) selected
    have semantic := valid pair member
    simpa [matched,Expr.eval] using semantic.symm

theorem aliasExpr_eval (env : Environment) (aliases : List (Expr × Expr))
    (valid : AliasesHold env aliases) (expression : Expr) :
    (aliasExpr aliases expression).eval env.words = expression.eval env.words :=
  Expr.substitute_sound env.words _ (binding_sound env aliases valid) expression

theorem aliasValue_eval (env : Environment) (aliases : List (Expr × Expr))
    (valid : AliasesHold env aliases) (value : Value) :
    (aliasValue aliases value).eval env = value.eval env :=
  Value.substitute_sound env _ (binding_sound env aliases valid) value

theorem branchTest_iff (env : Environment) (condition : Expr) (yes : Bool) :
    (branchTest condition yes).eval env = true ↔
      ∃ value, condition.eval env.words = some value ∧ BranchFacts.Taken yes value := by
  cases computed : condition.eval env.words with
  | none => cases yes <;> simp [branchTest,Test.eval,Natural.eval,computed]
  | some value =>
    cases yes <;> simp [branchTest,Test.eval,Natural.eval,computed,BranchFacts.Taken] <;> omega

theorem Context.branch_holds (env : Environment) (context : Context)
    (valid : context.Holds env) (condition : Expr) (yes : Bool) (value : UInt256)
    (computed : condition.eval env.words = some value) (taken : BranchFacts.Taken yes value) :
    (context.branch condition yes).Holds env := by
  refine ⟨BranchFacts.assume_sound env.words context.ranges valid.ranges condition yes computed taken,
    ?_,valid.aliases,valid.conditional⟩
  have conditionTrue := (branchTest_iff env condition yes).mpr ⟨value,computed,taken⟩
  simpa [Context.branch,conditionTrue] using valid.assumptions

/-- A decoder must preserve success and failure of the already captured byte
    value. The observer is a parameter so this theorem can be instantiated with
    a separately proved decode32 operation without changing the recovery model. -/
def DecoderSound (env : Environment) (observe : Sequence → UInt256)
    (decode : Value → Option Expr) : Prop :=
  ∀ bytes expression, decode bytes = some expression →
    expression.eval env.words = (bytes.eval env).map observe

private theorem loadAliasVisit_conditions (read : Expr) (decode : Value → Option Expr)
    (plan : Plan) (conditions : List Test) :
    ∀ identity ∈ loadAliasVisit read decode conditions plan,
      ∀ test ∈ conditions, test ∈ identity.when_ := by
  induction plan generalizing conditions with
  | value bytes =>
    cases decoded : decode bytes with
    | none => simp [loadAliasVisit,decoded]
    | some expression =>
      intro identity member test present
      have equal : identity = {when_ := conditions,read,equals := expression} := by
        simpa [loadAliasVisit,decoded] using member
      simpa [equal] using present
  | concat | slice | fallback => simp [loadAliasVisit]
  | select condition yes no ih jh =>
    intro identity member test present
    have sides : identity ∈ loadAliasVisit read decode (conditions ++ [branchTest condition true]) yes ∨
        identity ∈ loadAliasVisit read decode (conditions ++ [branchTest condition false]) no := by
      simpa [loadAliasVisit] using member
    rcases sides with selected | selected
    · exact ih _ identity selected test (by simp [present])
    · exact jh _ identity selected test (by simp [present])
  | guarded tests yes no ih jh =>
    intro identity member test present
    exact ih _ identity member test (by simp [present])

private theorem loadAliasVisit_conditions_true (env : Environment)
    (read : Expr) (decode : Value → Option Expr) (plan : Plan) (conditions : List Test)
    (identity : ConditionalAlias) (member : identity ∈ loadAliasVisit read decode conditions plan)
    (satisfied : identity.when_.all (Test.eval env) = true) :
    conditions.all (Test.eval env) = true := by
  apply List.all_eq_true.mpr
  intro test present
  exact List.all_eq_true.mp satisfied test
    (loadAliasVisit_conditions read decode plan conditions identity member test present)

private theorem loadAliasVisit_sound (env : Environment) (observe : Sequence → UInt256)
    (read : Expr) (decode : Value → Option Expr) (decoder : DecoderSound env observe decode)
    (plan : Plan) (conditions : List Test)
    (readValue : read.eval env.words = (plan.eval env).map observe) :
    ∀ identity ∈ loadAliasVisit read decode conditions plan,
      identity.when_.all (Test.eval env) = true →
      identity.read.eval env.words = identity.equals.eval env.words := by
  induction plan generalizing conditions with
  | value bytes =>
    cases decoded : decode bytes with
    | none => simp [loadAliasVisit,decoded]
    | some expression =>
      intro identity member _
      have equal : identity = {when_ := conditions,read,equals := expression} := by
        simpa [loadAliasVisit,decoded] using member
      subst identity
      exact readValue.trans (decoder bytes expression decoded).symm
  | concat | slice | fallback => simp [loadAliasVisit]
  | select condition yes no ih jh =>
    intro identity member satisfied
    have sides : identity ∈ loadAliasVisit read decode (conditions ++ [branchTest condition true]) yes ∨
        identity ∈ loadAliasVisit read decode (conditions ++ [branchTest condition false]) no := by
      simpa [loadAliasVisit] using member
    rcases sides with selected | selected
    · have path := loadAliasVisit_conditions_true env read decode yes
        (conditions ++ [branchTest condition true]) identity selected satisfied
      obtain ⟨value,computed,taken⟩ := (branchTest_iff env condition true).mp (by simpa using
        (List.all_eq_true.mp path (branchTest condition true) (by simp)))
      have chosen : (Plan.select condition yes no).eval env = yes.eval env := by
        simp [BranchFacts.Taken] at taken
        simp [Plan.eval,computed,taken]
      exact ih _ (by simpa [chosen] using readValue) identity selected satisfied
    · have path := loadAliasVisit_conditions_true env read decode no
        (conditions ++ [branchTest condition false]) identity selected satisfied
      obtain ⟨value,computed,taken⟩ := (branchTest_iff env condition false).mp (by simpa using
        (List.all_eq_true.mp path (branchTest condition false) (by simp)))
      have chosen : (Plan.select condition yes no).eval env = no.eval env := by
        simp [BranchFacts.Taken] at taken
        simp [Plan.eval,computed,taken]
      exact jh _ (by simpa [chosen] using readValue) identity selected satisfied
  | guarded tests yes no ih jh =>
    intro identity member satisfied
    have selected : identity ∈ loadAliasVisit read decode (conditions ++ tests) yes := by
      simpa [loadAliasVisit] using member
    have path := loadAliasVisit_conditions_true env read decode yes (conditions ++ tests)
      identity selected satisfied
    have testTrue : tests.all (Test.eval env) = true := by
      have both : conditions.all (Test.eval env) = true ∧ tests.all (Test.eval env) = true := by
        simpa using path
      exact both.2
    have chosen : (Plan.guarded tests yes no).eval env = yes.eval env := by simp [Plan.eval,testTrue]
    exact ih _ (by simpa [chosen] using readValue) identity selected satisfied

theorem loadAliases_sound (env : Environment) (observe : Sequence → UInt256)
    (read : Expr) (decode : Value → Option Expr) (decoder : DecoderSound env observe decode)
    (plan : Plan) (readValue : read.eval env.words = (plan.eval env).map observe) :
    ∀ identity ∈ loadAliases read decode plan, identity.Holds env :=
  loadAliasVisit_sound env observe read decode decoder plan [] readValue

theorem guarded_eval (env : Environment) (tests : List Test) (yes no : Plan) :
    (guarded tests yes no).eval env =
      if tests.all (Test.eval env) then yes.eval env else no.eval env := by
  cases tests <;> simp [guarded,Plan.eval]

private theorem selected_total (window : Window) (candidate : Candidate)
    (selected : window.candidates.head? = some candidate) : ByteQuery.total window.source = true := by
  cases total : ByteQuery.total window.source with
  | false => simp [Window.candidates,total] at selected
  | true => rfl

private theorem selected_fast_sound (env : Environment) (context : Context)
    (valid : context.Holds env) (window : Window) (candidate : Candidate)
    (selected : window.candidates.head? = some candidate)
    (checked : (candidate.tests window).all (Test.eval env) = true) :
    ByteNormalize.Same
      ((Plan.raw ((ByteNormalize.normalizeUnderReport context.ranges (candidate.fast window)).accepted
        (candidate.fast window))).eval env)
      (window.fallback env) := by
  rw [Plan.raw_eval]
  exact (ByteNormalize.normalizeUnder_sound env context.ranges valid.ranges _).trans
    (candidate.tests_sound env window (selected_total window candidate selected) checked)

private theorem base_choice_sound (env : Environment) (context : Context)
    (valid : context.Holds env) (input base : Value)
    (baseEqual : base.eval env = input.eval env)
    (fallback : Plan) (fallbackSound : ByteNormalize.Same (fallback.eval env) (input.eval env))
    (window : Window) (lowered : lower? base = some window)
    (candidate : Candidate) (selected : window.candidates.head? = some candidate) :
    ByteNormalize.Same
      ((guarded (ByteLiftGuards.simplifyUnder context.ranges context.assumptions (candidate.tests window))
        (.raw ((ByteNormalize.normalizeUnderReport context.ranges (candidate.fast window)).accepted
          (candidate.fast window))) fallback).eval env)
      (input.eval env) := by
  rw [guarded_eval]
  split
  · rename_i checked
    have original : (candidate.tests window).all (Test.eval env) = true := by
      rwa [ByteLiftGuards.simplifyUnder_eval env context.ranges valid.ranges
        context.assumptions valid.assumptions] at checked
    have same := selected_fast_sound env context valid window candidate selected original
    simpa [Window.fallback,lower_source lowered,baseEqual] using same
  · exact fallbackSound

private theorem conditional_choice_sound (env : Environment) (context : Context)
    (valid : context.Holds env) (input base : Value)
    (baseEqual : base.eval env = input.eval env)
    (fallback : Plan) (fallbackSound : ByteNormalize.Same (fallback.eval env) (input.eval env))
    (identity : ConditionalAlias) (identityValid : identity.Holds env)
    (window : Window)
    (lowered : lower? (aliasValue [(identity.read,identity.equals)] base) = some window)
    (candidate : Candidate) (selected : window.candidates.head? = some candidate) :
    let needed := ByteLiftGuards.simplifyUnder context.ranges context.assumptions identity.when_
    let remaining := ByteLiftGuards.simplifyUnder context.ranges (needed ++ context.assumptions)
      (candidate.tests window)
    ByteNormalize.Same
      ((guarded (needed ++ remaining)
        (.raw ((ByteNormalize.normalizeUnderReport context.ranges (candidate.fast window)).accepted
          (candidate.fast window))) fallback).eval env)
      (input.eval env) := by
  dsimp only
  rw [guarded_eval]
  split
  · rename_i checked
    have both :
        (ByteLiftGuards.simplifyUnder context.ranges context.assumptions identity.when_).all (Test.eval env) = true ∧
        (ByteLiftGuards.simplifyUnder context.ranges
          (ByteLiftGuards.simplifyUnder context.ranges context.assumptions identity.when_ ++ context.assumptions)
          (candidate.tests window)).all (Test.eval env) = true := by
      simpa using checked
    have original : identity.when_.all (Test.eval env) = true := by
      rw [← ByteLiftGuards.simplifyUnder_eval env context.ranges valid.ranges context.assumptions
        valid.assumptions identity.when_]
      exact both.1
    have localAliases : AliasesHold env [(identity.read,identity.equals)] := by
      intro pair member
      have equal : pair = (identity.read,identity.equals) := by simpa using member
      subst pair
      exact identityValid original
    have aliasEqual := aliasValue_eval env [(identity.read,identity.equals)] localAliases base
    have assumed :
        (ByteLiftGuards.simplifyUnder context.ranges context.assumptions identity.when_ ++ context.assumptions).all
          (Test.eval env) = true := by
      simp [both.1,valid.assumptions]
    have tests : (candidate.tests window).all (Test.eval env) = true := by
      rw [← ByteLiftGuards.simplifyUnder_eval env context.ranges valid.ranges
        (ByteLiftGuards.simplifyUnder context.ranges context.assumptions identity.when_ ++ context.assumptions)
        assumed (candidate.tests window)]
      exact both.2
    have same := selected_fast_sound env context valid window candidate selected tests
    simpa [Window.fallback,lower_source lowered,aliasEqual,baseEqual] using same
  · exact fallbackSound

private theorem forIn_preserves {α β : Type} (items : List α) (body : α → β → Id (ForInStep β))
    (property : β → Prop)
    (step : ∀ item ∈ items, ∀ state, property state →
      match body item state with | .done next | .yield next => property next)
    (initial : β) (valid : property initial) : property (forIn items initial body) := by
  induction items generalizing initial with
  | nil => exact valid
  | cons first rest ih =>
    have next := step first (by simp) initial valid
    have tail : ∀ item ∈ rest, ∀ state, property state →
        match body item state with | .done next | .yield next => property next := by
      intro item member state known
      exact step item (by simp [member]) state known
    rw [List.forIn_cons]
    change property (match body first initial with
      | .done nextState => nextState
      | .yield nextState => forIn rest nextState body)
    cases result : body first initial with
    | done nextState => simpa [result] using next
    | yield nextState =>
      simpa [result] using ih tail nextState (by simpa [result] using next)

theorem recoverWindow_sound (env : Environment) (context : Context)
    (valid : context.Holds env) (input : Value) :
    ByteNormalize.Same ((recoverWindow context input).plan.eval env) (input.eval env) := by
  cases lowered : lower? input with
  | none => simp [recoverWindow,lowered,Plan.eval,ByteNormalize.Same.refl]
  | some original =>
    have fallbackSound : ByteNormalize.Same ((Plan.fallback original).eval env) (input.eval env) := by
      simpa [Plan.eval,Window.fallback,lower_source lowered] using ByteNormalize.Same.refl (input.eval env)
    have baseEqual := aliasValue_eval env context.aliases valid.aliases input
    simp only [recoverWindow,lowered,Id.run]
    split <;> (try split) <;> (try split)
    all_goals
      change (fun state : Plan × Option Nat × Bool =>
        ByteNormalize.Same (state.1.eval env) (input.eval env)) (forIn (m := Id) context.conditional _ _)
      refine forIn_preserves context.conditional _
        (fun state : Plan × Option Nat × Bool => ByteNormalize.Same (state.1.eval env) (input.eval env))
        ?_ _ ?_
      · intro identity member state previous
        by_cases rejected : identity.when_.any (ByteLiftGuards.refuted context.ranges context.assumptions) = true
        · simp only [ite_eq_left rejected]
          exact previous
        · simp only [ite_eq_right rejected]
          by_cases unchanged : (aliasValue [(identity.read,identity.equals)] (aliasValue context.aliases input) ==
              aliasValue context.aliases input) = true
          · simp only [ite_eq_left unchanged]
            exact previous
          · simp only [ite_eq_right unchanged]
            cases loweredAlias : lower? (aliasValue [(identity.read,identity.equals)] (aliasValue context.aliases input)) with
            | none =>
              simp only
              exact previous
            | some window =>
              simp only
              cases selectedAlias : window.candidates.head? with
              | none =>
                simp only
                exact previous
              | some candidate =>
                simp only
                by_cases rejectedTests : (ByteLiftGuards.simplifyUnder context.ranges
                    (ByteLiftGuards.simplifyUnder context.ranges context.assumptions identity.when_ ++ context.assumptions)
                    (candidate.tests window)).any (ByteLiftGuards.refuted context.ranges
                      (ByteLiftGuards.simplifyUnder context.ranges context.assumptions identity.when_ ++ context.assumptions)) = true
                · simp only [ite_eq_left rejectedTests]
                  exact previous
                · simp only [ite_eq_right rejectedTests]
                  by_cases cheaper : (state.2.1.isNone || state.2.1.any
                      ((ByteLiftGuards.simplifyUnder context.ranges context.assumptions identity.when_ ++
                        ByteLiftGuards.simplifyUnder context.ranges
                          (ByteLiftGuards.simplifyUnder context.ranges context.assumptions identity.when_ ++ context.assumptions)
                          (candidate.tests window)).length ≤ ·)) = true
                  · simp only [ite_eq_left cheaper]
                    exact conditional_choice_sound env context valid input _ baseEqual _ fallbackSound
                      identity (valid.conditional identity member) window loweredAlias candidate selectedAlias
                  · simp only [ite_eq_right cheaper]
                    exact previous
      · first
        | exact fallbackSound
        | exact base_choice_sound env context valid input _ baseEqual _ fallbackSound
            _ (by assumption) _ (by assumption)

/-- Every recovery allowance preserves exact failure and byte content. Exhausting
    the allowance keeps the original expression through `Plan.raw`; it is not a
    semantic assumption or an assertion that an unfinished result is closed. -/
theorem recoverFuel_sound (env : Environment) (fuel : Nat) (context : Context)
    (valid : context.Holds env) (input : Value) :
    ByteNormalize.Same ((recoverFuel fuel context input).plan.eval env) (input.eval env) := by
  induction fuel generalizing context input with
  | zero => simpa only [recoverFuel,Plan.raw_eval] using ByteNormalize.Same.refl (input.eval env)
  | succ fuel ih =>
    cases input with
    | select condition yes no =>
      have aliasEqual := aliasExpr_eval env context.aliases valid.aliases condition
      simp only [recoverFuel]
      split
      · rename_i selected
        simp only [Bool.and_eq_true,beq_iff_eq] at selected
        obtain ⟨word,computed⟩ := ByteQuery.scalarTotal_sound env.words _ selected.1
        have bound := boundsWith_sound env.words context.ranges _ valid.ranges computed
        have zero : word.toNat = 0 := by
          have upper := bound.2
          rw [selected.2] at upper
          omega
        have original : condition.eval env.words = some word := aliasEqual.symm.trans computed
        simpa [Value.eval,original,zero]
          using ih context valid no
      · split
        · rename_i selected
          simp only [Bool.and_eq_true,decide_eq_true_eq] at selected
          obtain ⟨word,computed⟩ := ByteQuery.scalarTotal_sound env.words _ selected.1
          have bound := boundsWith_sound env.words context.ranges _ valid.ranges computed
          have positive : word.toNat ≠ 0 := by
            have lower := bound.1
            omega
          have original : condition.eval env.words = some word := aliasEqual.symm.trans computed
          simpa [Value.eval,original,positive]
            using ih context valid yes
        · rw [choose_eval]
          cases computed : condition.eval env.words with
          | none =>
            simp only [Plan.eval,Value.eval,aliasEqual,computed]
            exact .failed
          | some word =>
            have aliased : (aliasExpr context.aliases condition).eval env.words = some word :=
              aliasEqual.trans computed
            by_cases zero : word.toNat = 0
            · have taken : BranchFacts.Taken false word := by simpa [BranchFacts.Taken] using zero
              have branch := Context.branch_holds env context valid _ false word aliased taken
              simpa [Plan.eval,Value.eval,aliasEqual,computed,zero]
                using ih _ branch no
            · have taken : BranchFacts.Taken true word := by simpa [BranchFacts.Taken] using zero
              have branch := Context.branch_holds env context valid _ true word aliased taken
              simpa [Plan.eval,Value.eval,aliasEqual,computed,zero]
                using ih _ branch yes
    | concat left right => exact (ih context valid left).concat (ih context valid right)
    | slice bytes offset size =>
      simp only [recoverFuel,Plan.eval,Value.eval,
        aliasExpr_eval env context.aliases valid.aliases offset,
        aliasExpr_eval env context.aliases valid.aliases size]
      exact (ih context valid bytes).slice (offset.eval env.words) (size.eval env.words)
    | imageSlice previous start size => exact recoverWindow_sound env context valid _
    | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords | imageWrite =>
      simpa only [recoverFuel,Plan.eval,aliasValue_eval env context.aliases valid.aliases]
        using ByteNormalize.Same.refl _

/-- The theorem is about the actual report-producing production entry point.
    Range facts and same-sample identities remain explicit premises; the report's
    operational `limited` bit does not establish those premises. -/
theorem recoverReport_sound (env : Environment) (context : Context)
    (valid : context.Holds env) (input : Value) :
    ByteNormalize.Same ((recoverReport context input).plan.eval env) (input.eval env) := by
  unfold recoverReport
  apply (recoverFuel_sound env _ context valid _).trans
  have normalized := ByteNormalize.normalizeUnder_sound env context.ranges valid.ranges
    (aliasValue context.aliases input)
  simpa only [ByteNormalize.normalizeUnder,aliasValue_eval env context.aliases valid.aliases] using normalized

theorem recover_sound (env : Environment) (context : Context)
    (valid : context.Holds env) (input : Value) :
    ByteNormalize.Same ((recover context input).eval env) (input.eval env) :=
  recoverReport_sound env context valid input

end Decompiler.Reading.LayoutFacts
