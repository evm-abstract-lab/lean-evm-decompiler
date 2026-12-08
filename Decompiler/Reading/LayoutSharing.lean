import Decompiler.Reading.LayoutFacts
import Decompiler.Analysis.FixedPoint

namespace Decompiler.Reading.LayoutSharing

open MemoryBytes ByteLift LayoutFacts

/-- Sharing is an analysis rewrite, while names still obey source dominance.
    The caller authorizes only operands available at this query on every
    incoming path. The default performs no speculative motion. These
    callbacks are restrictions, never semantic assumptions in the proof. -/
structure Scope where
  tests : List Test → Bool := fun _ => false
  values : Plan → Bool := fun _ => false

def commonPrefix : Plan → Plan → Bool
  | .concat first _,.concat second _ => first == second
  | first,second => first == second

/-- Only identical structured guard operands are shared. Their producer
    identities and lazy data expressions remain intact; display strings and
    matching numeric ranges never identify two guards. -/
def commonCore (scope : Scope) (condition : Expr) (yes no : Plan) : Plan :=
  match yes,no with
  | .guarded first yf yb,.guarded second nf nb =>
      if first == second && scope.tests first then .guarded first (choose condition yf nf) (choose condition yb nb)
      else choose condition yes no
  | .guarded tests fast slow,_ =>
      if commonPrefix fast no && scope.tests tests then .guarded tests (choose condition fast no) (choose condition slow no)
      else choose condition yes no
  | _,.guarded tests fast slow =>
      if commonPrefix yes fast && scope.tests tests then .guarded tests (choose condition yes fast) (choose condition yes slow)
      else choose condition yes no
  | .concat first ya,.concat second na =>
      if first == second && scope.values first then .concat first (choose condition ya na)
      else choose condition yes no
  | _,_ => choose condition yes no

private theorem commonCore_eval (env : Environment) (scope : Scope) (condition : Expr) (yes no : Plan)
    {word : EvmSemantics.UInt256} (computed : condition.eval env.words = some word) :
    (commonCore scope condition yes no).eval env = (Plan.select condition yes no).eval env := by
  cases yes <;> cases no <;> simp only [commonCore]
  all_goals try exact choose_eval env _ _ _
  all_goals split
  all_goals try simp_all only [Bool.and_eq_true,beq_iff_eq]
  all_goals subst_vars
  all_goals by_cases hz : word.toNat = 0 <;>
    simp [Plan.eval,choose_eval,computed,hz]

/-- Hoisting can remove a now-redundant source choice in the successful arm.
    Its condition must therefore be total before sharing crosses that choice. -/
def commonWith (scope : Scope) (condition : Expr) (yes no : Plan) : Plan :=
  if ByteQuery.scalarTotal condition then commonCore scope condition yes no else choose condition yes no

theorem commonWith_eval (env : Environment) (scope : Scope)
    (condition : Expr) (yes no : Plan) :
    (commonWith scope condition yes no).eval env = (Plan.select condition yes no).eval env := by
  unfold commonWith
  split
  · rename_i checked
    obtain ⟨value,computed⟩ := ByteQuery.scalarTotal_sound env.words condition checked
    exact commonCore_eval env scope condition yes no computed
  · exact choose_eval env condition yes no

private theorem concat_empty_inside (outer inner : Sequence) :
    outer.concat (inner.concat (Sequence.zero 0)) = outer.concat inner := by
  cases outer with
  | mk n first =>
    cases inner with
    | mk m second =>
      simp only [Sequence.concat,Sequence.zero,Nat.add_zero]
      congr 1
      funext index
      by_cases firstInside : index < n <;> by_cases secondInside : index-n < m <;>
        simp_all [Sequence.at]

/-- A shared header can also cover an empty payload arm. The surrounding
    concatenation observes padded bytes, so this rule preserves even the
    exact sequence representation seen by its parent. Payload selection
    remains lazy; only the common, available header moves out of the choice. -/
def completePrefix (scope : Scope) (outer : Plan) (inner : Plan) : Plan :=
  match inner with
  | .select condition (.concat header payload) other =>
      if header == other && ByteQuery.scalarTotal condition && scope.values header then
        .concat outer (.concat header (choose condition payload (.value .empty)))
      else .concat outer inner
  | .select condition other (.concat header payload) =>
      if header == other && ByteQuery.scalarTotal condition && scope.values header then
        .concat outer (.concat header (choose condition (.value .empty) payload))
      else .concat outer inner
  | _ => .concat outer inner

theorem completePrefix_eval (env : Environment) (scope : Scope) (outer inner : Plan) :
    (completePrefix scope outer inner).eval env = (Plan.concat outer inner).eval env := by
  fun_cases completePrefix scope outer inner
  · rename_i condition header payload other checked
    simp only [Bool.and_eq_true,beq_iff_eq] at checked
    rcases checked with ⟨⟨rfl,total⟩,_⟩
    obtain ⟨word,computed⟩ := ByteQuery.scalarTotal_sound env.words condition total
    cases ho : outer.eval env with
    | none => simp [Plan.eval,ho]
    | some first =>
      cases hp : header.eval env with
      | none => simp [Plan.eval,choose_eval,computed,ho,hp]
      | some second =>
        by_cases zero : word.toNat = 0 <;>
          simp [Plan.eval,choose_eval,computed,ho,hp,zero,Value.eval,concat_empty_inside]
  · rfl
  · rename_i condition other header payload excluded checked
    simp only [Bool.and_eq_true,beq_iff_eq] at checked
    rcases checked with ⟨⟨rfl,total⟩,_⟩
    obtain ⟨word,computed⟩ := ByteQuery.scalarTotal_sound env.words condition total
    cases ho : outer.eval env with
    | none => simp [Plan.eval,ho]
    | some first =>
      cases hp : header.eval env with
      | none => simp [Plan.eval,choose_eval,computed,ho,hp]
      | some second =>
        by_cases zero : word.toNat = 0 <;>
          simp [Plan.eval,choose_eval,computed,ho,hp,zero,Value.eval,concat_empty_inside]
  · rfl
  · rfl

def passWith (scope : Scope) : Plan → Plan
  | .value bytes => .value bytes
  | .fallback window => .fallback window
  | .concat left right => completePrefix scope (passWith scope left) (passWith scope right)
  | .slice bytes offset size => .slice (passWith scope bytes) offset size
  | .select condition yes no => commonWith scope condition (passWith scope yes) (passWith scope no)
  | .guarded tests yes no => .guarded tests (passWith scope yes) (passWith scope no)

theorem passWith_eval (env : Environment) (scope : Scope) (plan : Plan) :
    (passWith scope plan).eval env = plan.eval env := by
  induction plan with
  | value | fallback => rfl
  | concat left right ih jh =>
      rw [passWith,completePrefix_eval]
      simp only [Plan.eval,ih,jh]
  | slice bytes offset size ih => simp only [passWith,Plan.eval,ih]
  | select condition yes no ih jh =>
      rw [passWith,commonWith_eval]
      simp only [Plan.eval,ih,jh]
  | guarded tests yes no ih jh => simp only [passWith,Plan.eval,ih,jh]

def nodes : Plan → Nat
  | .concat left right | .select _ left right | .guarded _ left right => 1+nodes left+nodes right
  | .slice bytes _ _ => 1+nodes bytes
  | .value _ | .fallback _ => 1

def reportWith (scope : Scope) (plan : Plan) : Analysis.FixedPoint.Result Plan :=
  Analysis.FixedPoint.iterate (passWith scope) (min 127 (nodes plan)+1) plan

def shareWith (scope : Scope) (plan : Plan) : Plan := (reportWith scope plan).accepted plan

theorem shareWith_eval (env : Environment) (scope : Scope) (plan : Plan) :
    (shareWith scope plan).eval env = plan.eval env :=
  Analysis.FixedPoint.accepted_related (passWith scope) (fun a b => a.eval env = b.eval env)
    (fun _ => rfl) (fun a b => a.trans b) (passWith_eval env scope) _ plan

theorem reportWith_fixed (scope : Scope) (plan : Plan) (stable : (reportWith scope plan).stable = true) :
    passWith scope (reportWith scope plan).candidate = (reportWith scope plan).candidate :=
  Analysis.FixedPoint.stable_fixed (passWith scope) _ plan stable

def pass : Plan → Plan := passWith {}
def report : Plan → Analysis.FixedPoint.Result Plan := reportWith {}
def share : Plan → Plan := shareWith {}

theorem pass_eval (env : Environment) (plan : Plan) : (pass plan).eval env = plan.eval env :=
  passWith_eval env {} plan

theorem share_eval (env : Environment) (plan : Plan) : (share plan).eval env = plan.eval env :=
  shareWith_eval env {} plan

theorem report_fixed (plan : Plan) (stable : (report plan).stable = true) :
    pass (report plan).candidate = (report plan).candidate :=
  reportWith_fixed {} plan stable

end Decompiler.Reading.LayoutSharing
