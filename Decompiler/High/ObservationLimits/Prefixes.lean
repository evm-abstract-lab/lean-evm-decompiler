import Decompiler.High.ObservationLimits.MachineSteps
import DecompilerBase.Formal.Equivalence

/-!
The conclusion constrains exactly the part of a trace ending at its first
attempt, or the entire trace when no attempt occurs. A child is unrestricted
after this prefix. No termination, source binding, typing, or gas assumption
is required of the structured document.
-/
namespace Decompiler.High.ObservationLimits
open EvmLang EvmLang.High DecompilerBase.Structured

def ThroughAttempt : List Event → Prop
  | [] => True
  | e::es => Explicit e ∧ (Before e → ThroughAttempt es)

private theorem join {es more : List Event} (localOK : ∀ e ∈ es, Explicit e)
    (rest : NoAttempt es → ThroughAttempt more) :
    ThroughAttempt (es ++ more) := by
  induction es with
  | nil => exact rest (by simp [NoAttempt])
  | cons e es ih =>
    refine ⟨localOK e (by simp), fun old => ?_⟩
    apply ih (fun a h => localOK a (List.mem_cons_of_mem _ h))
    intro later
    apply rest
    intro a mem
    rcases List.mem_cons.mp mem with rfl | member
    · exact old
    · exact later a member

private theorem left (es more : List Event) (ok : ThroughAttempt (es ++ more)) :
    ThroughAttempt es := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨ok.1,fun pre => ih (ok.2 pre)⟩

theorem through_steps {d : Document} {n : Nat} {m t : Machine} {es : List Event}
    (start : Initial m.control) (path : Steps (language d) n m es t) :
    ThroughAttempt es := by
  induction path with
  | nil => trivial
  | cons step _ ih =>
    have batch := step_checked (d := d) start step
    exact join batch.1 (fun none => ih (batch.2 none))

/-- The prefix need not end exactly at a machine transition. -/
theorem through_prefix {d : Document} {i : Input} {es : List Event}
    (pre : DecompilerBase.Structured.Prefix (language d) (d.start i) es) : ThroughAttempt es := by
  obtain ⟨_,more,_,path⟩ := pre
  exact left es more (through_steps (m := d.start i) True.intro path)

theorem before_attempt {d : Document} {i : Input} {xs ys : List Event} {e : Event}
    (early : NoAttempt xs) (pre : DecompilerBase.Structured.Prefix (language d) (d.start i) (xs ++ e::ys)) :
    Explicit e := by
  have h := through_prefix pre
  clear pre
  induction xs with
  | nil => exact h.1
  | cons x xs ih =>
    exact ih (fun a mem => early a (List.mem_cons_of_mem _ mem)) (h.2 (early x (by simp)))

theorem first_explicit {d : Document} {i : Input} {e : Event} {rest : List Event}
    (pre : DecompilerBase.Structured.Prefix (language d) (d.start i) (e::rest)) : Explicit e :=
  (through_prefix pre).1

theorem destroy_has_beneficiary {d : Document} {i : Input} {owner beneficiary balance halt world rest}
    (pre : DecompilerBase.Structured.Prefix (language d) (d.start i) (.destroy owner beneficiary balance halt world :: rest)) :
    ∃ v, beneficiary = some v :=
  Option.isSome_iff_exists.mp (first_explicit pre)

theorem call_has_inputs {d : Document} {i : Input} {req : Request} {world rest}
    (pre : DecompilerBase.Structured.Prefix (language d) (d.start i) (.attempt req world :: rest))
    (call : req.kind = .CALL) :
    req.gasArgument.isSome ∧ req.target.isSome ∧ req.value.isSome ∧ req.input.isSome := by
  have present : Supplied req := first_explicit pre
  simpa only [Supplied,call] using present

private theorem report_steps (d : Document) (budget : Nat) (m : Machine) (rev : List Event) :
    ∃ n es, Steps (language d) n m es (runFrom d m budget rev).state ∧
      (runFrom d m budget rev).events = rev.reverse ++ es := by
  induction budget generalizing m rev with
  | zero =>
    cases live : m.done <;> simp only [runFrom,live,Bool.false_eq_true,ite_true,ite_false]
    all_goals exact ⟨0,[],.nil _,by simp⟩
  | succ n ih =>
    by_cases final : m.done = true
    · rw [runFrom,ite_eq_left final]
      exact ⟨0,[],.nil _,by simp⟩
    rw [runFrom,ite_eq_right final]
    cases step : d.step m with
    | none => exact ⟨0,[],.nil _,by simp⟩
    | some answer =>
      obtain ⟨t,batch⟩ := answer
      obtain ⟨k,es,path,ok⟩ := ih t (batch.reverse ++ rev)
      exact ⟨k+1,batch ++ es,.cons step path,by simpa using ok⟩

/-- Also covers incomplete reports and the prefix before a stuck state. -/
theorem through_run (d : Document) (i : Input) (budget : Nat) :
    ThroughAttempt (d.run i budget).events := by
  obtain ⟨_,_,path,events⟩ := report_steps d budget (d.start i) []
  unfold Document.run
  rw [events]
  exact through_steps (m := d.start i) True.intro path

theorem through_checked {d : Document} {i : Input} {budget : Nat} {report : Report}
    (ran : d.runChecked i budget = some report) : ThroughAttempt report.events := by
  unfold Document.runChecked at ran
  split at ran
  · cases ran
    exact through_run d i budget
  · contradiction

end Decompiler.High.ObservationLimits
