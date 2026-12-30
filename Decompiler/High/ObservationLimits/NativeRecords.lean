import Decompiler.High.ObservationLimits.Staging

/-!
A successful transition of an expression-language primitive has all
recorded inputs. This says nothing about its EVM outcome. A failed or
reverted call may still provide no return values.
-/
namespace Decompiler.High.ObservationLimits
open EvmSemantics EVM EvmLang EvmLang.High EvmLang.Pure
open private EvmLang.High.request EvmLang.High.storageAccess from EvmLang.Events

/-- All inputs that the request format actually records are present. -/
def Supplied (r : Request) : Prop :=
  match r.kind with
  | .CALL | .CALLCODE =>
    r.gasArgument.isSome ∧ r.target.isSome ∧ r.value.isSome ∧ r.input.isSome
  | .DELEGATECALL | .STATICCALL =>
    r.gasArgument.isSome ∧ r.target.isSome ∧ r.input.isSome
  | .CREATE => r.value.isSome ∧ r.input.isSome
  | .CREATE2 => r.value.isSome ∧ r.input.isSome ∧ r.salt.isSome
  | _ => True

/-- A log, gas read, child boundary, or exit has no optional operand
    in this projection. Read results can legitimately be absent. -/
def Explicit : Event → Prop
  | .attempt r _ => Supplied r
  | .destroy _ b _ _ _ => b.isSome
  | .storage a => a.key.isSome ∧ (a.write = true → a.value.isSome)
  | _ => True

/-- The external bytecode interpreter can only run for these six kinds. -/
def Blocked : Option Operation → Prop
  | some (.System .CALL) | some (.System .CALLCODE) | some (.System .STATICCALL)
  | some (.System .DELEGATECALL) | some (.System .CREATE) | some (.System .CREATE2) => False
  | _ => True

/-- A step may continue the prefix argument only until a call or
    creation is attempted. The attempt itself is checked. -/
def Before (e : Event) : Prop :=
  match e with
  | .attempt .. => False
  | _ => True

def NoAttempt (es : List Event) : Prop := ∀ e ∈ es, Before e

/-- A local step checks the complete batch. In the absence of a call
    or creation attempt its successor remains subject to the invariant. -/
def Checked (next : Prop) (es : List Event) : Prop :=
  (∀ e ∈ es, Explicit e) ∧ (NoAttempt es → next)

theorem Checked.map {a b : Prop} {es : List Event} (h : Checked a es) (f : a → b) :
    Checked b es :=
  ⟨h.1,fun no => f (h.2 no)⟩

theorem Checked.empty {p : Prop} (h : p) : Checked p [] :=
  ⟨by simp,fun _ => h⟩

theorem Checked.exit {p : Prop} (s : State) (h : p) : Checked p (observeExit s) := by
  exact ⟨by unfold observeExit; split <;> simp [Explicit], fun _ => h⟩

private theorem fields {s t : State} {k : Operation.SystemOps}
    (size : s.stack.length = (Operation.System k).popArity) :
    Supplied (EvmLang.High.request s t k) := by
  have head (pos : 0 < s.stack.length) : s.stack.head?.isSome := by
    cases h : s.stack <;> simp_all only [List.length_nil,Nat.lt_irrefl,List.head?_cons,Option.isSome_some]
  have word (i : Nat) (pos : i < s.stack.length) : s.stack[i]?.isSome := by
    rw [List.getElem?_eq_getElem pos]; rfl
  have data (i : Nat) (pos : i+1 < s.stack.length) : (payloadAt s i).isSome := by
    simp [payloadAt,List.getElem?_eq_getElem pos,List.getElem?_eq_getElem (show i < s.stack.length by omega)]
  cases k <;> try trivial
  case CALL | CALLCODE =>
    change s.stack.length = 7 at size
    exact ⟨head (by omega), word 1 (by omega),word 2 (by omega),data 3 (by omega)⟩
  case STATICCALL | DELEGATECALL =>
    change s.stack.length = 6 at size
    exact ⟨head (by omega),word 1 (by omega),data 2 (by omega)⟩
  case CREATE =>
    change s.stack.length = 3 at size
    exact ⟨head (by omega),data 1 (by omega)⟩
  case CREATE2 =>
    change s.stack.length = 4 at size
    exact ⟨head (by omega),data 1 (by omega),word 3 (by omega)⟩

theorem op_checked {s : State} (t : State) {op : Operation}
    (size : s.stack.length = op.popArity) :
    Checked (Blocked (some op)) (operationEvents op s t ++ observeExit t) := by
  have first : ∀ e ∈ operationEvents op s t, Explicit e := by
    cases op <;> try solve | simp [operationEvents]
    case System k =>
      have args := fields (t := t) (k := k) size
      cases k <;> try solve | simp [operationEvents]
      case SELFDESTRUCT =>
        change s.stack.length = 1 at size
        cases eq : s.stack with
        | nil => simp [eq] at size
        | cons => simp [operationEvents,Explicit,eq]
      all_goals
        simp only [operationEvents]
        split <;> simp [Explicit,args]
    case StackMemFlow k =>
      cases k <;> try solve | simp [operationEvents]
      case SLOAD | TLOAD | SSTORE | TSTORE =>
        cases eq : s.stack with
        | nil => cases (show 0 = _ from eq ▸ size)
        | cons x xs =>
          cases xs <;> simp [operationEvents,Explicit,EvmLang.High.storageAccess,eq]
          all_goals cases (show 1 = _ from eq ▸ size)
      case GAS =>
        simp only [operationEvents]
        split <;> cases e : t.stack.head? <;> simp [Explicit]
    case Log l =>
      simp only [operationEvents]
      split <;> cases e : t.substate.logSeries.back? <;> simp [Explicit]
  constructor
  · intro e h
    rcases List.mem_append.mp h with he|he
    · exact first e he
    · exact (Checked.exit t True.intro).1 e he
  · intro no
    cases op <;> try trivial
    case System k =>
      cases k <;> try trivial
      all_goals
        exact no (.attempt _ _) (by simp [operationEvents]; exact .inl ⟨rfl,rfl⟩)

end Decompiler.High.ObservationLimits
