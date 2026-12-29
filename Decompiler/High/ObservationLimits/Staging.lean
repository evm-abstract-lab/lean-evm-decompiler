import EvmLang.Native
import Batteries.Tactic.OpenPrivate

/-!
An invocation of a typed native operation stages its exact operand count.
This is a theorem about EvmLang.High.stage, including both borrowed views
and the private buffer used by a logical bytes argument.
-/
namespace Decompiler.High.ObservationLimits
open EvmSemantics EVM EvmLang EvmLang.High EvmLang.Pure
open private EvmLang.High.stage EvmLang.High.operation EvmLang.High.nativeInputs from EvmLang.Native

/-- A scratch bytes argument to a message also installs two zero
    output operands. Borrowed output windows supply those explicitly. -/
private def trailing : Operation → Nat
  | .System .CALL | .System .CALLCODE | .System .STATICCALL | .System .DELEGATECALL => 2
  | _ => 0

private def arity (op : Operation) : Kind → Nat
  | .bytes => 2 + trailing op
  | .view => 2
  | _ => 1

private def total (op : Operation) (kinds : List Kind) : Nat :=
  (kinds.map (arity op)).sum

private abbrev Acc := Array UInt256 × Option ByteArray

private def count (op : Operation) (z : Acc) :=
  z.1.size + if z.2.isSome then trailing op else 0

private theorem staging_loop (op : Operation)
    {step : Scalar → Acc → Option (ForInStep Acc)}
    {args : List Scalar} {start stop : Acc} (ran : forIn args start step = some stop)
    (more : ∀ x a b, step x a = some b →
      ∃ next, b = .yield next ∧ count op next = count op a + arity op (ScalarKind x)) :
    count op stop = count op start + total op (args.map ScalarKind) := by
  induction args generalizing start with
  | nil =>
    have h : start = stop := Option.some.inj ran
    simp [h,total]
  | cons x xs ih =>
    rw [List.forIn_cons] at ran
    cases hs : step x start with
    | none => simp [hs] at ran
    | some result =>
      obtain ⟨next,rfl,incr⟩ := more _ _ _ hs
      rw [hs] at ran
      have recursed := ih (start := next) ran
      simp only [total,List.map_cons,List.sum_cons] at recursed ⊢
      omega

theorem stage_size {s : State} {op : Operation} {args : List Scalar} {t : State} {scratch : Bool}
    (staged : EvmLang.High.stage s args op = some (t,scratch)) :
    t.stack.length = total op (args.map ScalarKind) := by
  unfold EvmLang.High.stage at staged
  simp only [bind, Option.bind_eq_some_iff] at staged
  obtain ⟨⟨words,window⟩,ran,done⟩ := staged
  have loop := staging_loop op ran
  have steps := loop (by
    rintro a ⟨acc,win⟩ b ok
    cases a with
    | bytes bs =>
      cases win with
      | none =>
        by_cases fits : bs.length < UInt256.size
        · simp [guard,fits] at ok
          subst b
          exact ⟨_,rfl,by simp [count,arity,ScalarKind]; omega⟩
        · simp [guard,fits] at ok
          contradiction
      | some _ => contradiction
    | uint | sint | view =>
      simp [Scalar.numeric] at ok
      subst b
      exact ⟨_,rfl,by simp [count,arity,ScalarKind]; omega⟩
    | _ => contradiction)
  cases window with
  | none =>
    cases done
    simpa [count] using steps
  | some data =>
    cases done
    simp only [count,Option.isSome_some,Option.isSome_none,Array.size_empty] at steps
    cases op <;> try simpa [trailing] using steps
    case System kind =>
      cases kind <;> simpa [trailing] using steps

/-- Check every operation selected by the fixed name table against
    the actual type signature, including each alternate spelling. -/
private theorem signature {name : String} {op : Operation}
    (pick : EvmLang.High.operation name = some op) :
    total op (EvmLang.High.nativeInputs name op) = op.popArity := by
  unfold EvmLang.High.operation at pick
  split at pick <;> cases pick <;> rfl

theorem invoke_arity {name : String} {op : Operation} {args : List Scalar} {s t : State}
    {scratch : Bool} (pick : EvmLang.High.operation name = some op)
    (types : EvmLang.High.nativeInputs name op = args.map ScalarKind)
    (ran : EvmLang.High.stage s args op = some (t,scratch)) :
    t.stack.length = op.popArity := by
  rw [stage_size ran, ← types, signature pick]

end Decompiler.High.ObservationLimits
