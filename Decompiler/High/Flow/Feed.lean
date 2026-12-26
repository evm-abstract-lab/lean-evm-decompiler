import Decompiler.High.Flow.Message
import Decompiler.High.Flow.Effects

/-!
Evaluate the gas operand in place when its producer occurs immediately
before a message instruction. Only structural, silent machine transitions
separate the gas sample from consuming its value. The original instructions
each retain their own charging, events and exceptional path.
-/
namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

private def Message.restShape (k : Message) : InputShape :=
  match inputShape k.op with
  | .word tail => tail
  | _ => .words

private theorem Message.first (k : Message) (v : UInt256) (xs : List UInt256) :
    (inputShape k.op).values (v::xs) = .uint v :: k.restShape.values xs := by
  cases k <;> rfl

/-- A checked nullary word producer may supply the first operand directly.
    The other operands must be evaluated *after* its source transition,
    including on message instructions with two buffer views. -/
def fedMessage {src pc port} (o : WordRule) (head : Dispatcher.Valid src pc o.op none)
    (empty : o.op.popArity = 0) (k : Message) (site : Dispatcher.Valid src (pc+1) k.op none)
    (args rest : List Arg) (arity : args.length+1 = k.op.popArity)
    (room : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity)
    (cap : (args++rest).length+1+k.op.pushArity ≤ 1024+k.op.popArity)
    (reply : Reply src (pc+1+1) rest port) : Region src pc (args++rest) port where
  body := replyExpr reply.id (.apply k.name [] (.apply o.name [] [] :: k.restShape.exprs args)) reply.body
  closes := by
    intro d s env ks vs r vals sc inside
    have original := vals
    rw [arguments_append] at vals
    cases inputsOK : arguments env args <;> simp [inputsOK] at vals
    cases restOK : arguments env rest <;> simp [restOK] at vals
    rename_i xs remaining
    subst vs
    let save := replyKont reply.id reply.body
    let t := Target.prim k.name []
    let restArgs := k.restShape.exprs args
    let first := Expr.apply o.name [] []
    let e := Expr.apply k.name [] (first::restArgs)
    let cut := Kont.collect t [] restArgs
    have enter : d.step (machine s env ks (.eval (replyExpr reply.id e reply.body))) =
        some (machine s env (save::ks) (.eval e),[]) := by
      apply liveStep r
      unfold save
      cases reply.id <;> rfl
    have call : d.step (machine s env (save::ks) (.eval e)) =
        some (machine s env (save::ks) (.args t [] (first::restArgs)),[]) := liveStep r rfl
    have take : d.step (machine s env (save::ks) (.args t [] (first::restArgs))) =
        some (machine s env (cut::save::ks) (.eval first),[]) := liveStep r rfl
    have begin : d.step (machine s env (cut::save::ks) (.eval first)) =
        some (machine s env (cut::save::ks) (.args (.prim o.name []) [] []),[]) := liveStep r rfl
    obtain ⟨hi,values,es,run,top,events,finish⟩ := o.mirror s pc [] (xs++remaining) r empty.symm
    simp only [List.nil_append] at events finish
    rw [InputShape.values_nil] at run
    have invoke := nativeStep (d := d) (env := env) (ks := cut::save::ks) r o.enters run top
    have high := scopes enter (scopes call (scopes take (scopes begin
      (show Segment (language d) _ es _ from ⟨0,Steps.one invoke⟩))))
    have low := lowStep r (instruction r head (argLength original ▸ room))
    rw [instructionEvents r head,events] at low
    rcases finish with done | ⟨v,rfl,arrived,ready⟩
    · exact Open.join ⟨0,Steps.one low⟩ high (Open.done done.1 done.2)
    · rw [arrived] at low
      change UInt256 at v
      apply Open.join ⟨0,Steps.one low⟩ high
      have collect : d.step (machine hi env (cut::save::ks) (.values [.uint v])) =
          some (machine hi env (save::ks) (.args t [.uint v] restArgs),[]) := liveStep ready rfl
      apply preparedMessage (xs := v::xs) k site reply ready restOK sc inside
      · exact (congrArg Nat.succ (argLength inputsOK)).trans arity
      · rw [List.cons_append,List.length_cons,argLength original]
        exact cap
      · rw [k.first,List.reverse_cons]
        exact (Silent.one collect).then (k.restShape.evaluate ready t args xs [.uint v] inputsOK)

end Decompiler.High.Flow
