import Decompiler.Proof.Readback
import Decompiler.Proof.Checkpoint

namespace Decompiler.Proof

set_option linter.unusedSimpArgs false

open EvmSemantics EVM IR

private theorem next_one (pc : UInt256) : pc + UInt256.ofNat 1 = pc.succ := rfl

private theorem mappedEffect (s : State) (k : Nat) (p : Plan UInt256) (rest : p.remaining = s.stack.drop k)
    (res : EffectResult) :
    (Update.effect res).map (observeUpdate s s.pc.succ p) = effectFrame s k res := by
  cases res with
  | error => rfl
  | ok val => obtain ⟨w,v⟩ := val; cases v <;> simp only [Update.effect, observeUpdate, effectFrame, rest, Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

private theorem mappedSystem (s : State) (k : Nat) (p : Plan UInt256) (rest : p.remaining = s.stack.drop k)
    (res : Except ExecutionException SystemResult) :
    (Update.systemResult res).map (observeUpdate s s.pc.succ p) = systemFrame s k res := by
  cases res with
  | error => rfl
  | ok out => cases out <;> simp only [Update.systemResult, observeUpdate, systemFrame, rest, Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

private theorem mappedScalar (s t : State) (f : Scalar) (p : Plan UInt256)
    (rest : p.remaining = s.stack.drop f.arity) (original : t.pc = s.pc)
    (counter : t.execLength = s.execLength)
    (frames : t.callStack = s.callStack) (halt : t.halt = s.halt) :
    (do let (v,g) ← f.eval (s.stack.take f.arity) s.fork t.gasAvailable
        pure (Update.advance {t.toSharedState with gasAvailable := g} (some v))).map
          (observeUpdate s s.pc.succ p) = scalarFrame f s t := by
  cases h : f.eval (s.stack.take f.arity) s.fork t.gasAvailable with
  | error => simp only [h,scalarFrame,Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | ok pair =>
    obtain ⟨v,g⟩ := pair
    simp only [h, scalarFrame, observeUpdate, rest, State.replaceStackAndIncrPC, original, counter, frames, halt, next_one,Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem checkpoint_map (c : Code) (s : State) (i : Instruction) :
    checkpoint c s i = finish s ((i.eval c.targets s.pc s.toSharedState s.stack.length
        (s.stack.take i.required)).map (observeUpdate s (s.pc+UInt256.ofNat i.span) (i.specialize s.stack))) := by
  unfold checkpoint
  change (match i.eval c.targets s.pc s.toSharedState s.stack.length (s.stack.take i.required) with
    | .error e => _ | .ok u => _) = _
  cases i.eval c.targets s.pc s.toSharedState s.stack.length (s.stack.take i.required) <;> rfl

private theorem scalar_arity (op : Operation.StopArithOps) {f : Scalar} (h : Scalar.arith op = some f) :
    (Operation.StopArith op).popArity = f.arity := by cases op <;> cases h <;> rfl

private theorem compare_arity (op : Operation.CompareBitwiseOps) :
    (Operation.CompBit op).popArity = (Scalar.compare op).arity := by cases op <;> rfl

private theorem alias_ok (xs : List UInt256) (k : Nat) (h : ¬xs.length < k+1) :
    ∃ x, xs[k]? = some x := ⟨xs[k]'(by omega),getElem?_pos ..⟩

private theorem exchange_ok (xs : List UInt256) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length) :
    ∃ ys, xs.exchange a b = some ys := by simp [List.exchange, getElem?_pos xs a ha, getElem?_pos xs b hb]

private theorem exchange_bad (xs : List UInt256) (a b : Nat) (bad : xs.length ≤ a ∨ xs.length ≤ b) :
    xs.exchange a b = none := by
  rcases bad with ha | hb
  · simp [List.exchange,List.getElem?_eq_none ha]
  · simp [List.exchange,List.getElem?_eq_none hb]

private def ordinaryAction : Action → Prop
  | .branch _ | .unavailable => False
  | _ => True

private theorem ordinary (c : Code) (s : State) (op : Operation) (imm : Option (UInt256 × Nat))
    (a : Action) (span : Nat) (regular : ordinaryAction a)
    (body : ∀ h : Gas.baseCost s.fork op ≤ s.gasAvailable,
      let i : Instruction := ⟨a,Gas.baseCost s.fork op,op.popArity,op.pushArity,span⟩
      (i.paid s.pc s.toSharedState (s.consumeGas _ h).toSharedState s.stack.length
        (s.stack.take op.popArity)).map
          (observeUpdate s (s.pc + UInt256.ofNat span) (i.specialize s.stack)) =
        paidOperation s (s.consumeGas _ h) op imm) :
    checkpoint c s ⟨a,Gas.baseCost s.fork op,op.popArity,op.pushArity,span⟩ =
      finish s (operation s op imm) := by
  let i : Instruction := ⟨a,Gas.baseCost s.fork op,op.popArity,op.pushArity,span⟩
  have localLaw : ∀ args, i.eval c.targets s.pc s.toSharedState s.stack.length args =
      i.localEval s.pc s.toSharedState s.stack.length args := by
    cases a <;> first | contradiction | intro; rfl
  rw [checkpoint_map]
  change finish s ((i.eval _ _ _ _ _).map _) = _
  rw [localLaw]
  by_cases cap : s.stack.length + op.pushArity > 1024 + op.popArity
  · simp only [i,Instruction.localEval,operation,ite_eq_left cap]; rfl
  by_cases gas : Gas.baseCost s.fork op ≤ s.gasAvailable
  · simp only [i,Instruction.localEval,operation,ite_eq_right cap,ite_eq_left gas,dite_eq_left gas]
    exact congrArg (finish s) (body gas)
  · simp only [i,Instruction.localEval,operation,ite_eq_right cap,ite_eq_right gas,dite_eq_right gas]; rfl

private theorem plainScalar (c : Code) (s : State) (op : Operation) (imm : Option (UInt256 × Nat))
    (f : Scalar) (arity : op.popArity = f.arity)
    (choose : ∀ t, paidOperation s t op imm = scalarFrame f s t) :
    checkpoint c s ⟨.expression f,Gas.baseCost s.fork op,op.popArity,op.pushArity,1⟩ = finish s (operation s op imm) := by
  apply ordinary c s op imm (.expression f) 1 True.intro
  intro paid
  dsimp only
  rw [choose]
  dsimp only [Instruction.paid]
  simp only [arity]
  apply mappedScalar <;> rfl

private theorem branchArgs (b : Branch) (labels : Targets) (xs : List UInt256) (gas : Nat) :
    let args := xs.take (if b.conditional then 2 else 1)
    b.run labels ⟨args[0]?,args[1]?,xs.length⟩ gas =
      b.run labels ⟨xs.head?,xs[1]?,xs.length⟩ gas := by
  obtain ⟨cond,fall⟩ := b
  cases cond <;> rcases xs with _ | ⟨a,_ | ⟨v,tail⟩⟩ <;> rfl

private theorem observeBranch (s : State) (b : Branch) (plan : Plan UInt256)
    (rest : plan.remaining = s.stack.drop (if b.conditional then 2 else 1)) (result : Except ExecutionException Nat) :
    (match (do let pc ← result
               pure (Update.enter {s.toSharedState with gasAvailable := s.gasAvailable-b.cost} (UInt256.ofNat pc))) with
     | .error e => {s with halt := .Exception e}
     | .ok change => observeUpdate s s.pc.succ plan change) =
    (match result with
     | .error e => {s with halt := .Exception e}
     | .ok pc => {s with pc := UInt256.ofNat pc, stack := s.stack.drop (if b.conditional then 2 else 1),
                         gasAvailable := s.gasAvailable - b.cost}) := by
  cases result <;> simp only [observeUpdate, rest, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem branchNode (c : Code) (s : State) (cond : Bool) (imm : Option (UInt256 × Nat)) :
    let op := if cond then Operation.JUMPI else Operation.JUMP
    checkpoint c s (Instruction.lower s.fork (some (op,imm))) = branchFrame c ⟨cond,s.pc.succ.toNat⟩ s := by
  let b : Branch := ⟨cond,s.pc.succ.toNat⟩
  have common := observeBranch s b
    ((Instruction.mk (.branch cond) b.cost (if cond then 2 else 1) 0 1).specialize s.stack) rfl
    (b.run c.targets ⟨s.stack.head?,s.stack[1]?,s.stack.length⟩ s.gasAvailable)
  have prefixEq := branchArgs b c.targets s.stack s.gasAvailable
  cases cond <;>
    simp only [b, branchFrame, checkpoint, Instruction.lower, Instruction.eval, Instruction.specialize,
      Operation.popArity, Operation.pushArity, Gas.baseCost, next_one, Branch.cost, Bool.false_eq_true,
      ↓reduceIte, Id.run, pure] at common prefixEq ⊢
  all_goals rw [prefixEq]; exact common

private theorem aliasPaid (s : State) (fee k produced span : Nat) (charged : fee ≤ s.gasAvailable) :
    let i : Instruction := ⟨.checkpoint (.alias k),fee,k+1,produced,span⟩
    (i.paid s.pc s.toSharedState (s.consumeGas fee charged).toSharedState s.stack.length (s.stack.take i.required)).map
      (observeUpdate s (s.pc + UInt256.ofNat span) (i.specialize s.stack)) =
    duplicate (s.consumeGas fee charged) k span := by
  by_cases short : s.stack.length < k+1
  · have missing : s.stack[k]? = none := List.getElem?_eq_none (by omega)
    simp only [Instruction.paid, ite_eq_left short, duplicate, State.consumeGas, missing,
      Except.map, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · obtain ⟨v,h⟩ := alias_ok s.stack k short
    simp only [Instruction.paid, ite_eq_right short, Instruction.specialize, observeUpdate, duplicate, h,
      Option.map_some, Option.getD_some, Except.map, State.consumeGas, Except.pure, Pure.pure, State.replaceStackAndIncrPC]

private theorem exchangePaid (s : State) (fee a b required produced span : Nat) (charged : fee ≤ s.gasAvailable)
    (arity : required = max a b + 1) :
    let i : Instruction := ⟨.checkpoint (.exchange a b),fee,required,produced,span⟩
    (i.paid s.pc s.toSharedState (s.consumeGas fee charged).toSharedState s.stack.length (s.stack.take i.required)).map
      (observeUpdate s (s.pc + UInt256.ofNat span) (i.specialize s.stack)) =
    Decompiler.Proof.exchange (s.consumeGas fee charged) a b span := by
  by_cases short : s.stack.length < required
  · have missing := exchange_bad s.stack a b (by omega)
    simp only [Instruction.paid, ite_eq_left short, Decompiler.Proof.exchange, State.consumeGas, missing,
      Except.map, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · obtain ⟨v,h⟩ := exchange_ok s.stack a b (by omega) (by omega)
    simp only [Instruction.paid, ite_eq_right short, Instruction.specialize, observeUpdate, Decompiler.Proof.exchange,
      h, Option.getD_some, Except.map, State.consumeGas, Except.pure, Pure.pure, State.replaceStackAndIncrPC]

theorem checkpoint_lower (c : Code) (s : State) (dec : Decoded) :
    checkpoint c s (Instruction.lower s.fork dec) =
      match dec with
      | none => {s with halt := .Exception .InvalidInstruction}
      | some (.JUMP,_) => branchFrame c ⟨false,s.pc.succ.toNat⟩ s
      | some (.JUMPI,_) => branchFrame c ⟨true,s.pc.succ.toNat⟩ s
      | some (op,imm) => finish s (operation s op imm) := by
  cases dec with
  | none => rfl
  | some pair =>
    obtain ⟨op,imm⟩ := pair
    cases op with
    | StopArith a =>
      cases a <;> first | (apply plainScalar <;> first | rfl | (intro; rfl)) | skip
      apply ordinary <;> first | exact True.intro | skip
      intro paid
      rfl
    | CompBit a => exact plainScalar c s (.CompBit a) imm (Scalar.compare a) (compare_arity a) (fun _ => rfl)
    | Env a => apply ordinary <;> first | exact True.intro | skip; intro paid; apply mappedEffect; rfl
    | Block a => apply ordinary <;> first | exact True.intro | skip; intro paid; apply mappedEffect; rfl
    | Keccak a => cases a; apply ordinary <;> first | exact True.intro | skip; intro paid; apply mappedEffect; rfl
    | Log a => apply ordinary <;> first | exact True.intro | skip; intro paid; apply mappedEffect; rfl
    | System a => apply ordinary <;> first | exact True.intro | skip; intro paid; apply mappedSystem; rfl
    | StackMemFlow a =>
      cases a <;> first | exact branchNode c s false imm | exact branchNode c s true imm | skip
      all_goals apply ordinary <;> first | exact True.intro | skip; intro paid
      all_goals first | (apply mappedEffect; rfl) | rfl | skip
      case POP.body => obtain ⟨w,pc,xs,n,h,frames⟩ := s; cases xs <;> rfl
    | Push p =>
      obtain ⟨⟨width,h⟩⟩ := p
      cases width <;> cases imm <;> first | apply ordinary <;> first | exact True.intro | skip | skip
      all_goals intro paid
      all_goals first | rfl | (rename_i val; obtain ⟨v,n⟩ := val; rfl)
    | Dup a => apply ordinary <;> first | exact True.intro | skip; intro paid; apply aliasPaid
    | DupN a => apply ordinary <;> first | exact True.intro | skip; intro paid; apply aliasPaid
    | Swap a => apply ordinary <;> first | exact True.intro | skip; intro paid; apply exchangePaid; simp [Operation.popArity]
    | SwapN a => apply ordinary <;> first | exact True.intro | skip; intro paid; apply exchangePaid; simp [Operation.popArity]
    | Exchange a => apply ordinary <;> first | exact True.intro | skip; intro paid; apply exchangePaid; rfl

end Decompiler.Proof
