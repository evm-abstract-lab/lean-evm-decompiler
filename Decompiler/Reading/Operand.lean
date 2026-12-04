import Decompiler.Osaka

namespace Decompiler.Reading.Operand

open EvmSemantics EVM

/-- The exact stack suffix preserved on a successful source step. Fresh words
    from loads, arithmetic and environmental operations have arbitrary values. -/
inductive Effect where
  | literal (word : UInt256)
  | dup (slot : Nat)
  | swap (slot : Nat)
  | binary (apply : UInt256 → UInt256 → UInt256)
  | shift (pops pushes : Nat)
  | unknown
  deriving Inhabited

def effectOf (op : Operation) (imm : Option (UInt256 × Nat)) : Effect :=
  match op with
  | .Push p => if p.width.val == 0 then .literal 0 else (imm.map fun i => .literal i.1).getD .unknown
  | .StopArith .ADD => .binary UInt256.add
  | .StopArith .SUB => .binary UInt256.sub
  | .StopArith .MUL => .binary UInt256.mul
  | .CompBit .AND => .binary UInt256.land
  | .CompBit .OR => .binary UInt256.lor
  | .CompBit .XOR => .binary UInt256.xor
  | .CompBit .SHL => .binary fun k v => UInt256.shiftLeft v k
  | .CompBit .SHR => .binary fun k v => UInt256.shiftRight v k
  | .Dup d => .dup d.idx.val
  | .Swap d => .swap (d.idx.val+1)
  | .System _ | .DupN _ | .SwapN _ | .Exchange _ => .unknown
  | op => .shift op.popArity op.pushArity

def Effect.Describes (before after : List UInt256) : Effect → Prop
  | .literal w => after = w :: before
  | .dup d => ∃ w, before[d]? = some w ∧ after = w :: before
  | .swap d => before.exchange 0 d = some after
  | .binary f => after.drop 1 = before.drop 2 ∧ 1 ≤ after.length ∧
      ∀ a b, before[0]? = some a → before[1]? = some b → after[0]? = some (f a b)
  | .shift p q => after.drop q = before.drop p ∧ q ≤ after.length
  | .unknown => True

private def stateEffect (s : State) : Effect :=
  (s.decodedOp.map (fun op => effectOf op (s.decoded.bind Prod.snd))).getD .unknown

set_option maxHeartbeats 4800000 in
private theorem running_effect {s t : State} (step : StepRunning s t) (next : t.halt = .Running) :
    (stateEffect s).Describes s.stack t.stack := by
  cases step
  case pushN k data width pos decoded gas cap =>
    have nz : k ≠ 0 := by intro h; subst k; exact Nat.lt_irrefl 0 pos
    simp [stateEffect, State.decodedOp, decoded, effectOf, Effect.Describes, nz]
  all_goals try contradiction
  all_goals unfold stateEffect
  all_goals simp only [*]
  all_goals try simp [effectOf, Effect.Describes, Operation.popArity, Operation.pushArity]
  case add => rfl
  case mul => rfl
  case sub => rfl
  case push0 => rfl
  case dup => assumption
  case swap => assumption
  case log n offset size topics rest hop perm sizeeq stk gas cap =>
    rw [← sizeeq]
    simp

/-- Use the reference decoder at the physical PC. A truncated PUSH contributes
    no facts, since the Osaka adapter pads its last word. -/
def atPC (code : ByteArray) (pc : Nat) : Effect := Id.run do
  let some byte := code[pc]? | return .unknown
  if pushWidth byte > code.size-(pc+1) then return .unknown
  let some (op,imm) := Decode.decodeAt code pc | return .unknown
  if !op.availableInFork .Osaka then return .unknown
  return effectOf op imm

/-- The stack claim applies only to a running frame taking a normal source step.
    Faults and terminal outcomes are still executed by the original DSL. -/
theorem atPC_sound {s t : State} (osaka : s.fork = .Osaka) (initial : s.halt = .Running)
    (step : Osaka.Step s t) (normal : t.halt = .Running) :
    (atPC s.executionEnv.code s.pc.toNat).Describes s.stack t.stack := by
  obtain ⟨u,transition,rfl⟩ := step
  generalize hc : s.executionEnv.code = code, hp : s.pc.toNat = pc at *
  cases byte : code[pc]? with
  | none => simp [atPC,byte,Effect.Describes]
  | some b =>
    by_cases clipped : pushWidth b > code.size-(pc+1)
    · simp [atPC,byte,clipped,Effect.Describes]
    have pad : Osaka.padFinalPush s u = u := by
      simp [Osaka.padFinalPush,hc,hp,byte,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt clipped)]
    rw [pad] at normal ⊢
    cases dec : Decode.decodeAt code pc with
    | none => simp [atPC,byte,clipped,dec,Effect.Describes]
    | some pair =>
      obtain ⟨o,imm⟩ := pair
      cases available : o.availableInFork .Osaka with
      | false => simp [atPC,byte,clipped,dec,available,Effect.Describes]
      | true =>
        have decoded : s.decoded = some (o,imm) := by simp [State.decoded,hc,hp,osaka,dec,available]
        have agree : atPC code pc = stateEffect s := by
          simp [atPC,byte,clipped,dec,available,stateEffect,State.decodedOp,decoded]
        rw [agree]
        cases transition with
        | running _ _ h => exact running_effect h normal
        | precompileSuccess => contradiction
        | precompileOog => contradiction
        | returning h => cases h <;> simp_all

end Decompiler.Reading.Operand
