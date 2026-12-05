import EvmSemantics.EVM.Gas

namespace Decompiler.IR

open EvmSemantics EVM

inductive Unary where
  | isZero | invert | leadingZeros
  deriving Repr, DecidableEq, Inhabited

def Unary.apply : Unary → UInt256 → UInt256
  | .isZero => UInt256.isZero
  | .invert => UInt256.lnot
  | .leadingZeros => UInt256.clz

inductive Binary where
  | add | mul | sub | div | sdiv | mod | smod | signExtend
  | lt | gt | slt | sgt | eq | and | or | xor | byte | shl | shr | sar
  deriving Repr, DecidableEq, Inhabited

def Binary.apply : Binary → UInt256 → UInt256 → UInt256
  | .add => UInt256.add
  | .mul => UInt256.mul
  | .sub => UInt256.sub
  | .div => UInt256.div
  | .sdiv => UInt256.sdiv
  | .mod => UInt256.mod
  | .smod => UInt256.smod
  | .signExtend => UInt256.signExtend
  | .lt => UInt256.lt
  | .gt => UInt256.gt
  | .slt => UInt256.slt
  | .sgt => UInt256.sgt
  | .eq => UInt256.eq
  | .and => UInt256.land
  | .or => UInt256.lor
  | .xor => UInt256.xor
  | .byte => UInt256.byteAt
  | .shl => fun shift value => UInt256.shiftLeft value shift
  | .shr => fun shift value => UInt256.shiftRight value shift
  | .sar => fun shift value => UInt256.sar value shift

inductive Ternary where
  | addMod | mulMod
  deriving Repr, DecidableEq, Inhabited

def Ternary.apply : Ternary → UInt256 → UInt256 → UInt256 → UInt256
  | .addMod => UInt256.addMod
  | .mulMod => UInt256.mulMod

/-- Closed, inspectable expressions over explicit SSA operands. -/
inductive Scalar where
  | unary (fn : Unary)
  | binary (fn : Binary)
  | ternary (fn : Ternary)
  | power
  deriving Repr, DecidableEq, Inhabited

def Scalar.arity : Scalar → Nat
  | .unary _ => 1
  | .binary _ | .power => 2
  | .ternary _ => 3

def Scalar.eval (f : Scalar) (args : List UInt256) (fork : Fork) (gas : Nat) :
    Except ExecutionException (UInt256 × Nat) :=
  match f,args with
  | .unary op,[a] => .ok (op.apply a,gas)
  | .binary op,[a,b] => .ok (op.apply a b,gas)
  | .ternary op,[a,b,c] => .ok (op.apply a b c,gas)
  | .power,[a,b] =>
    let fee := Gas.expByteCost fork b
    if fee ≤ gas then .ok (UInt256.expFast a b,gas-fee) else .error .OutOfGas
  | _,_ => .error .StackUnderflow

def Scalar.arith : Operation.StopArithOps → Option Scalar
  | .STOP => none
  | .ADD => some (.binary .add)
  | .MUL => some (.binary .mul)
  | .SUB => some (.binary .sub)
  | .DIV => some (.binary .div)
  | .SDIV => some (.binary .sdiv)
  | .MOD => some (.binary .mod)
  | .SMOD => some (.binary .smod)
  | .ADDMOD => some (.ternary .addMod)
  | .MULMOD => some (.ternary .mulMod)
  | .EXP => some .power
  | .SIGNEXTEND => some (.binary .signExtend)

def Scalar.compare : Operation.CompareBitwiseOps → Scalar
  | .LT => .binary .lt
  | .GT => .binary .gt
  | .SLT => .binary .slt
  | .SGT => .binary .sgt
  | .EQ => .binary .eq
  | .ISZERO => .unary .isZero
  | .AND => .binary .and
  | .OR => .binary .or
  | .XOR => .binary .xor
  | .NOT => .unary .invert
  | .BYTE => .binary .byte
  | .SHL => .binary .shl
  | .SHR => .binary .shr
  | .SAR => .binary .sar
  | .CLZ => .unary .leadingZeros

end Decompiler.IR
