import Decompiler.High.Flow.SmallConstants
import Decompiler.High.Flow.Scalar
import Decompiler.High.Flow.ByteValues
import EvmIR.IR.Scalar

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

private def op : IR.Binary → Operation
  | .add => .ADD
  | .mul => .MUL
  | .sub => .SUB
  | .div => .DIV
  | .sdiv => .SDIV
  | .mod => .MOD
  | .smod => .SMOD
  | .signExtend => .SIGNEXTEND
  | .lt => .LT
  | .gt => .GT
  | .slt => .SLT
  | .sgt => .SGT
  | .eq => .EQ
  | .and => .AND
  | .or => .OR
  | .xor => .XOR
  | .byte => .BYTE
  | .shl => .SHL
  | .shr => .SHR
  | .sar => .SAR

private def binaryName : IR.Binary → String
  | .add => "+"
  | .mul => "*"
  | .sub => "-"
  | .div => "/"
  | .sdiv => "evm.sdiv"
  | .mod => "%"
  | .smod => "evm.smod"
  | .signExtend => "evm.signextend"
  | .lt => "<"
  | .gt => ">"
  | .slt => "evm.slt"
  | .sgt => "evm.sgt"
  | .eq => "=="
  | .and => "&"
  | .or => "|"
  | .xor => "^"
  | .byte => "evm.byte"
  | .shl => "<<"
  | .shr => ">>"
  | .sar => "evm.sar"

def binary? : Operation → Option IR.Binary
  | .ADD => some .add
  | .MUL => some .mul
  | .SUB => some .sub
  | .DIV => some .div
  | .SDIV => some .sdiv
  | .MOD => some .mod
  | .SMOD => some .smod
  | .SIGNEXTEND => some .signExtend
  | .LT => some .lt
  | .GT => some .gt
  | .SLT => some .slt
  | .SGT => some .sgt
  | .EQ => some .eq
  | .AND => some .and
  | .OR => some .or
  | .XOR => some .xor
  | .BYTE => some .byte
  | .SHL => some .shl
  | .SHR => some .shr
  | .SAR => some .sar
  | _ => none

private def flip : IR.Binary → Bool | .shl | .shr => true | _ => false
private def booleanOp : IR.Binary → Bool | .lt | .gt | .eq => true | _ => false

private def ordered {α : Type} (f : IR.Binary) (a b : α) := if flip f then [b,a] else [a,b]

private def rawBinaryExpr (f : IR.Binary) : List Arg → Expr
  | [a,b] =>
    let e := Expr.apply (binaryName f) [] ((ordered f a b).map SmallConstants.compactArg)
    if booleanOp f then conditionWord e else e
  | _ => .literal (.uint 0)

private def binaryValue (f : IR.Binary) : List UInt256 → UInt256
  | [x,y] => f.apply x y
  | _ => 0

private theorem two {α : Type} (xs : List α) (len : xs.length = 2) : ∃ a b, xs = [a,b] := by
  rcases xs with _|⟨a,_|⟨b,tail⟩⟩ <;> simp_all

private def truth (f : IR.Binary) (x y : UInt256) : Bool :=
  match f with | .lt => decide (x<y) | .gt => decide (x>y) | _ => x == y

private theorem trueWord (f : IR.Binary) (yes : booleanOp f = true) (x y : UInt256) :
    (if truth f x y then 1 else 0) = f.apply x y := by
  cases f <;> try contradiction
  case lt => change (if decide (x<y) then _ else _) = (if x.toNat < y.toNat then _ else _); simp; rfl
  case gt => change (if decide (x>y) then _ else _) = (if x.toNat > y.toNat then _ else _); simp; rfl
  case eq =>
    change (if x == y then _ else _) = (if x.toNat = y.toNat then _ else _)
    by_cases h : x = y
    · subst y; simp; rfl
    · have ne : x.toNat ≠ y.toNat := by
        intro eq; apply h; cases x; cases y; exact congrArg UInt256.mk (Fin.ext eq)
      simp [h,ne]; rfl

private theorem rawBinaryHigh (f : IR.Binary) {d src s env} (r : Ready src s)
    (ks : List Kont) (a b : Arg) (x y : UInt256) (va : a.word env = some x) (vb : b.word env = some y) :
    Silent d (machine s env ks (.eval (rawBinaryExpr f [a,b]))) (machine s env ks (.values [.uint (f.apply x y)])) := by
  let e := Expr.apply (binaryName f) [] ((ordered f a b).map SmallConstants.compactArg)
  let val := if booleanOp f then Scalar.boolean (truth f x y) else .uint (f.apply x y)
  have read : arguments env (ordered f a b) = some (ordered f x y) := by
    unfold ordered; split <;> simp [arguments,List.mapM_cons,va,vb]
  have evaluates : Bytes.Eval d s env e val := by
    apply Bytes.onWordsAs r SmallConstants.compactArg (SmallConstants.compactArg_eval r) read
    cases f <;> rfl
  cases typed : booleanOp f with
  | false => simpa [rawBinaryExpr,typed,e,val] using evaluates ks
  | true =>
    have take (stack : List Kont) : Silent d (machine s env stack (.eval e))
        (machine s env stack (.values [.boolean (truth f x y)])) := by simpa [val,typed] using evaluates stack
    simpa [rawBinaryExpr,typed,e,trueWord f typed] using condition_evaluates (ks := ks) r take

private def mask : UInt256 := 0xffffffffffffffffffffffffffffffffffffffff

private def binaryExpr (f : IR.Binary) (args : List Arg) : Expr :=
  match args with
  | [a,b] =>
    if f = .and ∧ a = .literal mask then .apply "cast" [.address] [b.expr]
    else if f = .and ∧ b = .literal mask then .apply "cast" [.address] [a.expr]
    else match SmallConstants.recover? f a b with
      | some form => form.expr
      | none => rawBinaryExpr f args
  | _ => rawBinaryExpr f args

private theorem masked (v : UInt256) : (mask &&& v) = addressWord v := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (mask.toNat &&& v.toNat) % UInt256.size = (v.toNat &&& mask.toNat) % UInt256.size
  rw [Nat.and_comm]

private theorem binaryHigh (f : IR.Binary) {d src s env} (r : Ready src s)
    (ks : List Kont) (a b : Arg) (x y : UInt256) (va : a.word env = some x) (vb : b.word env = some y) :
    Silent d (machine s env ks (.eval (binaryExpr f [a,b]))) (machine s env ks (.values [.uint (f.apply x y)])) := by
  simp only [binaryExpr]
  split
  · next h =>
    rcases h with ⟨rfl,rfl⟩
    have eq : mask = x := Option.some.inj va
    subst x
    rw [show IR.Binary.apply .and mask y = addressWord y from masked y]
    exact Bytes.unary r (Bytes.word r vb) rfl ks
  split
  · next h =>
    rcases h with ⟨rfl,rfl⟩
    have eq : mask = y := Option.some.inj vb
    subst y
    exact Bytes.unary r (Bytes.word r va) rfl ks
  cases h : SmallConstants.recover? f a b with
  | some form => exact form.eval r va vb ks
  | none => exact rawBinaryHigh f r ks a b x y va vb

def binaryRule (f : IR.Binary) : Operator where
  op := op f
  expr := binaryExpr f
  value := binaryValue f
  quiet := by intro s t; cases f <;> rfl
  source := by
    intro s pc xs rest arity fee p
    have n : (op f).popArity = 2 := by cases f <;> rfl
    obtain ⟨x,y,rfl⟩ := two xs (arity.trans n)
    cases f <;> rfl
  high := by
    intro src d s env ks args xs r h arity
    have n : (op f).popArity = 2 := by cases f <;> rfl
    obtain ⟨a,b,rfl⟩ := two args ((argLength h).symm.trans (arity.trans n))
    rw [arguments_cons,arguments_cons] at h
    cases va : a.word env <;> simp [va] at h
    cases vb : b.word env <;> simp [vb,arguments] at h
    subst xs
    exact binaryHigh f r ks a b _ _ va vb

private def Unary.op : IR.Unary → Operation
  | .isZero => .ISZERO | .invert => .NOT | .leadingZeros => .CLZ

def unary? : Operation → Option IR.Unary
  | .ISZERO => some .isZero | .NOT => some .invert | .CLZ => some .leadingZeros | _ => none

private def unaryExpr (f : IR.Unary) : List Arg → Expr
  | [x] => match f with
    | .isZero => conditionWord (.apply "==" [] [x.expr,.literal (.uint 0)])
    | .invert => .apply "evm.not" [] [x.expr]
    | .leadingZeros => .apply "evm.clz" [] [x.expr]
  | _ => .literal (.uint 0)

private theorem unaryHigh (f : IR.Unary) {src d s env} (ks : List Kont) (r : Ready src s)
    (a : Arg) (v : UInt256) (av : a.word env = some v) :
    Silent d (machine s env ks (.eval (unaryExpr f [a]))) (machine s env ks (.values [.uint (f.apply v)])) := by
  have args : arguments env [a] = some [v] := by rw [arguments_cons,av]; rfl
  cases f with
  | isZero =>
    have pair : arguments env [a,.literal 0] = some [v,0] := by rw [arguments_cons,av]; rfl
    have eq : (if v == 0 then 1 else 0) = IR.Unary.apply .isZero v := by
      change (if v == 0 then _ else _) = (if v.toNat = 0 then _ else _)
      by_cases z : v.toNat = 0
      · have zero : v = 0 := by cases v; exact congrArg UInt256.mk (Fin.ext z)
        rw [ite_eq_left z,show (v == 0) = true from by simp [zero]]; rfl
      · have ne : v ≠ 0 := fun e => z (e ▸ rfl)
        simp [ne,z]; rfl
    rw [← eq]
    apply condition_evaluates r
    intro stack
    apply (primArgs (d := d) (ks := stack) r "==" pair).then
    exact Silent.one (liveStep r rfl)
  | invert =>
    apply (primArgs (d := d) (ks := ks) r "evm.not" args).then
    exact Silent.one (liveStep r rfl)
  | leadingZeros =>
    apply (primArgs (d := d) (ks := ks) r "evm.clz" args).then
    exact Silent.one (liveStep r rfl)

private theorem one {α : Type} (xs : List α) (len : xs.length = 1) : ∃ x, xs = [x] := by
  rcases xs with _|⟨x,_|⟨y,rest⟩⟩ <;> simp_all

def unaryRule (f : IR.Unary) : Operator where
  op := Unary.op f
  expr := unaryExpr f
  value := fun xs => f.apply (xs.head?.getD 0)
  quiet := by intro s t; cases f <;> rfl
  source := by
    intro s pc vs rest arity fee paid
    have len : vs.length = 1 := arity.trans (by cases f <;> rfl)
    obtain ⟨v,rfl⟩ := one vs len
    cases f <;> rfl
  high := by
    intro src d s env ks args xs r vals arity
    have len : args.length = 1 := (argLength vals).symm.trans (arity.trans (by cases f <;> rfl))
    obtain ⟨a,rfl⟩ := one args len
    rw [arguments_cons] at vals
    cases av : a.word env <;> simp [av,arguments] at vals
    subst xs; exact unaryHigh f ks r a _ av

private theorem three {α : Type} (xs : List α) (len : xs.length = 3) : ∃ x y z, xs = [x,y,z] := by
  rcases xs with _|⟨x,rest⟩ <;> simp at len
  obtain ⟨y,z,rfl⟩ := two rest len
  exact ⟨x,y,z,rfl⟩

private def ternaryOp : IR.Ternary → Operation | .addMod => .ADDMOD | .mulMod => .MULMOD
private def ternaryName : IR.Ternary → String | .addMod => "evm.addmod" | .mulMod => "evm.mulmod"

def ternaryRule (f : IR.Ternary) : Operator where
  op := ternaryOp f
  expr := fun args => .apply (ternaryName f) [] (args.map SmallConstants.compactArg)
  value := fun xs => f.apply (xs[0]?.getD 0) (xs[1]?.getD 0) (xs[2]?.getD 0)
  quiet := by intro s t; cases f <;> rfl
  source := by
    intro s pc xs rest arity fee p
    obtain ⟨x,y,z,rfl⟩ := three xs (arity.trans (by cases f <;> rfl))
    cases f <;> rfl
  high := by
    intro src d s env ks args xs r vals arity
    obtain ⟨x,y,z,rfl⟩ := three xs (arity.trans (by cases f <;> rfl))
    exact Bytes.onWordsAs (name := ternaryName f) r SmallConstants.compactArg
      (SmallConstants.compactArg_eval r) vals (by cases f <;> rfl) ks

def operator? (operation : Operation) : Option Operator :=
  match operation with
  | .ADDMOD => some (ternaryRule .addMod) | .MULMOD => some (ternaryRule .mulMod)
  | op => (binary? op).map binaryRule <|> (unary? op).map unaryRule

end Decompiler.High.Flow
