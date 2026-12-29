import Decompiler.SSA
import Decompiler.Word

namespace Decompiler

open EvmSemantics

/-- Pure expressions and inline operands sampled at their producing checkpoint.
    A sample denotes that dynamic definition throughout its lifetime. -/
inductive Expr where
  | ref (r : SSA.Ref)
  | sampledHash (site : Nat)
  | sampledUnary (site : Nat) (opcode : UInt8) (arg : Expr)
  | lit (v : UInt256)
  | unary (opcode : UInt8) (arg : Expr)
  | binary (opcode : UInt8) (left right : Expr)
  | ternary (opcode : UInt8) (a b c : Expr)
  deriving Repr, DecidableEq, Inhabited

def Expr.eval (env : SSA.Ref → UInt256) : Expr → Option UInt256
  | .ref r => some (env r)
  | .sampledHash pc | .sampledUnary pc _ _ => some (env (.word pc))
  | .lit n => some n
  | .unary op x => do return (← Word.unary op) (← x.eval env)
  | .binary op x y => do return (← Word.binary op) (← x.eval env) (← y.eval env)
  | .ternary op x y z => do Word.eval op [← x.eval env, ← y.eval env, ← z.eval env]

def Expr.foldUnary (op : UInt8) (x : Expr) : Expr :=
  match x with
  | .lit a => ((Word.unary op).map fun f => Expr.lit (f a)).getD (.unary op x)
  | _ => .unary op x

def Expr.foldBinary (op : UInt8) (x y : Expr) : Expr :=
  match x, y with
  | .lit a, .lit b => ((Word.binary op).map fun f => Expr.lit (f a b)).getD (.binary op x y)
  | _, _ => .binary op x y

def Expr.foldTernary (op : UInt8) (x y z : Expr) : Expr :=
  match x,y,z with
  | .lit a,.lit b,.lit c => ((Word.eval op [a,b,c]).map Expr.lit).getD (.ternary op x y z)
  | _,_,_ => .ternary op x y z

@[simp] theorem Expr.eval_foldUnary (env : SSA.Ref → UInt256) (op : UInt8) (x : Expr) :
    (foldUnary op x).eval env = (unary op x).eval env := by
  cases x <;> cases h : Word.unary op <;> simp [foldUnary,eval,h]

@[simp] theorem Expr.eval_foldBinary (env : SSA.Ref → UInt256) (op : UInt8) (x y : Expr) :
    (foldBinary op x y).eval env = (binary op x y).eval env := by
  cases x <;> cases y <;> cases h : Word.binary op <;> simp [foldBinary,eval,h]

@[simp] theorem Expr.eval_foldTernary (env : SSA.Ref → UInt256) (op : UInt8) (x y z : Expr) :
    (foldTernary op x y z).eval env = (ternary op x y z).eval env := by
  cases x <;> cases y <;> cases z <;> first | rfl | skip
  rename_i a b c
  cases h : Word.eval op [a,b,c] <;> simp [foldTernary,eval,h]

/-- Substitute pure SSA expressions at a particular incoming edge. Effectful
    producers remain references to already evaluated words. -/
def Expr.substitute (bind : SSA.Ref → Option Expr) : Expr → Expr
  | .ref r => (bind r).getD (.ref r)
  | .sampledHash pc => .sampledHash pc
  | .sampledUnary pc op a => .sampledUnary pc op (a.substitute bind)
  | .lit n => .lit n
  | .unary op x => foldUnary op (x.substitute bind)
  | .binary op x y => foldBinary op (x.substitute bind) (y.substitute bind)
  | .ternary op x y z => foldTernary op (x.substitute bind) (y.substitute bind) (z.substitute bind)

theorem Expr.substitute_sound (env : SSA.Ref → UInt256) (bind : SSA.Ref → Option Expr)
    (agree : ∀ r v, bind r = some v → v.eval env = some (env r)) (e : Expr) :
    (e.substitute bind).eval env = e.eval env := by
  induction e with
  | ref r =>
    cases h : bind r with
    | none => simp [substitute,h,eval]
    | some value => simpa [substitute,h,eval] using agree r value h
  | lit | sampledUnary | sampledHash => rfl
  | unary _ _ ih => simp [substitute, eval, ih]
  | binary _ _ _ ih jh => simp [substitute, eval, ih,jh]
  | ternary _ _ _ _ ih jh kh => simp [substitute, eval, ih,jh,kh]

/-- Strip ISZERO only in predicate position. In word position, ISZERO(ISZERO(x))
    is a 0/1 value and cannot in general be replaced with x. -/
def Expr.predicate : Expr → Bool → Expr × Bool
  | .unary 0x15 x, want => x.predicate (!want)
  | x, want => (x,want)

def observesWord (env : SSA.Ref → UInt256) (e : Expr) (want : Bool) : Option Bool :=
  (e.eval env).map fun w => (w.toNat != 0) == want

private theorem isZero_truth (x : UInt256) (b : Bool) :
    (((UInt256.isZero x).toNat != 0) == b) = ((x.toNat != 0) == !b) := by
  unfold UInt256.isZero
  have one : (UInt256.ofNat 1).toNat = 1 := rfl
  have zero : (UInt256.ofNat 0).toNat = 0 := rfl
  by_cases h : x.toNat = 0
  · rw [ite_eq_left h, one, h]
    cases b <;> rfl
  · rw [ite_eq_right h, zero]
    cases b <;> simp [h]

theorem Expr.predicate_sound (env : SSA.Ref → UInt256) (e : Expr) (want : Bool) :
    observesWord env (e.predicate want).1 (e.predicate want).2 = observesWord env e want := by
  fun_induction predicate e want with
  | case1 x want ih =>
    rw [ih]
    cases h : x.eval env <;> simp [observesWord, eval, Word.unary, h, isZero_truth]
  | case2 => rfl

end Decompiler
