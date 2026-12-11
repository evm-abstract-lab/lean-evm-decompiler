import Decompiler.Memory.ByteQueryFacts

namespace Decompiler.Reading.WordLayout

open EvmSemantics MemoryBytes

theorem add_comm (a b : UInt256) : UInt256.add a b = UInt256.add b a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat+b.toNat)%UInt256.size = (b.toNat+a.toNat)%UInt256.size
  rw [Nat.add_comm]

theorem add_assoc (a b c : UInt256) :
    UInt256.add (UInt256.add a b) c = UInt256.add a (UInt256.add b c) := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change ((a.toNat+b.toNat)%UInt256.size+c.toNat)%UInt256.size =
    (a.toNat+(b.toNat+c.toNat)%UInt256.size)%UInt256.size
  rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

theorem add_left_comm (a b c : UInt256) :
    UInt256.add a (UInt256.add b c) = UInt256.add b (UInt256.add a c) := by
  rw [← add_assoc,add_comm a b,add_assoc]

theorem add_sub_cancel (a b : UInt256) : UInt256.sub (UInt256.add a b) b = a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (UInt256.size-b.toNat+(a.toNat+b.toNat)%UInt256.size)%UInt256.size = a.toNat
  rw [Nat.add_mod_mod]
  have ha := a.val.isLt
  have hb := b.val.isLt
  change a.toNat < UInt256.size at ha
  change b.toNat < UInt256.size at hb
  unfold UInt256.size at *
  omega

theorem add_sub_left_cancel (a b : UInt256) : UInt256.sub (UInt256.add a b) a = b := by
  rw [add_comm a b,add_sub_cancel]

theorem sub_add_cancel (a b : UInt256) : UInt256.add (UInt256.sub a b) b = a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change ((UInt256.size-b.toNat+a.toNat)%UInt256.size+b.toNat)%UInt256.size = a.toNat
  rw [Nat.mod_add_mod]
  have ha := a.val.isLt
  have hb := b.val.isLt
  change a.toNat < UInt256.size at ha
  change b.toNat < UInt256.size at hb
  unfold UInt256.size at *
  omega

theorem add_sub_assoc (a b c : UInt256) :
    UInt256.add a (UInt256.sub b c) = UInt256.sub (UInt256.add a b) c := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat+(UInt256.size-c.toNat+b.toNat)%UInt256.size)%UInt256.size =
    (UInt256.size-c.toNat+(a.toNat+b.toNat)%UInt256.size)%UInt256.size
  rw [Nat.add_mod_mod,Nat.add_mod_mod]
  congr 1
  omega

theorem sub_parallel (a b m n : UInt256) :
    UInt256.sub (UInt256.add a m) (UInt256.add b n) =
      UInt256.add (UInt256.sub a b) (UInt256.sub m n) := by
  have aligned : UInt256.add (UInt256.add (UInt256.sub a b) (UInt256.sub m n))
      (UInt256.add b n) = UInt256.add a m := by
    calc
      _ = UInt256.add (UInt256.add (UInt256.sub a b) b)
          (UInt256.add (UInt256.sub m n) n) := by
        simp only [add_assoc,add_comm,add_left_comm]
      _ = _ := by rw [sub_add_cancel,sub_add_cancel]
  have same := congrArg (fun value => UInt256.sub value (UInt256.add b n)) aligned
  rw [add_sub_cancel] at same
  exact same.symm

/-- Cancel only a strict, total common operand. A duplicated unsupported
    expression must still fail; syntactic cancellation cannot erase it. -/
def subtract (left right : Expr) : Expr :=
  match left with
  | .binary 1 a b =>
      if a == right && ByteQuery.scalarTotal a then b
      else if b == right && ByteQuery.scalarTotal b then a
      else .binary 3 left right
  | _ => .binary 3 left right

theorem subtract_eval (env : SSA.Ref → UInt256) (left right : Expr) :
    (subtract left right).eval env = (.binary 3 left right : Expr).eval env := by
  unfold subtract
  split
  · rename_i a b
    split
    · rename_i checked
      simp only [Bool.and_eq_true,beq_iff_eq] at checked
      obtain ⟨value,evaluated⟩ := ByteQuery.scalarTotal_sound env a checked.2
      rw [← checked.1]
      cases other : b.eval env <;> simp [Expr.eval,Word.binary,evaluated,other,add_sub_left_cancel]
    · split
      · rename_i checked
        simp only [Bool.and_eq_true,beq_iff_eq] at checked
        obtain ⟨value,evaluated⟩ := ByteQuery.scalarTotal_sound env b checked.2
        rw [← checked.1]
        cases other : a.eval env <;> simp [Expr.eval,Word.binary,evaluated,other,add_sub_cancel]
      · rfl
  · rfl

/-- Constant offsets are collected in word arithmetic before the guarded
    natural-address view is considered. Thus a wrapped intermediate endpoint
    can cancel against the start without requiring a stricter length bound. -/
def step : Expr → Expr
  | .binary 1 (.binary 1 a (.lit m)) (.lit n) => .binary 1 a (.lit (UInt256.add m n))
  | .binary 1 (.binary 1 a (.lit m)) b => .binary 1 (.binary 1 a b) (.lit m)
  | .binary 1 a (.binary 1 b (.lit m)) => .binary 1 (.binary 1 a b) (.lit m)
  | .binary 3 (.binary 1 a (.lit m)) (.binary 1 b (.lit n)) =>
      .binary 1 (subtract a b) (.lit (UInt256.sub m n))
  | .binary 3 (.binary 1 a (.lit m)) (.lit n) => .binary 1 a (.lit (UInt256.sub m n))
  | .binary 3 a b => subtract a b
  | other => other

theorem step_eval (env : SSA.Ref → UInt256) (expression : Expr) :
    (step expression).eval env = expression.eval env := by
  fun_cases step expression
  · simp [Expr.eval,Word.binary,Option.bind_assoc,add_assoc]
  · simp [Expr.eval,Word.binary,Option.bind_assoc,add_comm,add_left_comm]
  · simp [Expr.eval,Word.binary,Option.bind_assoc,add_assoc]
  · simp [subtract_eval,Expr.eval,Word.binary,Option.bind_assoc,sub_parallel]
  · simp [Expr.eval,Word.binary,Option.bind_assoc,add_sub_assoc]
  · exact subtract_eval env _ _
  · rfl

def normalize : Expr → Expr
  | .unary op value => .unary op (normalize value)
  | .binary op left right => step (.binary op (normalize left) (normalize right))
  | .ternary op a b c => .ternary op (normalize a) (normalize b) (normalize c)
  | other => other

theorem normalize_eval (env : SSA.Ref → UInt256) (expression : Expr) :
    (normalize expression).eval env = expression.eval env := by
  induction expression with
  | ref | lit | sampledHash | sampledUnary => rfl
  | unary op value ih => simp only [normalize,Expr.eval,ih]
  | binary op left right ih jh =>
      rw [normalize,step_eval]
      simp only [Expr.eval,ih,jh]
  | ternary op a b c ih jh kh => simp only [normalize,Expr.eval,ih,jh,kh]

end Decompiler.Reading.WordLayout
