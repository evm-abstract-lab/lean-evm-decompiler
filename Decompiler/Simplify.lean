import Decompiler.Expression

namespace Decompiler.Expr

open EvmSemantics

/-- Each expression selected by the lifting pass carries equivalence for every
    SSA valuation, including failure to evaluate an ill-formed expression. -/
abbrev Rewrite (source : Expr) := {e : Expr // ∀ env, e.eval env = source.eval env}

private theorem word_add_zero (a : UInt256) : UInt256.add a 0 = a := by
  rcases a with ⟨x⟩
  change UInt256.mk (x+0) = UInt256.mk x
  simp

private theorem word_zero_add (a : UInt256) : UInt256.add 0 a = a := by
  rcases a with ⟨x⟩
  change UInt256.mk (0+x) = UInt256.mk x
  simp

/-- Subtraction is modular, so cancellation also holds when the addition
    wraps at 2^256. No natural-number ordering precondition is needed. -/
private theorem word_add_sub (a b : UInt256) : UInt256.sub (UInt256.add a b) b = a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change ((UInt256.size-b.toNat)+(a.toNat+b.toNat)%UInt256.size)%UInt256.size = a.toNat
  have hb : b.toNat < UInt256.size := b.val.isLt
  have ha : a.toNat < UInt256.size := a.val.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have rearrange : UInt256.size-b.toNat+(a.toNat+b.toNat) = UInt256.size+a.toNat := by omega
  rw [rearrange,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt ha]
  exact Nat.mod_eq_of_lt ha

private theorem word_add_sub_left (a b : UInt256) : UInt256.sub (UInt256.add a b) a = b := by
  have commute : UInt256.add a b = UInt256.add b a := by
    apply congrArg UInt256.mk
    apply Fin.ext
    change (a.toNat+b.toNat)%UInt256.size = (b.toNat+a.toNat)%UInt256.size
    rw [Nat.add_comm]
  rw [commute,word_add_sub]

/-- Discarding a repeated operand is legal only when evaluating that operand
    cannot fail. Keep this test atomic: a sampled operator denotes an existing
    checkpoint value, whereas an arbitrary pure operator may be unsupported. -/
private def atomicTotal : Expr → Bool
  | .ref _ | .lit _ | .sampledHash _ | .sampledUnary _ _ _ => true
  | _ => false

private theorem atomicTotal_sound (env : SSA.Ref → UInt256) (e : Expr)
    (checked : atomicTotal e = true) : ∃ value, e.eval env = some value := by
  cases e with
  | ref r => exact ⟨env r,rfl⟩
  | lit n => exact ⟨n,rfl⟩
  | sampledHash pc | sampledUnary pc _ _ => exact ⟨env (.word pc),rfl⟩
  | unary | binary | ternary => simp [atomicTotal] at checked

def reduceBinary (opc : UInt8) (x y : Expr) : Rewrite (.binary opc x y) :=
  if h : opc = 1 ∧ y = .lit 0 then ⟨x, by
    intros env
    obtain ⟨rfl,rfl⟩ := h
    cases v : x.eval env <;> simp [Expr.eval,Word.binary,v,word_add_zero]⟩
  else if h : opc = 1 ∧ x = .lit 0 then ⟨y, by
    intros env
    obtain ⟨rfl,rfl⟩ := h
    cases v : y.eval env <;> simp [Expr.eval,Word.binary,v,word_zero_add]⟩
  else match opc,x with
  | 3,.binary 1 a b =>
    if h : y = b ∧ atomicTotal b = true then ⟨a,by
      intros env
      obtain ⟨rfl,total⟩ := h
      obtain ⟨v,hv⟩ := atomicTotal_sound env y total
      cases ha : a.eval env <;> simp [Expr.eval,Word.binary,ha,hv,word_add_sub]⟩
    else if h : y = a ∧ atomicTotal a = true then ⟨b,by
      intros env
      obtain ⟨rfl,total⟩ := h
      obtain ⟨v,hv⟩ := atomicTotal_sound env y total
      cases hb : b.eval env <;> simp [Expr.eval,Word.binary,hb,hv,word_add_sub_left]⟩
    else ⟨foldBinary 3 (.binary 1 a b) y,fun env => eval_foldBinary env _ _ _⟩
  | op,arg => ⟨foldBinary op arg y,fun env => eval_foldBinary env _ _ _⟩

private def boolean : Expr → Bool
  | .unary 0x15 _ => true
  | .binary opc _ _ => [0x10,0x11,0x12,0x13,0x14].contains opc
  | _ => false

private theorem boolean_result (env : SSA.Ref → UInt256) (x : Expr) (hb : boolean x = true)
    {v : UInt256} (ev : x.eval env = some v) : v = 0 ∨ v = 1 := by
  cases x with
  | ref | lit | ternary | sampledUnary | sampledHash => simp [boolean] at hb
  | unary opc a =>
    by_cases hop : opc = 0x15
    · subst opc
      cases h : a.eval env <;> simp [eval,Word.unary,h] at ev
      subst v
      unfold UInt256.isZero
      split <;> first | exact Or.inl rfl | exact Or.inr rfl
    · simp [boolean,hop] at hb
  | binary opc a b =>
    simp [boolean] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      cases ha : a.eval env <;> cases hb : b.eval env <;>
      simp [eval,Word.binary,ha,hb] at ev <;> subst v <;>
      first | unfold UInt256.lt | unfold UInt256.gt | unfold UInt256.slt | unfold UInt256.sgt | unfold UInt256.eq
    all_goals split <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem twice_zero (env : SSA.Ref → UInt256) (x : Expr) (h : boolean x = true) :
    x.eval env = (Expr.unary 0x15 (.unary 0x15 x)).eval env := by
  cases ev : x.eval env with
  | none => simp [eval,Word.unary,ev]
  | some v =>
    obtain hv | hv := boolean_result env x h ev <;> subst v <;>
      simp only [eval, Word.unary, ev] <;> rfl

def reduceUnary (opc : UInt8) (x : Expr) : Rewrite (.unary opc x) :=
  match opc,x with
  | 0x15,.unary 0x15 a => if h : boolean a = true then ⟨a,fun env => twice_zero env a h⟩
    else ⟨foldUnary 0x15 (.unary 0x15 a),fun env => eval_foldUnary env _ _⟩
  | op, arg => ⟨foldUnary op arg,fun env => eval_foldUnary env _ _⟩

end Decompiler.Expr
