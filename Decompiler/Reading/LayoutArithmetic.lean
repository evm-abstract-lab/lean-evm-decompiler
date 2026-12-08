import Decompiler.Memory.ByteContext
import Decompiler.Memory.ByteWordQueryFacts
import Decompiler.Reading.WordLayout

namespace Decompiler.Reading.LayoutArithmetic

open EvmSemantics MemoryBytes

def rounded (length : Expr) : Expr :=
  .binary 2 (.binary 4 (.binary 1 length (.lit 31)) (.lit 32)) (.lit 32)

private def order (op : UInt8) (swap : Bool) (left right : Expr) : Expr :=
  if swap then .binary op right left else .binary op left right

def tailForm (destination length : Expr) (swapAdd swapMask : Bool) : Expr :=
  .binary 3 (order 1 swapAdd destination length) (order 0x16 swapMask length (.lit 31))

def tailForms (destination length : Expr) : List Expr :=
  [false,true].flatMap fun a => [false,true].map fun b => tailForm destination length a b

def tail? : Expr → Option (Expr × Expr)
  | whole@(.binary 3 (.binary 1 a b) (.binary 0x16 _ _)) =>
      [(a,b),(b,a)].find? fun pair => (tailForms pair.1 pair.2).contains whole
  | _ => none

private theorem add_comm (a b : UInt256) : UInt256.add a b = UInt256.add b a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat+b.toNat)%UInt256.size = (b.toNat+a.toNat)%UInt256.size
  rw [Nat.add_comm]

private theorem and_comm (a b : UInt256) : UInt256.land a b = UInt256.land b a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat &&& b.toNat)%UInt256.size = (b.toNat &&& a.toNat)%UInt256.size
  rw [Nat.and_comm]

private theorem mul_comm (a b : UInt256) : UInt256.mul a b = UInt256.mul b a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat*b.toNat)%UInt256.size = (b.toNat*a.toNat)%UInt256.size
  rw [Nat.mul_comm]

private theorem add_sub_assoc (a b c : UInt256) :
    UInt256.add a (UInt256.sub b c) = UInt256.sub (UInt256.add a b) c := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat+(UInt256.size-c.toNat+b.toNat)%UInt256.size)%UInt256.size =
    (UInt256.size-c.toNat+(a.toNat+b.toNat)%UInt256.size)%UInt256.size
  rw [Nat.add_mod_mod,Nat.add_mod_mod]
  congr 1
  omega

private theorem add_sub_left (a b c : UInt256) :
    UInt256.add (UInt256.sub a c) b = UInt256.sub (UInt256.add a b) c := by
  rw [add_comm (UInt256.sub a c) b,add_sub_assoc,add_comm b a]

theorem tail_word (destination length : UInt256)
    (small : length.toNat ≤ 2^255-1) (partial_ : length.toNat%32 ≠ 0) :
    UInt256.sub (UInt256.add destination length) (UInt256.land length 31) =
      UInt256.add (UInt256.sub destination 32)
        (UInt256.mul (UInt256.div (UInt256.add length 31) 32) 32) := by
  conv => rhs; rw [add_sub_left,← add_sub_assoc]
  have roundedNat := MemoryRange.rounded_word_value length small
  rw [show UInt256.ofNat 31 = (31 : UInt256) by decide,
    show UInt256.ofNat 32 = (32 : UInt256) by decide] at roundedNat
  have positive := WordRunQuery.partial_count_positive length.toNat partial_
  have fits : 32 ≤ (UInt256.mul (UInt256.div (UInt256.add length 31) 32) 32).toNat := by
    rw [roundedNat]
    unfold MemoryRange.roundUp32
    omega
  have last := WordRunQuery.tail_address_last destination length partial_
  apply congrArg UInt256.mk
  apply Fin.ext
  change (UInt256.sub (UInt256.add destination length) (UInt256.land length 31)).toNat = _
  rw [last]
  change _ = (destination.toNat +
    (UInt256.sub (UInt256.mul (UInt256.div (UInt256.add length 31) 32) 32) 32).toNat)%UInt256.size
  have subtraction :
      (UInt256.sub (UInt256.mul (UInt256.div (UInt256.add length 31) 32) 32) 32).toNat =
        (UInt256.mul (UInt256.div (UInt256.add length 31) 32) 32).toNat-32 :=
    Fin.sub_val_of_le fits
  rw [subtraction,roundedNat]
  unfold MemoryRange.roundUp32
  congr 2
  omega

theorem tailForm_eval (env : SSA.Ref → UInt256) (destination length : Expr)
    (swapAdd swapMask : Bool) {d l : UInt256}
    (hd : destination.eval env = some d) (hl : length.eval env = some l)
    (small : l.toNat ≤ 2^255-1) (partial_ : l.toNat%32 ≠ 0) :
    (tailForm destination length swapAdd swapMask).eval env =
      (.binary 1 (.binary 3 destination (.lit 32)) (rounded length) : Expr).eval env := by
  cases swapAdd <;> cases swapMask <;>
    simpa [tailForm,order,rounded,Expr.eval,Word.binary,hd,hl,add_comm,and_comm] using
      congrArg some (tail_word d l small partial_)

private theorem tailForm_partial (env : SSA.Ref → UInt256) (destination length : Expr)
    (swapAdd swapMask : Bool) (missing : destination.eval env = none ∨ length.eval env = none) :
    (tailForm destination length swapAdd swapMask).eval env =
      (.binary 1 (.binary 3 destination (.lit 32)) (rounded length) : Expr).eval env := by
  rcases missing with hd | hl
  · cases swapAdd <;> cases swapMask <;>
      simp [tailForm,order,rounded,Expr.eval,Word.binary,hd]
  · cases swapAdd <;> cases swapMask <;>
      simp [tailForm,order,rounded,Expr.eval,Word.binary,hl]

def partialKnown (facts : List Fact) (length : Expr) : Bool :=
  0 < max (boundsWith facts (.binary 0x16 length (.lit 31))).lo
    (boundsWith facts (.binary 0x16 (.lit 31) length)).lo

theorem partialKnown_sound (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (length : Expr) {value : UInt256}
    (evaluated : length.eval env = some value) (checked : partialKnown facts length = true) :
    value.toNat%32 ≠ 0 := by
  have first := (boundsWith_sound env facts (.binary 0x16 length (.lit 31)) valid
    (show (.binary 0x16 length (.lit 31) : Expr).eval env = some (UInt256.land value 31) by
      simp [Expr.eval,Word.binary,evaluated])).1
  have second := (boundsWith_sound env facts (.binary 0x16 (.lit 31) length) valid
    (show (.binary 0x16 (.lit 31) length : Expr).eval env = some (UInt256.land 31 value) by
      simp [Expr.eval,Word.binary,evaluated])).1
  rw [and_comm 31 value,MemoryBuffer.tail_mask] at second
  rw [MemoryBuffer.tail_mask] at first
  simp only [partialKnown,decide_eq_true_eq] at checked
  omega

/-- A generic full-word-copy tail identity. The explicit length bound is
    derived from the expression/path domain; no contract, ABI, storage slot,
    or execution-gas premise is recognized or invented here. -/
def tailUnder (facts : List Fact) (expression : Expr) : Expr :=
  match tail? expression with
  | some (destination,length) =>
      if (boundsWith facts length).hi ≤ 2^255-1 && partialKnown facts length then
        .binary 1 (.binary 3 destination (.lit 32)) (rounded length)
      else expression
  | none => expression

theorem tailUnder_eval (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (expression : Expr) :
    (tailUnder facts expression).eval env = expression.eval env := by
  unfold tailUnder
  cases found : tail? expression with
  | none => rfl
  | some pair =>
    rcases pair with ⟨destination,length⟩
    dsimp only
    split
    · rename_i checked
      have member : expression ∈ tailForms destination length := by
        fun_cases tail? expression
        · simp only [tail?] at found
          have selected := List.find?_some found
          simpa only [List.contains_iff_mem] using selected
        · simp [tail?] at found
      simp only [tailForms,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
      have each : ∀ a b, (tailForm destination length a b).eval env =
          (.binary 1 (.binary 3 destination (.lit 32)) (rounded length) : Expr).eval env := by
        intro a b
        cases hd : destination.eval env with
        | none => exact tailForm_partial env destination length a b (Or.inl hd)
        | some d =>
          cases hl : length.eval env with
          | none => exact tailForm_partial env destination length a b (Or.inr hl)
          | some l =>
            simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
            have bound := (boundsWith_sound env facts length valid hl).2
            exact tailForm_eval env destination length a b hd hl (by omega)
              (partialKnown_sound env facts valid length hl checked.2)
      rcases member with rfl | rfl | rfl | rfl <;> exact (each _ _).symm
    · rfl

def alignedKnown (facts : List Fact) (length : Expr) : Bool :=
  (boundsWith facts (.binary 0x16 length (.lit 31))).hi == 0 ||
    (boundsWith facts (.binary 0x16 (.lit 31) length)).hi == 0

theorem alignedKnown_sound (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (length : Expr) {value : UInt256}
    (evaluated : length.eval env = some value) (checked : alignedKnown facts length = true) :
    value.toNat%32 = 0 := by
  have first := (boundsWith_sound env facts (.binary 0x16 length (.lit 31)) valid
    (show (.binary 0x16 length (.lit 31) : Expr).eval env = some (UInt256.land value 31) by
      simp [Expr.eval,Word.binary,evaluated])).2
  have second := (boundsWith_sound env facts (.binary 0x16 (.lit 31) length) valid
    (show (.binary 0x16 (.lit 31) length : Expr).eval env = some (UInt256.land 31 value) by
      simp [Expr.eval,Word.binary,evaluated])).2
  rw [and_comm 31 value,MemoryBuffer.tail_mask] at second
  rw [MemoryBuffer.tail_mask] at first
  simp only [alignedKnown,Bool.or_eq_true,beq_iff_eq] at checked
  rcases checked with checked | checked <;> omega

theorem rounded_aligned (length : UInt256)
    (small : length.toNat ≤ 2^255-1) (aligned : length.toNat%32 = 0) :
    UInt256.mul (UInt256.div (UInt256.add length 31) 32) 32 = length := by
  have roundedNat := MemoryRange.rounded_word_value length small
  rw [show UInt256.ofNat 31 = (31 : UInt256) by decide,
    show UInt256.ofNat 32 = (32 : UInt256) by decide] at roundedNat
  have split := Nat.mod_add_div length.toNat 32
  have roundedSplit := Nat.mod_add_div (length.toNat+31) 32
  have remainder := Nat.mod_lt (length.toNat+31) (by decide : 0 < 32)
  apply congrArg UInt256.mk
  apply Fin.ext
  change (UInt256.mul (UInt256.div (UInt256.add length 31) 32) 32).toNat = length.toNat
  rw [roundedNat]
  unfold MemoryRange.roundUp32
  omega

def roundedForm (length : Expr) (swapAdd swapMul : Bool) : Expr :=
  order 2 swapMul (.binary 4 (order 1 swapAdd length (.lit 31)) (.lit 32)) (.lit 32)

def roundedForms (length : Expr) : List Expr :=
  [false,true].flatMap fun a => [false,true].map fun b => roundedForm length a b

def rounded? : Expr → Option Expr
  | whole@(.binary 2 (.binary 4 (.binary 1 a b) _) _) =>
      [a,b].find? fun length => (roundedForms length).contains whole
  | whole@(.binary 2 _ (.binary 4 (.binary 1 a b) _)) =>
      [a,b].find? fun length => (roundedForms length).contains whole
  | _ => none

theorem roundedForm_eval (env : SSA.Ref → UInt256) (length : Expr)
    (swapAdd swapMul : Bool) {value : UInt256}
    (evaluated : length.eval env = some value)
    (small : value.toNat ≤ 2^255-1) (aligned : value.toNat%32 = 0) :
    (roundedForm length swapAdd swapMul).eval env = length.eval env := by
  cases swapAdd <;> cases swapMul <;>
    simpa [roundedForm,order,Expr.eval,Word.binary,evaluated,add_comm,mul_comm] using
      congrArg some (rounded_aligned value small aligned)

/-- Rounding already aligned lengths is exact under the checked allocator
    bound. The zero remainder must be supplied by the real path facts. -/
def roundedUnder (facts : List Fact) (expression : Expr) : Expr :=
  match rounded? expression with
  | some length =>
      if (boundsWith facts length).hi ≤ 2^255-1 && alignedKnown facts length then length
      else expression
  | none => expression

theorem roundedUnder_eval (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (expression : Expr) :
    (roundedUnder facts expression).eval env = expression.eval env := by
  unfold roundedUnder
  cases found : rounded? expression with
  | none => rfl
  | some length =>
    dsimp only
    split
    · rename_i checked
      have member : expression ∈ roundedForms length := by
        fun_cases rounded? expression
        · simp only [rounded?] at found
          have selected := List.find?_some found
          simpa only [List.contains_iff_mem] using selected
        · simp only [rounded?] at found
          have selected := List.find?_some found
          simpa only [List.contains_iff_mem] using selected
        · simp [rounded?] at found
      simp only [roundedForms,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
      have each : ∀ a b, (roundedForm length a b).eval env = length.eval env := by
        intro a b
        cases evaluated : length.eval env with
        | none => cases a <;> cases b <;> simp [roundedForm,order,Expr.eval,Word.binary,evaluated]
        | some value =>
          simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
          have bound := (boundsWith_sound env facts length valid evaluated).2
          simpa only [evaluated] using roundedForm_eval env length a b evaluated (by omega)
            (alignedKnown_sound env facts valid length evaluated checked.2)
      rcases member with rfl | rfl | rfl | rfl <;> exact (each _ _).symm
    · rfl

/-- Recover the same word identities inside larger return-address formulas.
    This first traversal preserves the operand structure that identifies the
    copy tail. Collecting additive offsets before this traversal would obscure
    `(destination + length) - (length & 31)` inside a flattened sum. -/
def arithmetic (facts : List Fact) : Expr → Expr
  | .unary op value => .unary op (arithmetic facts value)
  | .binary op left right => roundedUnder facts
      (tailUnder facts (.binary op (arithmetic facts left) (arithmetic facts right)))
  | .ternary op a b c => .ternary op (arithmetic facts a) (arithmetic facts b) (arithmetic facts c)
  | other => other

theorem arithmetic_eval (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (expression : Expr) :
    (arithmetic facts expression).eval env = expression.eval env := by
  induction expression with
  | ref | lit | sampledHash | sampledUnary => rfl
  | unary op value ih => simp only [arithmetic,Expr.eval,ih]
  | binary op left right ih jh =>
      rw [arithmetic,roundedUnder_eval env facts valid,tailUnder_eval env facts valid]
      simp only [Expr.eval,ih,jh]
  | ternary op a b c ih jh kh => simp only [arithmetic,Expr.eval,ih,jh,kh]

/-- Modular offset cancellation follows the guarded tail/rounding identities.
    Sampled nodes stay atomic in both traversals. -/
def normalize (facts : List Fact) (expression : Expr) : Expr :=
  WordLayout.normalize (arithmetic facts expression)

theorem normalize_eval (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (expression : Expr) :
    (normalize facts expression).eval env = expression.eval env := by
  rw [normalize,WordLayout.normalize_eval,arithmetic_eval env facts valid]

end Decompiler.Reading.LayoutArithmetic
