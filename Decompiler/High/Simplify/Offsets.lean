import Decompiler.High.Simplify.Scope

/-!
Combine two small literal offsets while retaining one arithmetic operation.
Even a zero offset must reject non-numbers and convert a signed word to uint.
-/
namespace Decompiler.High.Simplify.Offsets
open EvmLang EvmLang.High EvmSemantics EVM

/-- A true flag places the literal on the left of that application.
    The opposite operand is the inner application or the surviving input. -/
structure Form (e : Expr) where
  name : String
  args : List Expr
  outerFirst : Bool
  innerFirst : Bool
  resultFirst : Bool
  law : ∀ env, compute env e = compute env (.apply name [] args)

private inductive Op where
  | add (left : Bool)
  | sub

private def Op.name : Op → String
  | .add _ => "+"
  | .sub => "-"

private def Op.first : Op → Bool
  | .add left => left
  | .sub => false

private def Op.args (op : Op) (c : Scalar) (x : Expr) : List Expr :=
  if op.first then [.literal c,x] else [x,.literal c]

private def Op.term (op : Op) (c : Scalar) (x : Expr) : Expr :=
  .apply op.name [] (op.args c x)

-- Choose the spelling and check the magnitude before any word wrap.
private def Op.offset (op : Op) (n : UInt256) : Int :=
  match op with
  | .add _ => n.toNat
  | .sub => -(n.toNat : Int)

-- Use the same natural representatives as UInt256.add and UInt256.sub.
private def Op.shift (op : Op) (n : UInt256) : Nat :=
  match op with
  | .add _ => n.toNat
  | .sub => UInt256.size - n.toNat

private theorem read (env : Locals) (op : Op) (x : Expr) {c : Scalar} {n : UInt256}
    (hc : c.numeric = some n) :
    compute env (op.term c x) = ((compute env x).bind Scalar.numeric).map
      (fun v => Scalar.uint (.ofNat (op.shift n + v.toNat))) := by
  have swap (a b : UInt256) :
      some (Scalar.uint (a.add b)) = some (Scalar.uint (.ofNat (b.toNat + a.toNat))) := by
    rw [Nat.add_comm]; rfl
  cases op
  case' add left => cases left
  all_goals
    simp only [Op.term,Op.args,Op.first,ite_true,Bool.false_eq_true,ite_false,compute,readTerm,readTerms]
    cases readTerm none env x with
    | none => rfl
    | some v =>
      cases c <;> try contradiction
      all_goals cases hc; cases v <;> first | rfl | exact swap _ _

private theorem words (outer inner result : Op) (a b k x : UInt256)
    (eq : outer.offset a + inner.offset b = result.offset k) :
    UInt256.ofNat (outer.shift a + (UInt256.ofNat (inner.shift b + x.toNat)).toNat) =
      UInt256.ofNat (result.shift k + x.toNat) := by
  have ha : a.toNat < UInt256.size := a.val.isLt
  have hb : b.toNat < UInt256.size := b.val.isLt
  have hk : k.toNat < UInt256.size := k.val.isLt
  apply congrArg UInt256.mk
  apply Fin.ext
  change (outer.shift a + (inner.shift b + x.toNat) % UInt256.size) % UInt256.size =
    (result.shift k + x.toNat) % UInt256.size
  rw [Nat.add_mod_mod]
  cases outer <;> cases inner <;> cases result <;>
    simp only [Op.offset,Op.shift,UInt256.size] at * <;> omega

private theorem combine (env : Locals) (outer inner result : Op) (x : Expr)
    {c d : Scalar} {a b k : UInt256} (hc : c.numeric = some a) (hd : d.numeric = some b)
    (eq : outer.offset a + inner.offset b = result.offset k) :
    compute env (outer.term c (inner.term d x)) = compute env (result.term (.uint k) x) := by
  rw [read env outer _ hc,read env inner _ hd,read env result x (n := k) rfl]
  cases (compute env x).bind Scalar.numeric with
  | none => rfl
  | some v => exact congrArg (fun w => some (Scalar.uint w)) (words outer inner result a b k v eq)

private def output (left : Bool) (z : Int) : Op :=
  if z < 0 then .sub else .add left

private theorem output_offset (left : Bool) (z : Int) (small : z.natAbs < 65536) :
    z = (output left z).offset (.ofNat z.natAbs) := by
  have fits : (UInt256.ofNat z.natAbs).toNat = z.natAbs :=
    Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 65536 < UInt256.size))
  unfold output
  split <;> simp only [Op.offset,fits] <;> omega

private def fold? (outer inner : Op) (c d : Scalar) (x : Expr) :
    Option (Form (outer.term c (inner.term d x))) := do
  match hc : c.numeric, hd : d.numeric with
  | some a, some b =>
    guard (a.toNat < 65536 && b.toNat < 65536)
    let z := outer.offset a + inner.offset b
    if small : z.natAbs < 65536 then
      let result := output outer.first z
      let k := UInt256.ofNat z.natAbs
      return ⟨result.name,result.args (.uint k) x,outer.first,inner.first,result.first,
        fun env => combine env outer inner result x hc hd (output_offset outer.first z small)⟩
    else none
  | _,_ => none

private def inner? (outer : Op) (c : Scalar) :
    (e : Expr) → Option (Form (outer.term c e))
  -- Either literal can be the surviving input. Try the other order if
  -- the left literal is nonnumeric or the first fold exceeds the bound.
  | .apply "+" [] [.literal a,.literal b] =>
    match fold? outer (.add true) c a (.literal b) with
    | some f => some f
    | none => fold? outer (.add false) c b (.literal a)
  | .apply "+" [] [.literal d,x] => fold? outer (.add true) c d x
  | .apply "+" [] [x,.literal d] => fold? outer (.add false) c d x
  | .apply "-" [] [x,.literal d] => fold? outer .sub c d x
  | _ => none

/-- Fold two offsets with magnitudes below 65536 into one of the same range.
    Addition keeps the outer literal's position. Subtraction uses `x - k`. -/
def form? : (name : String) → (es : List Expr) → Option (Form (.apply name [] es))
  | "+", [.literal c,e] => inner? (.add true) c e
  | "+", [e,.literal c] => inner? (.add false) c e
  | "-", [e,.literal c] => inner? .sub c e
  | _,_ => none

end Decompiler.High.Simplify.Offsets
