import Decompiler.High.Simplify.Terms
import Decompiler.High.WordAlignment

/-!
Recover word alignment after substitution, independently of the
relative locations of the addition and mask in the bytecode.
-/
namespace Decompiler.High.Simplify.Alignment
open EvmLang EvmLang.High EvmSemantics

private def mask := Expr.apply "evm.not" [] [.literal (.uint 31)]

private def sized (dynamic : Bool) : String :=
  if dynamic then "abi.dynamic_size" else "abi.ceil32"

private def bias (dynamic : Bool) : UInt256 := if dynamic then 63 else 31

private def ordered (first : Bool) (x y : Expr) := if first then [x,y] else [y,x]

private def term (sumFirst inputFirst dynamic : Bool) (x : Expr) :=
  let sum := Expr.apply "+" [] (ordered inputFirst x (.literal (.uint (bias dynamic))))
  Expr.apply "&" [] (ordered sumFirst sum mask)

private theorem swap (x y : UInt256) : UInt256.land x y = UInt256.land y x := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (x.toNat &&& y.toNat) % UInt256.size = (y.toNat &&& x.toNat) % UInt256.size
  rw [Nat.and_comm]

/-- Adding 63 then clearing the bottom five bits gives the aligned
    payload plus a length word, including the wrap at either addition. -/
private theorem dynamicSize (x : UInt256) :
    UInt256.land (UInt256.lnot 31) (UInt256.add 63 x) = dynamicByteSize x := by
  rw [WordAlignment.clearLowFive]
  apply congrArg UInt256.mk
  apply Fin.ext
  change (((63+x.toNat) % 2^256 / 32) * 32) % 2^256 =
    (32 + (((31+x.toNat) % 2^256 / 32) * 32) % 2^256) % 2^256
  omega

private theorem word (x : UInt256) (sumFirst inputFirst dynamic : Bool) :
    let sum := if inputFirst then x.add (bias dynamic) else (bias dynamic).add x
    (if sumFirst then sum.land (UInt256.lnot 31) else (UInt256.lnot 31).land sum) =
      (if dynamic then dynamicByteSize x else ceil32Word x) := by
  dsimp only
  rw [WordAlignment.add_comm x (bias dynamic),ite_self,swap _ (UInt256.lnot 31),ite_self]
  cases dynamic
  · exact WordAlignment.clearLowFive _
  · exact dynamicSize x


private def paired (op : String) (left : Bool) (n : UInt256) (v : Scalar) :=
  oneValue op [] (if left then [v,.uint n] else [.uint n,v])

private theorem pair (env : Locals) (op : String) (left : Bool) (x y : Expr) (n : UInt256)
    (constant : compute env y = some (.uint n)) :
    compute env (.apply op [] (ordered left x y)) =
      (compute env x).bind (paired op left n) := by
  unfold compute at constant
  cases left <;> simp only [compute,ordered,ite_true,Bool.false_eq_true,ite_false,readTerm,readTerms]
  all_goals rw [constant]; cases readTerm none env x <;> rfl

private theorem correct (env : Locals) (a b dynamic : Bool) (x : Expr) :
    compute env (term a b dynamic x) = compute env (.apply (sized dynamic) [] [x]) := by
  unfold term
  rw [pair env _ a _ mask (UInt256.lnot 31) rfl,pair env _ b _ _ (bias dynamic) rfl]
  simp only [compute,readTerm,readTerms]
  cases readTerm none env x with
  | none => rfl
  | some value =>
    cases value <;> try (cases b <;> cases dynamic <;> rfl)
    all_goals
      rename_i v
      have eq := congrArg (fun z => some (Scalar.uint z)) (word v a b dynamic)
      cases a <;> cases b <;> cases dynamic <;> exact eq


structure Form (args : List Expr) where
  name : String
  arg : Expr
  sumFirst : Bool
  inputFirst : Bool
  equal : ∀ env, compute env (.apply "&" [] args) = compute env (.apply name [] [arg])

private def shift? : Expr → Option Bool
  | .literal (.uint n) => if n == 31 then some false else if n == 63 then some true else none
  | _ => none

/-- Check both orders at the AND and the ADD. The term equality includes
    the entire mask and its width, as well as the position of the input. -/
def form? (args : List Expr) : Option (Form args) := do
  let [a,b] := args | none
  let sumFirst := match a with | .apply "+" .. => true | _ => false
  let .apply "+" [] [x,y] := (if sumFirst then a else b) | none
  let (arg,inputFirst,dynamic) ← match shift? y with
    | some d => some (x,true,d)
    | none => do pure (y,false,← shift? x)
  if exactTerm : Expr.apply "&" [] args = term sumFirst inputFirst dynamic arg then
    return ⟨sized dynamic,arg,sumFirst,inputFirst,by
      intro env
      rw [exactTerm]
      exact correct env sumFirst inputFirst dynamic arg⟩
  else none

end Decompiler.High.Simplify.Alignment
