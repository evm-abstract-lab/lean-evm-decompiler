import Decompiler.High.Outline.Payments

/-!
Successive memory fees can be the only remaining uses of an address.
Keep each charged local, but let the next address use its predecessor.
The fixed language can then inline immediately consumed expressions.
The arithmetic stays in the word domain, even near the wrap boundary.
-/
namespace Decompiler.High.Outline.OffsetChain
open EvmLang EvmLang.High EvmSemantics EVM Simplify

/-- An extracted line installs its result at the next fresh index.
    Remember the unmodified expression, so a whole chain can reuse
    consecutive results even when the previous line was rewritten. -/
def Available (prev : Option Expr) (next : Nat) (env : Locals) : Prop :=
  ∀ e, prev = some e → env.lookup (next-1) = compute env e

theorem empty (next : Nat) (env : Locals) : Available none next env := by
  intro _ impossible
  contradiction

theorem saved {env : Locals} {e : Expr} {n : Nat} {v : Scalar}
    (pure : simple n e = true) (read : compute env e = some v) :
    Available (some e) (n+1) ((n,v)::env) := by
  intro term eq
  cases eq
  have prior (i : Nat) (low : i < n) : ((n,v)::env).lookup i = env.lookup i := by
    simp [List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt low)]
  apply Eq.trans _ ((compute_congr prior e pure).trans read).symm
  simp [List.lookup]

private def offset (base : Nat) (k : UInt256) : Expr :=
  .apply "+" [] [.var base,.literal (.uint k)]

private theorem read (env : Locals) (base : Nat) (k : UInt256) :
    compute env (offset base k) = ((env.lookup base).bind Scalar.numeric).map
      (fun w => Scalar.uint (w.add k)) := by
  simp only [offset,compute,readTerm,readTerms]
  cases env.lookup base with
  | none => rfl
  | some v => cases v <;> rfl

private theorem step (x a b : UInt256) (le : a.toNat ≤ b.toNat) :
    (x.add a).add (.ofNat (b.toNat - a.toNat)) = x.add b := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change ((x.toNat + a.toNat) % UInt256.size + (b.toNat - a.toNat) % UInt256.size) %
    UInt256.size = (x.toNat + b.toNat) % UInt256.size
  rw [← Nat.add_mod,Nat.add_assoc,Nat.add_sub_of_le le]

private theorem reuse {env : Locals} {base old : Nat} {a b : UInt256}
    (known : env.lookup old = compute env (offset base a)) (le : a.toNat ≤ b.toNat) :
    compute env (offset old (.ofNat (b.toNat-a.toNat))) = compute env (offset base b) := by
  rw [read,known,read,read]
  cases (env.lookup base).bind Scalar.numeric with
  | none => rfl
  | some x => exact congrArg (fun w => some (Scalar.uint w)) (step x a b le)

/-- Avoid extending a dependency chain through a local still used by
    a packed store or any other value expression. Lowered scalar terms
    contain only literals, variables and applications. -/
def independent (n : Nat) : Expr → Bool
  | .var i => i != n
  | .literal _ => true
  | .apply _ _ args => all args
  | _ => false
where
  all : List Expr → Bool
    | [] => true
    | a::as => independent n a && all as

/-- The next access must immediately follow a charged range. This
    test only selects a spelling. Every original fee still uses its
    original address and length, with the same expansion and rounding. -/
private def adjacent (n stride : Nat) : Fee → Bool
  | .memory _ (.var i) (.const size) _ => n == i && stride == size
  | _ => false

@[inline] def advance (prev : Option Expr) (next : Nat) (fees : List Fee) (e : Expr)
    (noOtherUse : Unit → Bool) : Expr :=
  match prev,e with
  | some (.apply "+" [] [.var i,.literal (.uint a)]), .apply "+" [] [.var j,.literal (.uint b)] =>
    if i == j && a.toNat < b.toNat && b.toNat < 65536 && next > 0 &&
        fees.any (adjacent (next-1) (b.toNat-a.toNat)) && noOtherUse () then
      offset (next-1) (.ofNat (b.toNat-a.toNat))
    else e
  | _,_ => e

/-- Equality includes missing variables and nonnumeric inputs. The
    base plus either offset may wrap independently. -/
theorem advance_eq {prev : Option Expr} {next : Nat} {env : Locals} {e : Expr}
    (seen : Available prev next env) (fees : List Fee) (pure : simple next e = true)
    (noOtherUse : Unit → Bool) :
    simple next (advance prev next fees e noOtherUse) = true ∧
      compute env (advance prev next fees e noOtherUse) = compute env e := by
  unfold advance
  split
  · split
    · rename_i ok
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨rfl,lt⟩,_⟩,positive⟩,_⟩,_⟩ := ok
      refine ⟨?_,reuse (seen _ rfl) (Nat.le_of_lt lt)⟩
      simp [offset,simple,admissible,admissibleList,
        show unaryOutput "+" [] = true from rfl,show next-1 < next by omega]
    · exact ⟨pure,rfl⟩
  · exact ⟨pure,rfl⟩

end Decompiler.High.Outline.OffsetChain
