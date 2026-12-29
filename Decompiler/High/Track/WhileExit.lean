import EvmLang.Check
import Batteries.Tactic.OpenPrivate

/-!
A result loop can have a second exit inside its body. A while loop
binds a unit result at that depth. Preserve the original loop if any
other exit can still refer to that result type. Nested loops introduce
their own result type, including in the condition of a nested while.
-/
namespace Decompiler.High.Track.WhileTest
open EvmLang EvmLang.High
open private EvmLang.High.inferArgs EvmLang.High.Context.bind EvmLang.High.Context.withVar
  from EvmLang.Check

mutual
def independentExit : Expr → Bool
  | .exitLoop _ => false
  | .loop .. | .whileDo .. | .literal _ | .var _ | .buffer | .nextIter => true
  | .forIn _ count _ => independentExit count
  | .setBuffer e | .assign _ e | .meter _ e => independentExit e
  | .bind _ _ a b | .seq a b | .andThen a b | .orElse a b | .builder _ a b =>
    independentExit a && independentExit b
  | .branch c a b => independentExit c && (independentExit a && independentExit b)
  | .tuple es | .apply _ _ es | .invoke _ es => independentArgs es
termination_by structural e => e

def independentArgs : List Expr → Bool
  | [] => true
  | a::as => independentExit a && independentArgs as
termination_by structural es => es
end

private def retag (c : Context) (ks : List Ty) : Context :=
  {c with loopType := some ks}

private theorem bind_tag (c : Context) (ks : List Ty) (names : List (Option Nat))
    (ts : List Ty) (w : Bool) :
    (retag c ks).bind names ts w = (c.bind names ts w).map (fun q => retag q ks) := by
  simp only [EvmLang.High.Context.bind,retag,guard]
  split <;> split <;> rfl

mutual
theorem infer_independent (e : Expr) (ok : independentExit e = true) (c : Context) (a b : List Ty) :
    infer (retag c a) e = infer (retag c b) e := by
  cases e <;> simp only [independentExit,Bool.and_eq_true] at ok
  case exitLoop => contradiction
  case literal | var | buffer | loop | whileDo | nextIter => rfl
  case setBuffer v | assign _ v | meter _ v | forIn _ v _ =>
    rw [infer,infer,infer_independent v ok c a b];rfl
  case seq v u | andThen v u | orElse v u =>
    rw [infer,infer,infer_independent v ok.1 c a b,infer_independent u ok.2 c a b]
  case branch test yes no =>
    rw [infer,infer,infer_independent test ok.1 c a b,infer_independent yes ok.2.1 c a b,
      infer_independent no ok.2.2 c a b]
  case builder n v u =>
    rw [infer,infer,infer_independent v ok.1 c a b]
    have again := infer_independent u ok.2 (c.withVar n .bytes true) a b
    change infer ((retag c a).withVar n .bytes true) u =
      infer ((retag c b).withVar n .bytes true) u at again
    simp only [again]
  case bind w ns v u =>
    rw [infer,infer,infer_independent v ok.1 c a b]
    cases got : infer (retag c b) v with
    | none => rfl
    | some ts =>
      simp only [bind_tag,Bind.bind,Option.bind]
      cases h : c.bind ns ts w with
      | none => rfl
      | some next => exact infer_independent u ok.2 next a b
  case tuple es | apply _ _ es | invoke _ es =>
    rw [infer,infer,args_independent es ok c a b] <;> rfl
termination_by structural e

private theorem args_independent (es : List Expr) (ok : independentArgs es = true) (c : Context)
    (a b : List Ty) :
    EvmLang.High.inferArgs (retag c a) es = EvmLang.High.inferArgs (retag c b) es := by
  cases es with
  | nil => rfl
  | cons e rest =>
    obtain ⟨first,next⟩ := Bool.and_eq_true .. |>.mp ok
    rw [EvmLang.High.inferArgs,EvmLang.High.inferArgs,infer_independent e first c a b,
      args_independent rest next c a b]
termination_by structural es
end

/-- Changing the type expected by the enclosing loop cannot alter
    inference in the retained body, including failures of inference. -/
theorem body_inference (c : Context) (e : Expr) (safe : independentExit e = true) :
    infer {c with loopType := some [.number]} e =
      infer {c with loopType := some [.unit]} e :=
  infer_independent e safe c _ _

end Decompiler.High.Track.WhileTest
