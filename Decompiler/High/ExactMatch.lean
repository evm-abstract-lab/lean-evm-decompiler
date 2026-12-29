import Decompiler.High.Scanned
import EvmLang.ErrorSyntax

/-!
Compare borrowed terms with the same structural test used for the
complete printed program. A match still supplies a propositional
equality of the two expressions, including every charge and binder.
-/
namespace Decompiler.High.ExactMatch
open EvmLang EvmLang.High
open private Scanned.sameExpr Scanned.sameExpr_iff Scanned.sameFunc Scanned.sameFunc_iff
  from Decompiler.High.Scanned
open private ErrorSyntax.collect ErrorSyntax.unmeter from EvmLang.ErrorSyntax

@[inline] def expression (a b : Expr) : Decidable (a = b) :=
  if same : Scanned.sameExpr a b then isTrue ((Scanned.sameExpr_iff ..).mp same)
  else isFalse (fun h => same ((Scanned.sameExpr_iff ..).mpr h))

@[inline] def declaration (a b : Func) : Decidable (a = b) :=
  if same : Scanned.sameFunc a b then isTrue ((Scanned.sameFunc_iff ..).mp same)
  else isFalse (fun h => same ((Scanned.sameFunc_iff ..).mpr h))

/-- Parameterize only the decision procedure, reusing the codec's
    collection, expansion and exact equality check. -/
@[specialize] private def recognizeWith (eq : DecidableEq Expr) (e : Expr) :
    Option {f : ErrorSyntax.Frame // f.expand = some e} :=
  letI : DecidableEq Expr := eq
  do
    let .bind false [some id] value _ := e | none
    let (_,v) := ErrorSyntax.unmeter value
    let .apply "unpack_bytes" _ _ := v | none
    guard (v == ErrorSyntax.cursor)
    let f ← ErrorSyntax.collect id [] 8 e
    if h : f.expand = some e then return ⟨f,h⟩
    else none

def frame (e : Expr) : Option {f : ErrorSyntax.Frame // f.expand = some e} :=
  recognizeWith expression e

theorem frame_eq (e : Expr) : frame e = ErrorSyntax.recognize e := by
  unfold frame
  rw [Subsingleton.elim expression (inferInstance : DecidableEq Expr)]
  rfl

end Decompiler.High.ExactMatch
