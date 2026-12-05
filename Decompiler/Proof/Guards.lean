import Lean.Elab.Tactic
import Lean.Meta.Tactic.Cases

namespace Decompiler.Proof

/-- Split a closed guard inside an exception bind before splitting on the
    result of that bind. Keep the kernel proof of both branches. -/
elab "effect_guard" name:ident : tactic => Lean.Elab.Tactic.liftMetaTactic fun goal => goal.withContext do
  let type ← Lean.instantiateMVars (← goal.getType)
  let mut seen : Array Lean.Expr := #[]
  for decl in ← Lean.getLCtx do
    seen := seen.push decl.type
    if let some negated := decl.type.not? then seen := seen.push negated
  let openGuard (e : Lean.Expr) := Id.run do
    unless e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 do return false
    let args := e.getAppArgs
    return !args[1]!.hasLooseBVars && !args[2]!.hasLooseBVars && !seen.contains args[1]!
  let rhs := if type.isAppOfArity ``Eq 3 then type.getAppArgs[2]! else type
  let some test := rhs.find? openGuard <|> type.find? openGuard | throwError "no guard"
  let args := test.getAppArgs
  let (yes,no) ← goal.byCasesDec args[1]! args[2]! name.getId
  return [yes.mvarId,no.mvarId]

end Decompiler.Proof
