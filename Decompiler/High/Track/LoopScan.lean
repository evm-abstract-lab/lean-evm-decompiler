import Decompiler.High.Track.LoopBind
import Decompiler.High.Track.LoopControl
import Decompiler.High.Track.LoopCalls

/-!
When a loop is kept intact, only its private locals may be modified.
Inspect the whole scoped expression before accepting the edited suffix.
A missing certificate leaves the previous conservative fallback in force.
-/
namespace Decompiler.High.Track.Scoped
open EvmLang EvmLang.High Flow Simplify

private abbrev Checked (inside : Bool) (names : Names) (e : EvmLang.High.Expr) :=
  Option (PLift (Cert inside names e))

private def terminal? (inside : Bool) (names : Names) : (e : EvmLang.High.Expr) → Checked inside names e
  | .apply "invalid" [] [] =>
    some ⟨Cert.ends (Erase.Keeps.invalid (P := Eq) (Q := fun _ _ => False) (through := true))⟩
  | .apply "stop" [] [] =>
    some ⟨Cert.ends (Erase.Keeps.stop (P := Eq) (Q := fun _ _ => False) (through := true))⟩
  | .apply name [] [arg] =>
    if ok : (name = "return" ∨ name = "revert") ∧ admissible true limit arg then
      some ⟨Cert.ends (Erase.Keeps.output (P := Eq) (through := true) (Q := fun _ _ => False)
        ok.2 ok.1 (fun _ _ _ same => by cases same; rfl))⟩
    else (Erase.externalExit? (.apply name [] [arg])).map fun exit => ⟨Cert.independentExit exit.down⟩
  | _ => none

private def operation? (inside : Bool) (names : Names) : (e : EvmLang.High.Expr) → Checked inside names e
  | .apply name [] args => do
    if ok : admissibleList true limit args then
      if independentOp : independent name then return ⟨Cert.native ok independentOp⟩
      if read : indexed name then return ⟨Cert.indexRead ok read⟩
      if log : logging name then return ⟨Cert.log ok log⟩
    let k ← Transfer.recognize name
    if ok : name = k.name ∧ Transfer.supported true args then
      return ⟨by rw [ok.1]; exact Cert.message k ok.2⟩
    else none
  | _ => none

private def inspect? : Nat → (inside : Bool) → (names : Names) → (e : EvmLang.High.Expr) → Checked inside names e
  | 0,_,_,_ => none
  | fuel+1,i,ns,.bind _ keys rhs body => do
    let first ← inspect? fuel i ns rhs
    let rest ← inspect? fuel i (keys.filterMap id ++ ns) body
    return ⟨Cert.bind first.down rest.down⟩
  | fuel+1,i,ns,.seq a b => do
    let first ← inspect? fuel i ns a
    let rest ← inspect? fuel i ns b
    return ⟨Cert.seq first.down rest.down⟩
  | fuel+1,i,ns,.meter _ e => do
    let part ← inspect? fuel i ns e
    return ⟨Cert.meter part.down⟩
  | fuel+1,i,ns,.branch c a b => do
    let cond ← inspect? fuel i ns c
    let yes ← inspect? fuel i ns a
    let no ← inspect? fuel i ns b
    return ⟨Cert.branch cond.down yes.down no.down⟩
  | fuel+1,i,ns,.andThen a b => do
    let first ← inspect? fuel i ns a
    let rest ← inspect? fuel i ns b
    return ⟨Cert.andThen first.down rest.down⟩
  | fuel+1,i,ns,.orElse a b => do
    let first ← inspect? fuel i ns a
    let rest ← inspect? fuel i ns b
    return ⟨Cert.orElse first.down rest.down⟩
  | fuel+1,i,ns,.assign key rhs => do
    if localName : key ∈ ns then
      let value ← inspect? fuel i ns rhs
      return ⟨Cert.assign localName value.down⟩
    else none
  | fuel+1,_,ns,.loop _ body => do
    let part ← inspect? fuel true ns body
    return ⟨Cert.loop part.down⟩
  | fuel+1,true,ns,.exitLoop value => do
    let part ← inspect? fuel true ns value
    return ⟨Cert.breakLoop part.down⟩
  | _+1,true,_,.nextIter => some ⟨Cert.continueLoop⟩
  | _+1,_,_,.tuple xs =>
    if ok : admissibleList true limit xs then some ⟨Cert.tuple ok⟩ else none
  | _+1,_,_,.setBuffer v =>
    if ok : admissible true limit v then some ⟨Cert.store ok⟩ else none
  | _+1,i,ns,e =>
    if ok : admissible true limit e then some ⟨Cert.term ok⟩
    else terminal? i ns e <|> operation? i ns e

private def block : EvmLang.High.Expr → Bool
  | .bind true _ _ (.loop ..) | .loop .. => true
  | _ => false

def certify? (e : EvmLang.High.Expr) : Checked false [] e := do
  let isLoop : Bool := match e with | .meter _ a => block a | _ => block e
  guard isLoop
  inspect? 1024 false [] e

end Decompiler.High.Track.Scoped
