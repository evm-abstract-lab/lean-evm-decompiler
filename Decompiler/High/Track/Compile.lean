import Decompiler.High.Track.Derive
import EvmLang.ErrorSyntax

/-!
Traverse a branch-sensitive prefix of the actual program. A guard must
establish the same context on all continuing paths. Unsupported effects
stop propagation locally. Discovery is bounded, with exact identity on
the suffix whenever a proof cannot be constructed.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

structure Change (dead : Bool) (q : Context) (old : EvmLang.High.Expr) where
  body : EvmLang.High.Expr
  edits : Nat
  correct : Tail dead q.holds old body

private def retains (q : Context) : Post := fun m x _ => q.holds m x

private structure Statement (q : Context) (old : EvmLang.High.Expr) where
  next : Context
  body : EvmLang.High.Expr
  edits : Nat
  valid : Prefix q.holds old body (retains next)

private structure Arm (q : Context) (old : EvmLang.High.Expr) where
  body : EvmLang.High.Expr
  edits : Nat
  valid : Prefix q.holds old body (retains q)

private def arm (q : Context) (attempt : (e : EvmLang.High.Expr) → Option (Change true q e)) :
    (e : EvmLang.High.Expr) → Option (Arm q e)
  | .literal .unit => some ⟨.literal .unit,0,Prefix.unit _⟩
  | e => do
    let a ← attempt e
    return ⟨a.body,a.edits,Prefix.never (Q := retains q) a.correct⟩

private def unpriced (q : Context) (attempt : (e : EvmLang.High.Expr) → Option (Change true q e)) :
    (e : EvmLang.High.Expr) → Option (Statement q e)
  | .setBuffer e =>
    if ok : admissible true limit e then
      let g := Fact.derive q 5 e
      some ⟨g.updated,.setBuffer e,0,g.store ok⟩
    else none
  | .apply "evm.sstore" [] [k,v] =>
    if ok : admissibleList true limit [k,v] then
      some ⟨q,.apply "evm.sstore" [] [k,v],0,Write.through .storage ok⟩
    else none
  | .apply "evm.tstore" [] [k,v] =>
    if ok : admissibleList true limit [k,v] then
      some ⟨q,.apply "evm.tstore" [] [k,v],0,Write.through .transient ok⟩
    else none
  | .branch c a b => do
    if ok : admissible true limit c then
      let yes ← arm q attempt a
      let no ← arm q attempt b
      return ⟨q,.branch c yes.body no.body,yes.edits+no.edits,Prefix.branch (Q := retains q) ok yes.valid no.valid⟩
    else none
  | _ => none

private def statement (dead : Bool) (q : Context) (attempt : (e : EvmLang.High.Expr) → Option (Change true q e)) :
    (e : EvmLang.High.Expr) → Option (Statement q e)
  | .meter fs e => do
    if safe : fs.all ordinary then
      let t ← unpriced q attempt e
      return ⟨t.next,.meter (fs.map (q.adjust dead)) t.body,t.edits,
        Prefix.priced (Q := retains t.next) dead safe t.valid⟩
    else none
  | e => unpriced q attempt e

private def unchanged (dead : Bool) (q : Context) (e : EvmLang.High.Expr) : Option (Change dead q e) :=
  if h : dead = false then some ⟨e,0,by subst dead; exact Tail.keep _ _⟩ else none

private def advance (dead : Bool) (q : Context)
    (next : (b : Bool) → (facts : Context) → (e : EvmLang.High.Expr) → Option (Change b facts e)) :
    (e : EvmLang.High.Expr) → Option (Change dead q e)
  | .bind false [some n] e u => do
    let input ← binding? (!dead) q n e
    -- A compact error frame owns its whole binding sequence, including
    -- the initial cursor. Specializing that cursor alone would undo the
    -- checked abbreviation on a terminal arm of an ordinary branch.
    guard (input.edits == 0 || (ErrorSyntax.recognize (.bind false [some n] e u)).isNone)
    let t ← next dead input.next u
    return ⟨.bind false [some n] input.output t.body,input.edits+t.edits,input.enter t.correct⟩
  | .seq a b => do
    let first ← statement dead q (next true q) a
    let more ← next dead first.next b
    return ⟨.seq first.body more.body,first.edits+more.edits,
      Tail.seq (R := first.next.holds) first.valid (fun kept => kept) more.correct⟩
  | .meter fees e => do
    if safe : fees.all ordinary then
      let t ← next dead q e
      return ⟨.meter (fees.map (q.adjust dead)) t.body,t.edits,Tail.priced safe t.correct⟩
    else none
  | .branch c a b => do
    if ok : admissible true limit c then
      let yes ← next dead q a
      let no ← next dead q b
      return ⟨.branch c yes.body no.body,yes.edits+no.edits,Tail.branch ok yes.correct no.correct⟩
    else none
  | .apply "revert" [] [arg] =>
    if ok : admissible true limit arg then
      some ⟨.apply "revert" [] [arg],0,Tail.never (Tail.revert ok)⟩
    else none
  | .apply "invalid" [] [] => some ⟨.apply "invalid" [] [],0,Tail.never Tail.invalid⟩
  | _ => none

def walk : Nat → (dead : Bool) → (q : Context) → (e : EvmLang.High.Expr) → Option (Change dead q e)
  | 0,dead,q,e => unchanged dead q e
  | fuel+1,dead,q,e => advance dead q (walk fuel) e <|> unchanged dead q e

def optimize? {src} (a : Flow.Region src 0 []) : Option Evidence := do
  let t ← walk 1024 false {} a.body
  guard (t.edits > 0)
  return ⟨src,⟨[],t.body,src.data.toList,.evm64⟩,Run.certify a rfl
    (fun _ s r => t.correct r (Context.empty s.memory) (fun _ => rfl))⟩

end Decompiler.High.Track
