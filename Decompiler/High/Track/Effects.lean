import Decompiler.High.Track.Windows
import Decompiler.High.Track.Rewrite
import Decompiler.High.Track.Independent
import Decompiler.High.Track.Log
import Decompiler.High.Track.ExternalCopy
import Decompiler.High.Track.FailReply

/-!
Backward transfer at environment, storage and event instructions. A
view is a pair of integers until a primitive actually reads it. An
unknown view conservatively needs the entire incoming byte image.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

variable {args : List EvmLang.High.Expr} {name : String} {post : Need} {P Q : Rel} {u v : EvmLang.High.Expr}

theorem weaker (pre : Keeps P true u v) (ok : ∀ m n, P m n → Q m n) :
    Keeps P true u v Q := by
  intro src doc s m x a b r h _ next
  exact pre r h (by simp) (fun run ready same => next run ready (ok _ _ same))

private structure View (args : List EvmLang.High.Expr) where
  demand : Need
  equal : ∀ {m n x vs}, demand.holds m n → computeList x args = some vs →
    ∀ p len, vs.head? = some (.view p len) →
      MachineState.readPadded m p.toNat len.toNat = MachineState.readPadded n p.toNat len.toNat

open private Decompiler.High.Track.Transfer.fits from Decompiler.High.Track.Windows

/-- LOG observes exactly the same kind of view as a message input.
    In particular an unknown offset does not matter at width zero.
    The simple-arguments check keeps all address evaluation in place. -/
private def view {args : List EvmLang.High.Expr} (ok : simpleList limit args) : View args := by
  cases args with
  | nil => exact ⟨.free,by intro m n x vs h hit i k head; cases hit; contradiction⟩
  | cons e more =>
    exact ⟨(Transfer.estimate {} e).demand,by
      intro m n x vs h hit i k head
      have first : simple limit e := ((Bool.and_eq_true _ _).mp ok).1
      have empty : Context.holds {} m x :=
        ⟨by simp [represents],⟨by simp [Context.get,Info.matches],by simp [Context.get,Info.word?]⟩,
          by simp [sourcesHold],by simp⟩
      unfold computeList at hit
      rw [readTerms] at hit
      cases val : readTerm none x e <;> cases rest : readTerms none x more <;>
        simp [val,rest] at hit
      subst vs
      cases head
      apply Transfer.Range.read _ h
      apply Decompiler.High.Track.Transfer.fits empty e
      exact (stable _ none x e first).trans val⟩

private def primitive? (post : Need) (name : String) (args : List EvmLang.High.Expr) :
    Option (Edit true post (.apply name [] args)) := do
  if simpleArgs : simpleList limit args then
    if ok : independent name then
      return .unmodified (Keeps.primitive simpleArgs (independent_enters ok)
        (fun ready _ _ hit => independent_step ok ready hit _))
    if ok : indexed name then
      return .unmodified (Keeps.primitive simpleArgs (indexed_enters ok)
        (fun ready _ _ hit => indexed_step ok ready hit _))
    if log : logging name then
      let first := view simpleArgs
      return .same (first.demand.union post) (by
        refine weaker (P := (first.demand.union post).holds) ?_
          (fun _ _ h => (Need.both (a := first.demand) (b := post) h).2)
        refine Keeps.primitive simpleArgs (logging_enters log) ?_
        intro src s m x vs t vals es ready h values hit
        exact logging_step log ready hit m
          (first.equal (Need.both (a := first.demand) (b := post) h).1 values))
    none
  else none

private def native? (post : Need) : (e : EvmLang.High.Expr) → Option (Edit true post e)
  | .apply "*" [] [.literal (.uint n),.apply "resource.paid_words" [] []] =>
    if h : n = 32 then h.symm ▸ some (.unmodified Keeps.size) else none
  | .apply name [] args => primitive? post name args
  | .tuple args =>
    if ok : admissibleList true limit args then
      let use := inputs args
      some (.same (use.input.union post) (Keeps.tuple (d := use.input) ok use.valid))
    else none
  | .setBuffer rhs => store? post rhs <|> keepExternal? post rhs
  | _ => none

def operand? (post : Need) (e : EvmLang.High.Expr) : Option (Edit true post e) :=
  if simple : Simplify.simple limit e then some (.unmodified (Keeps.simple simple))
  else if ok : admissible true limit e then
    let use := reads e
    some (.same (use.input.union post) (Keeps.read (d := use.input) ok use.valid))
  else native? post e

def terminal? (through : Bool) (post : Need) (e : EvmLang.High.Expr) : Option (Edit through post e) :=
  match h : e with
  | .apply "stop" [] [] => some (.same .free Keeps.stop)
  | .apply "invalid" [] [] => some (.same .free Keeps.invalid)
  | .apply name [] [arg] =>
    if ok : (name = "return" ∨ name = "revert") ∧ admissible true limit arg then
      let use := reads arg
      some (.same use.input (Keeps.output (P := use.input.holds) ok.2 ok.1 use.valid))
    else (externalExit? e).map fun exit =>
      .same .free (IndependentExit.keeps (h ▸ exit.down))
  | _ => none

end Decompiler.High.Track.Erase
