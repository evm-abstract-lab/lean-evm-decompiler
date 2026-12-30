import Decompiler.High.Flow.Compile
import Decompiler.High.Publication
import Decompiler.Soundness
import Decompiler.High.Recovery
import DecompilerBase.Formal.Contract

/-!
One source, one checked document, two projections. The recovered expression
is deliberately untrusted. Only an expression proven to compute the exact
terminal payload can replace a closed literal. Gas stays in the document
even when the reading hides it.
-/
namespace Decompiler.High
open DecompilerBase.Structured

private def computed {src : ByteArray} (a : DecompilerBase.Formal.Checked src {})
    (body : EvmLang.High.Expr) (ok : Witness.Computes body (Witness.action a.schedule)) :
    Evidence :=
  ⟨src,Witness.present a.schedule body,ofFinite (Witness.computation_finite ok a.correct)⟩

private def recover {src : ByteArray} (a : DecompilerBase.Formal.Checked src {}) : Option Evidence := do
  let e ← Recovery.candidate src a.rows
  match h : Witness.action a.schedule with
  | .returned b =>
    if ok : evalPure e = some (.bytes b) then
      return computed a (.apply "return" [] [e]) (by rw [h]; exact computesPure ok)
    else none
  | .reverted b =>
    if ok : evalPure e = some (.bytes b) then
      return computed a (.apply "revert" [] [e]) (by rw [h]; exact computesPureRevert ok)
    else none
  | .stop => none

def producer : Producer := fun src =>
  match DecompilerBase.Formal.analyze src with
  | .error _ =>
    match Dispatcher.evidence? src <|> Dispatcher.entryEvidence? src with
    | some evidence => .ok evidence
    | none =>
      match Flow.analyze src with
      | .ok block => .ok block.evidence
      | .error err => .error ⟨some err.pc,none,err.reason⟩
  | .ok a => .ok <| (recover a).getD
      ⟨src,Witness.lift a.schedule,ofFinite (Witness.lift_finite a.correct)⟩

def generate (src : ByteArray) : Delivery :=
  ⟨(Decompiler.decompile fullTrace src).toHIR, Publication.output producer src⟩

theorem generate_correct : GeneratorCorrect generate
    (fun src => (Decompiler.decompile fullTrace src).toHIR) := by
  refine ⟨producer, fun src => ⟨rfl, decompile_hir_sound fullTrace src, Publication.output_eq .., ?_⟩⟩
  exact fun _ ok => actual_output_sound producer (Publication.output producer) (Publication.output_eq producer) ok

theorem generated {src out} (ok : (generate src).high = .ok out) : Correct src out :=
  actual_output_sound producer (Publication.output producer) (Publication.output_eq producer) ok

/-- Avoid running the layout analysis just to print the checked document.
    The equality below binds both choices to the actual public delivery. -/
def command (full : Bool) (src : ByteArray) : Except Diagnostic String :=
  Publication.text full producer src

theorem high_command_correct : CommandCorrect generate command :=
  fun full src => Publication.text_eq full producer src

theorem command_sound {src text} (ok : command true src = .ok text) :
    FinalTextCorrect src text := by
  rw [high_command_correct true src] at ok
  cases h : (generate src).high with
  | error _ => simp [h, Except.map] at ok
  | ok out =>
    simp [h, Except.map] at ok
    subst text
    exact (generated h).1

/-- Exact replay requires the complete supplied document, including hidden
    checkpoints. A matching folded expression alone cannot certify gas. -/
def verifyText (source : ByteArray) (text : String) : Bool :=
  match command true source with
  | .error _ => false
  | .ok canonical => decide (canonical = text)

theorem verifyText_sound {source : ByteArray} {text : String}
    (accepted : verifyText source text = true) : FinalTextCorrect source text := by
  unfold verifyText at accepted
  split at accepted
  · contradiction
  · rename_i canonical h
    have same := of_decide_eq_true accepted
    subst text
    exact command_sound h

end Decompiler.High
