import Decompiler.Soundness
import DecompilerBase.Formal.Contract

namespace Decompiler.Formal

open DecompilerBase

/-- One public typed result drives the CLI and all downstream consumers. -/
def generate (src : ByteArray) : DecompilerBase.Formal.Delivery :=
  ⟨(decompile fullTrace src).toHIR,DecompilerBase.Formal.produce src⟩

theorem generate_correct : DecompilerBase.Formal.GeneratorCorrect generate
    (fun src => (decompile fullTrace src).toHIR) :=
  DecompilerBase.Formal.decompile_sound _ _ (fun _ => rfl)
    (fun src => decompile_hir_sound fullTrace src) (fun _ => rfl)

/-- This exact, unmodified string is the stdout payload of `--formal`.
    The failure branch has no printable pseudocode fallback. -/
def formalText (source : ByteArray) : Except DecompilerBase.Formal.Failure String :=
  (generate source).high.map (·.text)

theorem formalText_sound {source : ByteArray} {text : String}
    (ok : formalText source = .ok text) :
    DecompilerBase.Formal.FinalTextCorrect source text := by
  unfold formalText at ok
  cases h : (generate source).high with
  | error _ => simp [h, Except.map] at ok
  | ok out =>
    simp only [h, Except.map, Except.ok.injEq] at ok
    subst text
    exact ((generate_correct source).2.2.2 out h).2

/-- Verify a *supplied* document against the external source. This deliberately
    accepts only the fixed producer's complete canonical text, even when a
    differently spelled program might happen to be equivalent. -/
def verifyText (source : ByteArray) (text : String) : Bool :=
  match formalText source with
  | .error _ => false
  | .ok canonical => decide (canonical = text)

theorem verifyText_sound {source : ByteArray} {text : String}
    (accepted : verifyText source text = true) :
    DecompilerBase.Formal.FinalTextCorrect source text := by
  unfold verifyText at accepted
  split at accepted
  · contradiction
  · rename_i canonical h
    have same := of_decide_eq_true accepted
    subst text
    exact formalText_sound h

theorem verifyText_iff (source : ByteArray) (text : String) :
    verifyText source text = true ↔ formalText source = .ok text := by
  unfold verifyText
  cases formalText source <;> simp

end Decompiler.Formal
