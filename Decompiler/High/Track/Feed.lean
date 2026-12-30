import Decompiler.High.Track.Windows
import Decompiler.High.Track.Overlay
import Decompiler.High.Track.Actions
import Decompiler.High.Track.Independent
import Decompiler.High.Track.Derive

/-!
A direct GAS argument consumes gas and emits its own event before the
other arguments are evaluated. Run it exactly once on each side. The
two views at the end of the list still describe the message footprint.
-/
namespace Decompiler.High.Track.Transfer
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Erase Simplify

def supported (allow : Bool) : List EvmLang.High.Expr → Bool
  | .apply "evm.gas" [] []::rest => admissibleList allow limit rest
  | args => admissibleList allow limit args

private abbrev sample := EvmLang.High.Expr.apply "evm.gas" [] []

private theorem evaluatedGas {P : Rel} : Keeps P true sample sample :=
  Keeps.primitive (name := "evm.gas") (args := []) (limit := 0) rfl
    (Effect.rule .gas).enters
    (fun r _ _ hit => independent_step (name := "evm.gas") rfl r hit _)

private theorem sameRanges (q : Context) (v : Scalar) (args : List EvmLang.High.Expr) :
    ranges q (sample::args) = ranges q (.literal v::args) := by
  unfold ranges
  rw [List.reverse_cons,List.reverse_cons]
  cases args.reverse with
  | nil => rfl
  | cons last rest => cases rest <;> rfl

private theorem fromInputs {allow} {s : State} {x args vs} (ok : admissibleList allow limit args = true)
    (found : readTerms (image s allow) x args = some vs) :
    readArgs s.memory x args = some vs := by
  cases allow
  · exact (stableList _ none x args ok).trans found
  · exact found

private theorem sameImage {allow : Bool} {s : State} {m : ByteArray}
    (equal : allow = true → s.memory = m) :
    image s allow = image (changeMemory s m) allow := by
  cases allow
  · rfl
  · simp [image,equal rfl]

def Fits (q : Context) (args : List EvmLang.High.Expr) (vs : List Scalar) : Prop :=
  ∀ p : Params, p.views vs → (ranges q args).1.fits p.i p.n ∧ (ranges q args).2.fits p.o p.size

theorem prepared {src d s x a b m allow args} {q : Context} (k : Message) (ok : supported allow args = true)
    (r : Ready src s) (facts : q.holds s.memory x) (same : allow = true → s.memory = m)
    (next : ∀ {t vs}, Ready src t → t.memory = s.memory → Fits q args vs →
      Run d (machine t x a (.args (.prim k.name []) vs.reverse []))
        (machine (changeMemory t m) x b (.args (.prim k.name []) vs.reverse []))) :
    Run d (machine s x a (.eval (.apply k.name [] args)))
      (machine (changeMemory s m) x b (.eval (.apply k.name [] args))) := by
  unfold supported at ok
  split at ok
  · rename_i rest
    apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
    apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
    let P : Rel := fun l n => l = s.memory ∧ n = m
    refine evaluatedGas (P := P) r ⟨rfl,rfl⟩ (by simp) ?_
    rintro t n vs _ rt ⟨mem,fixed⟩
    subst n
    cases vs with
    | nil => exact Run.stuck rt.live (ready rt m).live (liveStep rt rfl)
    | cons v tail =>
      cases tail with
      | cons => exact Run.stuck rt.live (ready rt m).live (liveStep rt rfl)
      | nil =>
        apply Run.step (liveStep rt rfl) (liveStep (ready rt m) rfl)
        have eq : allow = true → t.memory = m := fun h => mem.trans (same h)
        refine collected [v] rt ok (by rw [sameImage eq]) ?_
        intro vals hit
        rw [← List.reverse_cons]
        refine next rt mem ?_
        intro p views
        rw [sameRanges q v]
        have argsNow := fromInputs ok hit
        rw [mem] at argsNow
        refine ranges_ok facts (vs := v::vals) ?_ views
        unfold readArgs at argsNow ⊢
        rw [readTerms,readTerm,argsNow]; rfl
  · refine applyArgs r ok (by rw [sameImage same]) ?_
    intro vs hit
    exact next r rfl (fun _ views => ranges_ok facts (fromInputs ok hit) views)

end Decompiler.High.Track.Transfer
