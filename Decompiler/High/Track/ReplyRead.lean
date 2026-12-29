import Decompiler.High.Track.CachedField
import Decompiler.High.Track.ExternalCopy

/-!
A return-data length belongs to the current reply. Reuse one actual
sample only until the next operation that might change that reply.
A successful slice and write changes memory without changing the reply.
-/
namespace Decompiler.High.Track.ReplyRead
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private EvmLang.High.contextual from EvmLang.Resources
open private Decompiler.High.Track.Decisions.localRead from Decompiler.High.Track.CachedField
open private Decompiler.High.Track.EnvNative.getter from Decompiler.High.Track.EnvNative

private abbrev E := EvmLang.High.Expr
private abbrev size : E := .apply "evm.returndatasize" [] []

variable {e f u v : E} {src : ByteArray} {d : Document} {s : State}
  {x : Locals} {a b : List Kont} {fs : List Fee} {i j : Nat}

def Gives (data : ByteArray) (e f : E) : Prop :=
  ∀ ⦃src d s x a b⦄, Ready src s → s.returnData = data →
    (∀ ⦃t w⦄, Ready src t → t.returnData = data →
      Run d (machine t x a (.values [w])) (machine t x b (.values [w]))) →
    Run d (machine s x a (.eval e)) (machine s x b (.eval f))

private theorem payment {t : State} {fee} (hit : charge x s fee = some t) :
    t.returnData = s.returnData := by
  have paySame (cost words) : (pay s cost words).returnData = s.returnData := by
    unfold pay; split <;> rfl
  cases q : fee.quote x s.activeWords.toNat with
  | some bill =>
    obtain ⟨cost,words⟩ := bill
    cases (charge_of_quote (s := s) q).symm.trans hit
    exact paySame ..
  | none =>
    simp only [charge,q] at hit
    cases fee <;> try contradiction
    case returnRange base dst source n rate =>
      cases off : source.resolve x <;> simp [EvmLang.High.contextual,off] at hit
      cases size : n.resolve x <;> simp [size] at hit
      cases quoted : (Fee.memory base dst n rate).quote x s.activeWords.toNat <;>
        simp [quoted] at hit
      split at hit <;> simp at hit <;> subst t
      · rfl
      · exact paySame ..
    case accountRange base owner dst n rate =>
      cases addr : owner.resolve x <;> simp [EvmLang.High.contextual,addr] at hit
      cases quoted : (Fee.memory base dst n rate).quote x s.activeWords.toNat <;> simp [quoted] at hit
      subst t
      exact paySame ..

theorem chargeStep {g gs hs} {data : ByteArray} (r : Ready src s) (held : s.returnData = data)
    (tail : ∀ ⦃t⦄, Ready src t → t.returnData = data →
      Run d (machine t x a (.eval (.meter gs e))) (machine t x b (.eval (.meter hs f)))) :
    Run d (machine s x a (.eval (.meter (g::gs) e)))
      (machine s x b (.eval (.meter (g::hs) f))) := by
  have go (rest : List Fee) (ks e) : d.step (machine s x ks (.eval (.meter (g::rest) e))) =
      (do let t ← charge x s g
          some (machine t x ks (.eval (.meter rest e)),observeExit t)) := liveStep r rfl
  cases paid : charge x s g with
  | none => exact Run.stuck r.live r.live (by rw [go,paid]; rfl)
  | some t =>
    have one := go gs a e
    have two := go hs b f
    rw [paid] at one two
    apply Run.step one two
    cases live : t.isDone with
    | true => exact Run.endAt live live
    | false => exact tail ((priceFrameWithEnv r paid).2 live).1 ((payment paid).trans held)

theorem Gives.priced {data : ByteArray} (part : Gives data e f) : Gives data (.meter fs e) (.meter fs f) := by
  intro src d s x a b ready held next
  induction fs generalizing s with
  | nil => exact Run.step (liveStep ready rfl) (liveStep ready rfl) (part ready held next)
  | cons _ _ ih => exact chargeStep ready held (fun _ r h => ih r h)

open private Erase.site? Erase.Site.valid from Decompiler.High.Track.ExternalCopy

def copy? (e : E) : Option (PLift (∀ data, Gives data (.setBuffer e) (.setBuffer e))) := do
  let site ← Erase.site? (fun _ _ => true) e
  return ⟨by
    intro _ src d s x a b r held next
    rcases Erase.Site.valid site (d := d) (x := x) (ks := a) r with
      ⟨_,path,live,bad⟩ | ⟨p,_,data,_,_,_,steps⟩
    · exact Run.stopped r.live path live bad
    let t := Erase.changeMemory s (MachineState.writeBytes s.memory data p.toNat)
    exact Run.silent (a := machine t x a (.values [.unit])) (b := machine t x b (.values [.unit]))
      r.live r.live (steps s.memory a) (steps s.memory b) (next (Erase.ready r _) held)⟩

/-- A replacement stops at its actual consumer. No fact about the
    previous return data needs to hold in the unchanged continuation. -/
def Alias (i : Nat) (e f : E) : Prop :=
  ∀ ⦃src d s⦄ ⦃x : Locals⦄ ⦃ks⦄, Ready src s → x.lookup i = some (.uint (Read.returndatasize.value s)) →
    Run d (machine s x ks (.eval e)) (machine s x ks (.eval f))

theorem Alias.here : Alias i size (.meter [.fixed 2] (.var i)) :=
  fun _ _ _ _ _ r old => Decompiler.High.Track.Decisions.localRead .returndatasize r old
    (fun _ _ _ => Run.same _)

theorem Alias.priced : Alias i (.meter fs size) (.meter (fs ++ [.fixed 2]) (.var i)) := by
  intro src d s x ks ready old
  induction fs generalizing s with
  | nil => exact Run.left ready.live (.one (liveStep ready rfl)) (Alias.here ready old)
  | cons _ _ ih =>
    apply chargeStep (data := s.returnData) ready rfl
    intro t live same
    exact ih live (by rw [Read.value,same]; exact old)

theorem Alias.bind (aliasRead : Alias i e f) :
    Alias i (.bind false [some j] e u) (.bind false [some j] f u) := by
  intro src d s x ks ready old
  exact Run.step (liveStep ready rfl) (liveStep ready rfl) (aliasRead ready old)

/-- Check the entire intervening price list and actual byte copy.
    If bounds or expansion fails, the second read is unreachable. -/
theorem Alias.copy (preserved : ∀ data, Gives data e e) (tail : Alias i u v) :
    Alias i (.seq (.meter fs e) u) (.seq (.meter fs e) v) := by
  intro src d s x ks ready old
  apply Run.step (liveStep ready rfl) (liveStep ready rfl)
  apply Gives.priced (preserved s.returnData) ready rfl
  intro t w live same
  exact Run.step (liveStep live rfl) (liveStep live rfl)
    (tail live (by rw [Read.value,same]; exact old))

private theorem firstPriced : EnvNative.Sample (some .returndatasize) (.meter fs size) := by
  intro src d s x l r ready after
  simpa only [List.map_id] using
    (meteredWithEnv (fees := fs) (a := l) (b := r) (u := size) (v := size) (d := d) (x := x)
      id (fun _ _ => rfl) ready (fun live _ eq =>
        Decompiler.High.Track.EnvNative.getter .returndatasize live
          (fun active env hit => after active (env.trans eq) hit)))

def first? : (e : E) → Option (PLift (EnvNative.Sample (some .returndatasize) e))
  | .apply "evm.returndatasize" [] [] => some ⟨Decompiler.High.Track.EnvNative.getter _⟩
  | .meter _ (.apply "evm.returndatasize" [] []) => some ⟨firstPriced⟩
  | _ => none

/-- A real, successful first sample determines the word used later.
    No assumption is made about how a child exited or how many bytes
    it returned. Only the first sample can establish this fact. -/
theorem Alias.use {q : Decisions.Names} (first : EnvNative.Sample (some .returndatasize) e)
    (tail : Alias i u v) : Decisions.Safe q
      (.bind false [some i] e u) (.bind false [some i] e v) := by
  intro src d s x ks ready _
  apply Run.step (liveStep ready rfl) (liveStep ready rfl)
  apply first ready
  intro t w rt _ hit
  have enter (body) : d.step (machine t x (.bind [some i] body::ks) (.values [.uint w])) =
      some (machine t ((i,.uint w)::x) (.pop 1::ks) (.eval body),[]) := liveStep rt rfl
  apply Run.step (enter _) (enter _)
  exact tail rt (by rw [hit _ rfl]; simp [List.lookup])

end Decompiler.High.Track.ReplyRead
