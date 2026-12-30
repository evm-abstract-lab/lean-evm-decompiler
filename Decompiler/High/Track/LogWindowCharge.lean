import Batteries.Tactic.OpenPrivate
import Decompiler.High.Track.Prices

/-!
A log may use its data as a value only after the source window has
already paid for expansion. Keep each price and the original failure
boundary. No equation here equates physical buffer size with MSIZE.
-/
namespace Decompiler.High.Track.Erase.LogWindow
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Track.Erase.paid from Decompiler.High.Track.Prices

def Covered (words offset size : Nat) :=
  MachineState.activeWordsAfter words offset size = words

def supported : Fee → Bool
  | .fixed _ | .memory .. => true
  | _ => false

def pays (offset size : Nat) : Fee → Bool
  | .memory _ (.const p) (.const n) _ => p == offset && n == size
  | _ => false

variable {src : ByteArray} {s t : State} {x : Locals} {f : Fee}
  {offset size : Nat} {fs gs : List Fee} {u v : EvmLang.High.Expr}
  {d : Document} {a b : List Kont}

theorem coveredAfter (words offset size : Nat) :
    Covered (MachineState.activeWordsAfter words offset size) offset size := by
  unfold Covered MachineState.activeWordsAfter
  split
  · rfl
  · exact Nat.max_eq_left (Nat.le_max_right ..)

private theorem raised {words} (prior : Covered words offset size) (start len : Nat) :
    Covered (MachineState.activeWordsAfter words start len) offset size := by
  have le : words ≤ MachineState.activeWordsAfter words start len := by
    unfold MachineState.activeWordsAfter
    split
    · exact Nat.le_refl _
    · exact Nat.le_max_left ..
  generalize MachineState.activeWordsAfter words start len = more at le ⊢
  unfold Covered MachineState.activeWordsAfter at prior ⊢
  split
  · rfl
  · rename_i h
    rw [ite_eq_right h] at prior
    exact Nat.max_eq_left (Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_of_eq prior)) le)

private theorem paidWords (r : Ready src s) {cost words : Nat} (small : words < UInt256.size)
    (hit : t = pay s cost words) (live : t.isDone = false) : t.activeWords.toNat = words := by
  unfold pay at hit
  split at hit
  · subst t
    exact Nat.mod_eq_of_lt small
  · subst t
    simp [State.isDone,State.isHalted,State.isRunning,r.top] at live

private theorem extendsWindow (r : Ready src s) (allowed : supported f = true)
    (known : Covered s.activeWords.toNat offset size ∨ pays offset size f = true)
    (hit : charge x s f = some t) (live : t.isDone = false) :
    Covered t.activeWords.toNat offset size := by
  cases f <;> try contradiction
  case fixed n =>
    have eq : t = pay s n s.activeWords.toNat := by
      rw [charge_of_quote (cost := n) (words := s.activeWords.toNat) rfl] at hit
      exact (Option.some.inj hit).symm
    rw [paidWords r s.activeWords.val.isLt eq live]
    exact known.resolve_right (by simp [pays])
  case memory base p n rate =>
    cases q : (Fee.memory base p n rate).quote x s.activeWords.toNat with
    | none =>
      rw [charge,q] at hit
      contradiction
    | some z =>
      obtain ⟨cost,words⟩ := z
      rw [charge_of_quote q] at hit
      simp only [Fee.quote,bind,Option.bind_eq_some_iff] at q
      obtain ⟨start,hp,len,hn,_,small,same⟩ := q
      have bound : MachineState.activeWordsAfter s.activeWords.toNat start len < UInt256.size := by
        simpa [guard] using small
      cases same
      rw [paidWords r bound (Option.some.inj hit).symm live]
      rcases known with prior|own
      · exact raised prior start len
      · cases p <;> cases n <;> try contradiction
        simp [pays] at own
        cases hp
        cases hn
        obtain ⟨rfl,rfl⟩ := own
        exact coveredAfter _ _ _

/-- A future explicit memory checkpoint can establish coverage.
    Once present, all later supported charges are monotone. -/
theorem payments (r : Ready src s) (m : ByteArray) (allowed : fs.all supported = true)
    (known : Covered s.activeWords.toNat offset size ∨ fs.any (pays offset size) = true)
    (next : ∀ {z}, Ready src z → z.memory = s.memory → Covered z.activeWords.toNat offset size →
      Run d (machine z x a (.eval u)) (machine (changeMemory z m) x b (.eval (.meter gs v)))) :
    Run d (machine s x a (.eval (.meter fs u)))
      (machine (changeMemory s m) x b (.eval (.meter (fs++gs) v))) := by
  induction fs generalizing s with
  | nil =>
    exact Run.left (ready r m).live (.one (liveStep r rfl))
      (next r rfl (known.resolve_right (by simp)))
  | cons g fs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true _ _ |>.mp allowed
    cases hit : charge x s g with
    | none =>
      refine Run.stuck r.live (ready r m).live ?_
      rw [step_live r.live]
      change (do let z ← charge x s g
                 some (machine z x a (.eval (.meter fs u)),observeExit z)) = _
      rw [hit]; rfl
    | some z =>
      have same := (priceFrame r hit).1 m
      refine Run.step (Decompiler.High.Track.Erase.paid r hit) (Decompiler.High.Track.Erase.paid (t := changeMemory z m) (ready r m) same) ?_
      cases live : z.isDone with
      | true => exact Run.endAt live live
      | false =>
        obtain ⟨active,mem⟩ := (priceFrame r hit).2 live
        refine ih active rest ?_ (fun later eq => next later (eq.trans mem))
        by_cases later : fs.any (pays offset size) = true
        · exact .inr later
        · apply Or.inl
          apply extendsWindow r one _ hit live
          simpa [later] using known

end Decompiler.High.Track.Erase.LogWindow
