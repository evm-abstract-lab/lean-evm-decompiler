import DecompilerBase.Formal.Equivalence

/-!
Forward simulation for optimizations of the *executable* high program.
Removing a binding can remove several silent machine steps. A numerical
rank rules out an infinite sequence of such steps without progress on
the optimized machine. Every positive step resets this local measure.
-/
namespace Decompiler.High.Simplify
open DecompilerBase.Structured EvmLang.High EvmSemantics

variable {α β γ : Type}

structure Simulation (a : System α) (b : System β) (rel : Nat → α → β → Prop) : Prop where
  finished : ∀ {k x y}, rel k x y → a.done x = b.done y
  advance : ∀ {k x y z es}, rel k x y → a.step x = some (z,es) →
    ∃ j w n, Steps b n y es w ∧ rel j z w ∧ (n = 0 → j < k)

namespace Simulation

variable {a : System α} {b : System β} {c : System γ} {r : Nat → β → γ → Prop}

private theorem many (s : Simulation b c r) {n x x' es k y}
    (steps : Steps b n x es x') (related : r k x y) :
    ∃ j w m, Steps c m y es w ∧ r j x' w ∧ (m = 0 → (0 < n → j < k) ∧ j ≤ k) := by
  induction steps generalizing k y with
  | nil => exact ⟨k,y,0,.nil _,related,by omega⟩
  | cons first tail ih =>
    obtain ⟨t,z,l,front,next,decreased⟩ := s.advance related first
    obtain ⟨u,w,m,back,last,decreased'⟩ := ih next
    refine ⟨u,w,m+l,front.append back,last,?_⟩
    omega

def compose (left : α → β → Prop) (right : Nat → β → γ → Prop) (x : α) (y : γ) : Prop :=
  ∃ z k, left x z ∧ right k z y

private theorem active {x y n es} (steps : Steps b (n+1) x es y) (done : b.done x = true) : False := by
  cases steps with
  | cons first _ => rw [b.final done] at first; contradiction

private theorem progress {p : α → β → Prop} (original : Aligned a b p)
    (s : Simulation b c r) {k : Nat} {x y z} (left : p x y) (right : r k y z) :
    (a.done x = true ∧ c.done z = true) ∨
    ∃ es u v, Segment a x es u ∧ Segment c z es v ∧ compose p r u v := by
  induction k using Nat.strongRecOn generalizing x y z with
  | ind k ih =>
    rcases original _ _ left with done|⟨es,u,v,lo,⟨_,mid⟩,cont⟩
    · exact .inl ⟨done.1,(s.finished right).symm.trans done.2⟩
    obtain ⟨j,w,m,path,rel,smaller⟩ := s.many mid right
    cases m with
    | succ n => exact .inr ⟨es,u,w,lo,⟨n,path⟩,v,j,cont,rel⟩
    | zero =>
      cases path
      rcases ih j ((smaller rfl).1 (Nat.succ_pos _)) cont rel with ended|⟨events,x',z',⟨n,src⟩,high,rest⟩
      · have final := (s.finished right).trans ended.2
        exact False.elim (active mid final)
      · obtain ⟨m,start⟩ := lo
        exact .inr ⟨events,x',z',⟨n+1+m,start.append src⟩,high,rest⟩

theorem aligned {p : α → β → Prop} (s : Simulation b c r) (original : Aligned a b p) :
    Aligned a c (compose p r) := by
  rintro _ _ ⟨_,_,left,right⟩
  exact progress original s left right

end Simulation

def transport {src} {before after : Document}
    (original : Certificate src before) {r : Nat → Machine → Machine → Prop}
    (sim : Simulation (language before) (language after) r)
    (start : ∀ inv, ∃ k, r k (before.start (input inv)) (after.start (input inv))) :
    Certificate src after where
  rel := Simulation.compose original.rel r
  starts inv := ⟨_,(start inv).choose,original.starts inv,(start inv).choose_spec⟩
  aligned := sim.aligned original.aligned

end Decompiler.High.Simplify
