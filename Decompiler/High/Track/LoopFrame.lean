import Decompiler.High.Track.Agreement

/-!
An unchanged loop can return to different suffixes. Up to that return the
machines advance one step together. Every finite depth is checked, so this
reasoning does not assume a bound on loop iterations or on the supplied gas.
-/
namespace Decompiler.High.Track.Scoped
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

def Follows (d : Document) : Nat → Machine → Machine → Prop
  | 0,_,_ => True
  | k+1,p,q => Run d p q ∨ p.done = q.done ∧
    ∀ t es, d.step p = some (t,es) → ∃ u, d.step q = some (u,es) ∧ Follows d k t u

variable {n : Nat} {d : Document} {p q t u : Machine} {es : List Event}

theorem Follows.ofRun (h : Run d p q) : Follows d n p q := by
  cases n
  · trivial
  · exact .inl h

theorem Follows.down (h : Follows d (n+1) p q) : Follows d n p q := by
  induction n generalizing p q with
  | zero => trivial
  | succ n ih =>
    rw [Follows] at h ⊢
    rcases h with ready|⟨done,move⟩
    · exact .inl ready
    refine .inr ⟨done,?_⟩
    intro a e hit
    obtain ⟨_,other,next⟩ := move a e hit
    exact ⟨_,other,ih next⟩

theorem Follows.succ (left : d.step p = some (t,es)) (right : d.step q = some (u,es))
    (next : Follows d n t u) : Follows d (n+1) p q := by
  have live {m v} (hit : d.step m = some (v,es)) : m.done = false := by
    cases h : m.done
    · rfl
    rw [Document.halted h] at hit
    contradiction
  rw [Follows]
  refine .inr ⟨(live left).trans (live right).symm,?_⟩
  intro y events step
  cases Option.some.inj (left.symm.trans step)
  exact ⟨_,right,next⟩

theorem Follows.step (left : d.step p = some (t,es)) (right : d.step q = some (u,es))
    (next : Follows d n t u) : Follows d n p q :=
  (Follows.succ left right next).down

theorem Follows.complete (h : ∀ n, Follows d n p q) : Run d p q := by
  by_cases done : Run d p q
  · exact done
  let R := fun p q => (∀ n, Follows d n p q) ∧ ¬Run d p q
  refine Run.sync R ⟨h,done⟩ ?_
  rintro a b ⟨aligned,openAt⟩
  have walk (k : Nat) : a.done = b.done ∧
      ∀ t es, d.step a = some (t,es) → ∃ u, d.step b = some (u,es) ∧ Follows d k t u := by
    have w := aligned (k+1)
    rw [Follows] at w
    exact w.resolve_left openAt
  refine ⟨(walk 0).1,?_⟩
  intro t es hit
  obtain ⟨z,step,_⟩ := (walk 0).2 t es hit
  refine ⟨z,step,?_⟩
  by_cases endAt : Run d t z
  · exact .inr endAt
  refine .inl ⟨?_,endAt⟩
  intro k
  obtain ⟨_,other,rest⟩ := (walk k).2 t es hit
  cases Option.some.inj (step.symm.trans other)
  exact rest

/-- A call inside a loop may itself run indefinitely. Use the same
    matched-step proof for a complete suffix and at finite depth. -/
structure Matching (d : Document) (J : Machine → Machine → Prop) : Prop where
  accept : ∀ {p q}, Run d p q → J p q
  step : ∀ {p q t u es}, d.step p = some (t,es) → d.step q = some (u,es) → J t u → J p q
  sync : ∀ {p q} (R : Machine → Machine → Prop), R p q →
    (∀ x y, R x y → x.done = y.done ∧
      ∀ t es, d.step x = some (t,es) → ∃ u, d.step y = some (u,es) ∧ (R t u ∨ J t u)) → J p q

theorem Matching.full : Matching d (Run d) :=
  ⟨fun h => h,fun one two rest => Run.step one two rest,fun R atR next => Run.sync R atR next⟩

theorem Matching.finite : Matching d (Follows d n) := by
  refine ⟨fun h => .ofRun h,fun one two rest => .step one two rest,?_⟩
  intro p q R atR next
  induction n generalizing p q with
  | zero => trivial
  | succ n ih =>
    rw [Follows]
    refine .inr ⟨(next _ _ atR).1,?_⟩
    intro t es hit
    obtain ⟨u,other,progress⟩ := (next _ _ atR).2 _ _ hit
    refine ⟨_,other,?_⟩
    rcases progress with again | rest
    · refine ih again ?_
      intro l r current
      refine ⟨(next _ _ current).1,?_⟩
      intro a events left
      obtain ⟨z,right,more⟩ := (next _ _ current).2 _ _ left
      exact ⟨_,right,more.imp_right Follows.down⟩
    · exact rest.down

/-- Names of locals owned by this computation. Only those locals may
    be assigned. Pops must expose the original outer environment. -/
abbrev Names := List Nat

structure Resume (d : Document) (n : Nat) (src : ByteArray) (x : Locals) (a b : List Kont)
    (inside : Bool) (names : Names) : Prop where
  values : ∀ {s ys vs}, Ready src s → List.map Prod.fst (ys : Locals) = names →
    Follows d n (machine s (ys++x) a (.values vs)) (machine s (ys++x) b (.values vs))
  transfer : ∀ {s ys result}, inside = true → Ready src s → List.map Prod.fst (ys : Locals) = names →
    Follows d n (machine s (ys++x) a (.transfer result)) (machine s (ys++x) b (.transfer result))

theorem Resume.down {src x a b inside names} (next : Resume d (n+1) src x a b inside names) :
    Resume d n src x a b inside names :=
  ⟨fun r h => (next.values r h).down,fun yes r h => (next.transfer yes r h).down⟩

def Cert (inside : Bool) (names : Names) (e : Expr) : Prop :=
  ∀ {d n src s x ys a b}, Ready src s → List.map Prod.fst (ys : Locals) = names →
    Resume d n src x a b inside names →
    Follows d n (machine s (ys++x) a (.eval e)) (machine s (ys++x) b (.eval e))

theorem Cert.keep {e : Expr} (ok : Cert false [] e) : Erase.Keeps Eq true e e := by
  intro src d s m x a b r eq _ next
  subst m
  apply Follows.complete
  intro n
  refine ok (x := x) (ys := []) r rfl ⟨?_,by simp⟩
  intro t ys vs ready none
  simp at none
  subst ys
  exact Follows.ofRun (next rfl ready rfl)

end Decompiler.High.Track.Scoped
