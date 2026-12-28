import Decompiler.High.Track.Values

/-!
Select a branch from the closed bounds of two atomic unsigned operands.
The bounds constrain successful reads only. A missing local can still
stop the source machine during the silent evaluation of the predicate.
-/
namespace Decompiler.High.Track.Implied
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Fact.two from Decompiler.High.Track.Values

private abbrev Rule (cmp : UInt256 → UInt256 → Bool) :=
  (l r : Nat × Nat) → Option {flag : Bool // ∀ {x y : UInt256},
    (l.1 ≤ x.toNat ∧ x.toNat ≤ l.2) → (r.1 ≤ y.toNat ∧ y.toNat ≤ r.2) → cmp x y = flag}

/-- Disjoint intervals exclude equality. Ordering both ways forces
    both successful reads to have the same singleton value. -/
private def equal : Rule (· == ·) := fun l r =>
  if h : l.2 < r.1 ∨ r.2 < l.1 then
    some ⟨false,by
      intro x y hx hy
      apply beq_eq_false_iff_ne.mpr
      rintro rfl
      omega⟩
  else if h : l.2 ≤ r.1 ∧ r.2 ≤ l.1 then
    some ⟨true,by
      intro x y hx hy
      apply beq_iff_eq.mpr
      exact congrArg UInt256.mk (Fin.ext (show x.toNat = y.toNat by omega))⟩
  else none

private def different : Rule (· != ·) := fun l r => do
  let ⟨flag,ok⟩ ← equal l r
  return ⟨!flag,fun hx hy => congrArg Bool.not (ok hx hy)⟩

private def atMost : Rule (fun x y => decide (x.toNat ≤ y.toNat)) := fun l r =>
  if h : l.2 ≤ r.1 then some ⟨true,by intro x y hx hy; exact decide_eq_true (by omega)⟩
  else if h : r.2 < l.1 then some ⟨false,by intro x y hx hy; exact decide_eq_false (by omega)⟩
  else none

private def below : Rule (fun x y => decide (x.toNat < y.toNat)) := fun l r =>
  if h : l.2 < r.1 then some ⟨true,by intro x y hx hy; exact decide_eq_true (by omega)⟩
  else if h : r.2 ≤ l.1 then some ⟨false,by intro x y hx hy; exact decide_eq_false (by omega)⟩
  else none

private def reverse {cmp} (rule : Rule cmp) : Rule (fun x y => cmp y x) := fun l r => do
  let ⟨flag,ok⟩ ← rule r l
  return ⟨flag,fun hx hy => ok hy hx⟩

private def name : EvmLang.High.Expr → Nat
  | .var n => n
  | _ => 0

private theorem atomic {q e bounds cap} (known : (Fact.atom q e).info.interval? = some bounds)
    (small : name e < cap) : admissible true cap e = true := by
  cases e <;> first | rfl | exact decide_eq_true small | contradiction

/-- This implication works for branch results, discarded statements and
    terminal paths. It imposes no condition on the unchosen arm. -/
def Selects (q : Context) (c : EvmLang.High.Expr) (flag : Bool) : Prop :=
  ∀ {yes no out : EvmLang.High.Expr} {src d s x a b}, Ready src s → q.holds s.memory x →
    Run d (machine s x a (.eval (if flag then yes else no))) (machine s x b (.eval out)) →
    Run d (machine s x a (.eval (.branch c yes no))) (machine s x b (.eval out))

theorem Selects.part {q : Context} {c flag} (known : Selects q c flag)
    {yes no out : EvmLang.High.Expr} {Q : Post}
    (part : Prefix q.holds (if flag then yes else no) out Q) :
    Prefix q.holds (.branch c yes no) out Q := by
  intro src d s x a b ready pre resume
  exact known ready pre (part ready pre resume)

theorem Selects.tail {q : Context} {c flag} (known : Selects q c flag)
    {yes no out : EvmLang.High.Expr} {dead : Bool}
    (part : Tail dead q.holds (if flag then yes else no) out) :
    Tail dead q.holds (.branch c yes no) out := by
  intro src d s x a b ready pre endAt
  exact known ready pre (part ready pre endAt)

private theorem chosen {q : Context} {c : EvmLang.High.Expr} {flag : Bool} {cap : Nat}
    (test : admissible true cap c = true)
    (known : ∀ {m x v}, q.holds m x → fetch m x c = some v → v = .boolean flag) :
    Selects q c flag := by
  intro yes no out src d s x a b ready pre resume
  let ks := Kont.choose yes no :: a
  have enter : d.step (machine s x a (.eval (.branch c yes no))) =
      some (machine s x ks (.eval c),[]) := liveStep ready rfl
  have path := evaluateWith (d := d) true x ks ready.live c test
  cases hit : readTerm (image s true) x c with
  | none =>
    rw [hit] at path
    obtain ⟨_,stopped,live,bad⟩ := path
    exact Run.stopped ready.live ((Silent.one enter).then stopped) live bad
  | some v =>
    rw [hit,known pre hit] at path
    have finish : d.step (machine s x ks (.values [.boolean flag])) =
        some (machine s x a (.eval (if flag then yes else no)),[]) := liveStep ready rfl
    exact Run.left ready.live ((Silent.one enter).then (Silent.then path (.one finish))) resume

private def binary? (q : Context) (a b : EvmLang.High.Expr) {op : String} {cmp}
    (rule : Rule cmp) (single : unaryOutput op [] = true)
    (law : ∀ x y, oneValue op [] [.uint x,.uint y] = some (.boolean (cmp x y))) :
    Option {flag : Bool // Selects q (.apply op [] [a,b]) flag} := do
  let ⟨l,left⟩ ← (Fact.atom q a).info.interval?.attach
  let ⟨r,right⟩ ← (Fact.atom q b).info.interval?.attach
  let ⟨flag,ok⟩ ← rule l r
  return ⟨flag,by
    let cap := max (name a) (name b) + 1
    apply chosen (flag := flag) (cap := cap)
    · have ha := atomic left (show name a < cap by unfold cap; omega)
      have hb := atomic right (show name b < cap by unfold cap; omega)
      simp [admissible,admissibleList,single,ha,hb]
    · intro m env v pre hit
      obtain ⟨i,j,first,last,result⟩ := Fact.two hit
      obtain ⟨x,rfl,hx⟩ := Info.interval ((Fact.atom q a).sound pre first) left
      obtain ⟨y,rfl,hy⟩ := Info.interval ((Fact.atom q b).sound pre last) right
      rw [law,ok hx hy] at result
      exact (Option.some.inj result).symm⟩

/-- Inspect only the predicate. The caller supplies the selected arm's
    proof and keeps any enclosing fees. -/
def select? (q : Context) (c : EvmLang.High.Expr) :
    Option {b : Bool // Selects q c b} :=
  match c with
  | .apply "==" [] [x,y] => binary? q x y equal rfl (fun _ _ => rfl)
  | .apply "!=" [] [x,y] => binary? q x y different rfl (fun _ _ => rfl)
  | .apply "<=" [] [x,y] => binary? q x y atMost rfl (fun _ _ => rfl)
  | .apply ">=" [] [x,y] => binary? q x y (reverse atMost) rfl (fun _ _ => rfl)
  | .apply "<" [] [x,y] => binary? q x y below rfl (fun _ _ => rfl)
  | .apply ">" [] [x,y] => binary? q x y (reverse below) rfl (fun _ _ => rfl)
  | _ => none

variable {q : Context} {x y : EvmLang.High.Expr} {l r : Nat × Nat}

/-- An upper bound suffices even when the comparison can be tight. -/
private theorem select?_le (left : (Fact.atom q x).info.interval? = some l)
    (right : (Fact.atom q y).info.interval? = some r) (le : l.2 ≤ r.1) :
    (select? q (.apply "<=" [] [x,y])).map Subtype.val = some true := by
  simp [select?,binary?,Option.attach_eq_some _ ⟨l,left⟩,Option.attach_eq_some _ ⟨r,right⟩,
    atMost,le]

/-- In particular, a positive lower bound rules out a zero literal. -/
private theorem select?_disjoint (left : (Fact.atom q x).info.interval? = some l)
    (right : (Fact.atom q y).info.interval? = some r) (apart : l.2 < r.1 ∨ r.2 < l.1) :
    (select? q (.apply "==" [] [x,y])).map Subtype.val = some false := by
  simp [select?,binary?,Option.attach_eq_some _ ⟨l,left⟩,Option.attach_eq_some _ ⟨r,right⟩,
    equal,apart]

end Decompiler.High.Track.Implied
