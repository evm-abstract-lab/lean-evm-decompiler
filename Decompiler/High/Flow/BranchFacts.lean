import Decompiler.High.Flow.Primitive

/-!
Allow an incoming edge to forget a stronger bound without losing a
captured name. No value can be justified by the name alone. The check
requires every possible incoming value to satisfy the destination type.
-/
namespace Decompiler.High.Flow.BranchFacts
open EvmSemantics EvmLang EvmLang.High DecompilerBase.Structured

def tighten (a : Arg) (range : Nat × Nat) : Arg :=
  match a with
  | .local n => if 0 < range.1 || range.2 < UInt256.size then .bounded n range.1 range.2 else a
  | .bounded n lo hi =>
    if lo < range.1 || range.2 < hi then .bounded n (max lo range.1) (min hi range.2) else a
  | _ => a

theorem tight {env a v range} (ok : Arg.word env a = some v)
    (limits : Prod.fst range ≤ v.toNat ∧ v.toNat < Prod.snd range) :
    (tighten a range).word env = some v := by
  cases a <;> try exact ok
  case «local» n =>
    rw [tighten]
    split
    · have get : env.lookup n = some (.uint v) := by
        cases h : env.lookup n with
        | none => simp [Arg.word,h] at ok
        | some w => cases w <;> simp [Arg.word,h] at ok <;> simp [ok]
      exact Arg.bounded_word.mpr ⟨get,limits⟩
    · exact ok
  case bounded n lo hi =>
    rw [tighten]
    split
    · obtain ⟨get,first,second⟩ := Arg.bounded_word.mp ok
      exact Arg.bounded_word.mpr ⟨get,by omega,by omega⟩
    · exact ok

private def compatible : Arg → Arg → Bool
  | .bounded n lo hi, .bounded m lower upper => n == m && lower ≤ lo && hi ≤ upper
  | .bounded n .., .local m => n == m
  | a,b => decide (a = b)

private theorem forget {env a b v} (ok : compatible a b = true) (read : Arg.word env a = some v) :
    Arg.word env b = some v := by
  cases a <;> cases b <;> simp [compatible] at ok <;> try contradiction
  all_goals try (subst_vars; exact read)
  case signed.signed => obtain ⟨rfl,rfl⟩ := ok; exact read
  case choices.choices => obtain ⟨rfl,rfl⟩ := ok; exact read
  case fragment.fragment => obtain ⟨rfl,rfl,rfl⟩ := ok; exact read
  case bounded.local n lo hi m =>
    subst m
    have h := (Arg.bounded_word.mp read).1
    simp [Arg.word,h]
  case bounded.bounded n lo hi m lower upper =>
    obtain ⟨⟨rfl,l⟩,h⟩ := ok
    obtain ⟨found,x,y⟩ := Arg.bounded_word.mp read
    exact Arg.bounded_word.mpr ⟨found,by omega,by omega⟩

def agrees : List Arg → List Arg → Bool
  | [],[] => true
  | a::xs,b::ys => compatible a b && agrees xs ys
  | _,_ => false

theorem identical (xs : List Arg) : agrees xs xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [agrees,compatible,ih]

private theorem lower {env xs ys vs} (ok : agrees xs ys = true) (seen : arguments env xs = some vs) :
    arguments env ys = some vs := by
  induction xs generalizing ys vs with
  | nil => cases ys <;> first | exact seen | contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      rw [agrees,Bool.and_eq_true] at ok
      rw [arguments_cons] at seen
      cases word : a.word env with
      | none => simp [word] at seen
      | some v =>
        cases tail : arguments env xs with
        | none => simp [word,tail] at seen
        | some ws =>
          rw [arguments_cons,forget ok.1 word,ih ok.2 tail]
          rw [word,tail] at seen
          exact seen

def adapt {src pc xs ys port} (ok : agrees xs ys = true) (body : Region src pc ys port) :
    Region src pc xs port :=
  ⟨body.body,fun doc s env ks vs r input => body.closes doc s env ks vs r (lower ok input)⟩

/-- Both facts refer to the same immutable binding. Select their hull as
    a proposal. The producer checks the result at every actual arrival. -/
def shared (a b : Arg) : Arg :=
  match a,b with
  | .bounded n lo hi,.bounded m lower upper =>
    if n == m then .bounded n (min lo lower) (max hi upper) else a
  | .bounded n ..,.local m => if n == m then b else a
  | _,_ => a

def unchanged (a b : Arg) : Bool :=
  match a,b with
  | .bounded n ..,.bounded m .. | .bounded n ..,.local m | .local n,.bounded m .. => n == m
  | _,_ => a == b

def merge (xs ys : List Arg) : List Arg :=
  if xs.length == ys.length then xs.zipWith shared ys else xs

end Decompiler.High.Flow.BranchFacts
