import Decompiler.High.Simplify.Fragment

/-!
Closure conversion of a straight-line expression. Local zero is the
initial byte buffer. Every local produced by the function (including
a new version of the buffer) has a fresh numeric index. The relation
records *successful* captures. Even a read after a faulting fee cannot
justify speculatively looking up an unbound argument.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify

structure Names where
  refs : List (Nat × Nat)
  current : Nat
  next : Nat
  /-- A buffer name is valid only after capture or an explicit write. -/
  image : Bool
  deriving Inhabited

def contents (m : ByteArray) := Scalar.bytes m.data.toList

/-- Scalar-only fragments have no implicit access to a byte image. -/
def Reads (ρ : Names) (x y : Locals) : Prop :=
  ∀ i j, ρ.refs.lookup i = some j →
    j < ρ.next ∧ ∃ v, x.lookup i = some v ∧ y.lookup j = some v

structure Matches (ρ : Names) (x y : Locals) (m : ByteArray) : Prop where
  buffer : ρ.image = true → y.lookup ρ.current = some (contents m)
  bound : ρ.image = true → ρ.current < ρ.next
  lookup : Reads ρ x y

/-- A new source binding and a new version of the byte buffer each
    occupy a single immutable local in the extracted function. -/
def Names.save (ρ : Names) (n : Nat) : Names := ⟨(n,ρ.next)::ρ.refs,ρ.current,ρ.next+1,ρ.image⟩

def Names.write (ρ : Names) : Names := ⟨ρ.refs,ρ.next,ρ.next+1,true⟩

variable {ρ : Names} {x y : Locals} {m : ByteArray}

theorem Reads.save (h : Reads ρ x y) (n : Nat) (v : Scalar) :
    Reads (ρ.save n) ((n,v)::x) ((ρ.next,v)::y) := by
  intro i j eq
  simp only [Names.save,List.lookup] at eq
  by_cases same : i = n
  · subst i
    simp at eq
    subst j
    exact ⟨Nat.lt_succ_self _,v,by simp [List.lookup],by simp [List.lookup]⟩
  · rw [beq_eq_false_iff_ne.mpr same] at eq
    obtain ⟨less,w,a,b⟩ := h i j eq
    refine ⟨Nat.lt_succ_of_lt less,w,?_,?_⟩
    · simp [List.lookup,beq_eq_false_iff_ne.mpr same,a]
    · simp [List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less),b]

theorem Matches.save (h : Matches ρ x y m) (n : Nat) (v : Scalar) :
    Matches (ρ.save n) ((n,v)::x) ((ρ.next,v)::y) m where
  buffer := by
    intro uses
    simp [Names.save,List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (h.bound uses)),h.buffer uses]
  bound := fun uses => Nat.lt_succ_of_lt (h.bound uses)
  lookup := h.lookup.save n v

theorem Matches.write (h : Matches ρ x y m) (bytes : Octets) :
    Matches ρ.write x ((ρ.next,.bytes bytes)::y) ⟨bytes.toArray⟩ where
  buffer := by simp [Names.write,contents,List.lookup]
  bound := fun _ => Nat.lt_succ_self _
  lookup := by
    intro i j eq
    obtain ⟨less,w,a,b⟩ := h.lookup i j eq
    exact ⟨Nat.lt_succ_of_lt less,w,a,by simp [List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less),b]⟩

/-- No source operand is accessed via an implicitly imported machine
    variable. Any omitted name or unsupported argument stops extraction. -/
def limit := 1048576

structure Term (image : Bool) (ρ : Names) (e : Expr) where
  term : Expr
  source : admissible true limit e = true
  pure : simple ρ.next term = true
  equal : ∀ {x y m}, Reads ρ x y → (image = true → y.lookup ρ.current = some (contents m)) →
    readTerm (some (contents m)) x e = compute y term

structure Terms (image : Bool) (ρ : Names) (es : List Expr) where
  terms : List Expr
  source : admissibleList true limit es = true
  pure : simpleList ρ.next terms = true
  equal : ∀ {x y m}, Reads ρ x y → (image = true → y.lookup ρ.current = some (contents m)) →
    readTerms (some (contents m)) x es = computeList y terms

mutual
def term (image : Bool) (ρ : Names) : (e : Expr) → Option (Term image ρ e)
  | .literal v => some ⟨.literal v,rfl,rfl,fun _ _ => rfl⟩
  | .buffer =>
    if bound : image = true ∧ ρ.current < ρ.next then
      some ⟨.var ρ.current,rfl,decide_eq_true bound.2,fun _ h => (h bound.1).symm⟩
    else none
  | .var n => do
    let ⟨j,found⟩ ← (ρ.refs.lookup n).attach
    if ok : n < limit ∧ j < ρ.next then
      return ⟨.var j,decide_eq_true ok.1,decide_eq_true ok.2,by
        intro x y m h _
        obtain ⟨_,_,left,right⟩ := h n j found
        exact left.trans right.symm⟩
    else none
  | .apply op fs es => do
    if pure : unaryOutput op fs then
      let vs ← terms image ρ es
      return ⟨.apply op fs vs.terms,(Bool.and_eq_true _ _).mpr ⟨pure,vs.source⟩,
        (Bool.and_eq_true _ _).mpr ⟨pure,vs.pure⟩,by
          intro x y m h buf
          exact congrArg (·.bind (oneValue op fs)) (vs.equal h buf)⟩
    else none
  | _ => none
termination_by structural e => e

def terms (image : Bool) (ρ : Names) : (es : List Expr) → Option (Terms image ρ es)
  | [] => some ⟨[],rfl,rfl,fun _ _ => rfl⟩
  | e::es => do
    let v ← term image ρ e
    let vs ← terms image ρ es
    return ⟨v.term::vs.terms,(Bool.and_eq_true _ _).mpr ⟨v.source,vs.source⟩,
      (Bool.and_eq_true _ _).mpr ⟨v.pure,vs.pure⟩,by
        intro x y m h buf
        change readTerms _ _ _ = readTerms none _ _
        have head := v.equal h buf
        have rest := vs.equal h buf
        unfold compute at head
        unfold computeList at rest
        rw [readTerms,readTerms,head,rest]⟩
termination_by structural es => es
end

abbrev Value (ρ : Names) := Term ρ.image ρ
abbrev liftValue (ρ : Names) := term ρ.image ρ

end Decompiler.High.Outline
