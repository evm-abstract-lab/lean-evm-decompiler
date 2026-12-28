import Decompiler.High.Track.RepeatFacts

/-!
Reuse a successful binary comparison on the same lexical path. Only the
lookup key changes. The result concerns the original guard at the same
memory and locals, including any partial reads in its operands.
-/
namespace Decompiler.High.Track.Repeat.Facts
open EvmLang EvmLang.High EvmSemantics Simplify

private def Compares (op : String) (f : UInt256 → UInt256 → Bool) : Prop :=
  ∀ m x a b pass, fetch m x (.apply op [] [a,b]) = some (.boolean pass) ↔
    ∃ u v, (fetch m x a).bind Scalar.numeric = some u ∧
      (fetch m x b).bind Scalar.numeric = some v ∧ f u v = pass

private theorem compares {op : String} {f : UInt256 → UInt256 → Bool}
    (law : ∀ i j : Scalar, oneValue op [] [i,j] = (do
      return .boolean (f (← i.numeric) (← j.numeric)))) : Compares op f := by
  intro m x a b pass
  unfold fetch
  rw [readTerm]
  cases left : readTerm (some (.bytes m.data.toList)) x a <;>
    cases right : readTerm (some (.bytes m.data.toList)) x b <;>
      simp [readTerms,left,right,law,Option.bind_eq_some_iff]

-- These operators read the bits of either word constructor and reject
-- Boolean inputs. The order is unsigned. The separate evm.slt and
-- evm.sgt primitives produce words and cannot witness a Boolean guard.
private theorem eq : Compares "==" (· == ·) :=
  compares (by intro i j; cases i <;> cases j <;> rfl)
private theorem ne : Compares "!=" (· != ·) :=
  compares (by intro i j; cases i <;> cases j <;> rfl)
private theorem lt : Compares "<" (fun u v => decide (u.toNat < v.toNat)) :=
  compares (by intro i j; cases i <;> cases j <;> rfl)
private theorem gt : Compares ">" (fun u v => decide (v.toNat < u.toNat)) :=
  compares (by intro i j; cases i <;> cases j <;> rfl)
private theorem le : Compares "<=" (fun u v => decide (u.toNat ≤ v.toNat)) :=
  compares (by intro i j; cases i <;> cases j <;> rfl)
private theorem ge : Compares ">=" (fun u v => decide (v.toNat ≤ u.toNat)) :=
  compares (by intro i j; cases i <;> cases j <;> rfl)

private structure Alternatives (op swapped negated both : String) : Prop where
  numeric : ∃ f, Compares op f
  original : ∀ {m x a b pass},
    fetch m x (.apply swapped [] [b,a]) = some (.boolean pass) ∨
    fetch m x (.apply negated [] [a,b]) = some (.boolean (!pass)) ∨
    fetch m x (.apply both [] [b,a]) = some (.boolean (!pass)) →
    fetch m x (.apply op [] [a,b]) = some (.boolean pass)

private theorem alternatives {op swapped negated both : String} {f g h k : UInt256 → UInt256 → Bool}
    (base : Compares op f) (rev : Compares swapped g) (neg : Compares negated h)
    (flip : Compares both k) (sym : ∀ u v, g v u = f u v)
    (inv : ∀ u v, h u v = !f u v) (sym' : ∀ u v, k v u = h u v) :
    Alternatives op swapped negated both := by
  refine ⟨⟨f,base⟩,?_⟩
  intro m x a b pass hit
  rw [base]
  rw [rev,neg,flip] at hit
  have cancel (p q : Bool) : ((!p) = !q) ↔ p = q := by simp
  simp only [sym,sym',inv,cancel] at hit
  rcases hit with ⟨v,u,r,l,test⟩ | same | ⟨v,u,r,l,test⟩
  · exact ⟨u,v,l,r,test⟩
  · exact same
  · exact ⟨u,v,l,r,test⟩

/-- Operators for swapping, negating, and doing both, respectively. -/
def comparisonForms? : String → Option (String × String × String)
  | "==" => some ("==","!=","!=")
  | "!=" => some ("!=","==","==")
  | "<"  => some (">",">=","<=")
  | ">"  => some ("<","<=",">=")
  | "<=" => some (">=",">","<")
  | ">=" => some ("<=","<",">")
  | _ => none

private theorem comparisonForms_ok {op swapped negated both : String}
    (entry : comparisonForms? op = some (swapped,negated,both)) :
    Alternatives op swapped negated both := by
  have same (u v : UInt256) : (v == u) = (u == v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact eq_comm
  have diff (u v : UInt256) : (v != u) = (u != v) := congrArg Bool.not (same u v)
  have notLT (u v : UInt256) : decide (v.toNat ≤ u.toNat) = !decide (u.toNat < v.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp
  have notLE (u v : UInt256) : decide (v.toNat < u.toNat) = !decide (u.toNat ≤ v.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp
  unfold comparisonForms? at entry
  split at entry <;> cases entry
  · exact alternatives eq eq ne ne same (fun _ _ => rfl) diff
  · exact alternatives ne ne eq eq diff (fun _ _ => (Bool.not_not _).symm) same
  · exact alternatives lt gt ge le (fun _ _ => rfl) notLT (fun _ _ => rfl)
  · exact alternatives gt lt le ge (fun _ _ => rfl) (fun u v => notLT v u) (fun _ _ => rfl)
  · exact alternatives le ge gt lt (fun _ _ => rfl) notLE (fun _ _ => rfl)
  · exact alternatives ge le lt gt (fun _ _ => rfl) (fun u v => notLE v u) (fun _ _ => rfl)

/-- Reject operands whose outer form cannot supply a number. Local types
    and successful argument reads come from the witnessed comparison. -/
def comparisonOperand : Expr → Bool
  | .var _ | .literal (.uint _) | .literal (.sint _) => true
  | .apply op fs _ =>
    match pureTypes op fs with
    | some (_,[.number]) => true
    | _ => false
  | _ => false

private theorem comparisonOperand_ok {m x a u}
    (hit : (fetch m x a).bind Scalar.numeric = some u) : comparisonOperand a = true := by
  cases a <;> try contradiction
  case var => rfl
  case literal v => cases v <;> first | rfl | contradiction
  case apply op fs args =>
    obtain ⟨v,read,num⟩ := Option.bind_eq_some_iff.mp hit
    have kind : Pure.ScalarKind v = .number := by cases v <;> first | rfl | contradiction
    unfold fetch at read
    rw [readTerm] at read
    obtain ⟨_,_,value⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,pure,out⟩ := Option.bind_eq_some_iff.mp value
    split at out <;> cases out
    simp [comparisonOperand,pureValues_typed pure,kind]

private def alternate? (q : Context) (a b : Expr) (pass : Bool)
    {op swapped negated both : String} (ok : Alternatives op swapped negated both) :
    Option (PLift (∀ {m x}, Holds q m x →
      fetch m x (.apply op [] [a,b]) = some (.boolean pass))) :=
  (known? q (.apply swapped [] [b,a]) pass).map
    (fun h => ⟨fun pre => ok.original (.inl (h.down pre))⟩) <|>
  (known? q (.apply negated [] [a,b]) (!pass)).map
    (fun h => ⟨fun pre => ok.original (.inr (.inl (h.down pre)))⟩) <|>
  (known? q (.apply both [] [b,a]) (!pass)).map
    (fun h => ⟨fun pre => ok.original (.inr (.inr (h.down pre)))⟩)

/-- Fallback after an exact lookup misses. Defer operand signature checks
    until a key matches, and stop looking as soon as one matches. -/
def knownComparison? (q : Context) (c : Expr) (pass : Bool) :
    Option (PLift (∀ {m x}, Holds q m x → fetch m x c = some (.boolean pass))) :=
  if q.tests.isEmpty then none else
  match c with
  | .apply op [] [a,b] =>
    match entry : comparisonForms? op with
    | some (_,_,_) =>
      (alternate? q a b pass (comparisonForms_ok entry)).filter
        (fun _ => comparisonOperand a && comparisonOperand b)
    | none => none
  | _ => none

/-- Characterize hits using the existing alias-aware lookup on each key. -/
theorem knownComparison?_iff {op swapped negated both : String}
    (entry : comparisonForms? op = some (swapped,negated,both))
    (q : Context) (a b : Expr) (pass : Bool) :
    (knownComparison? q (.apply op [] [a,b]) pass).isSome = true ↔
      comparisonOperand a = true ∧ comparisonOperand b = true ∧
      ((known? q (.apply swapped [] [b,a]) pass).isSome = true ∨
       (known? q (.apply negated [] [a,b]) (!pass)).isSome = true ∨
       (known? q (.apply both [] [b,a]) (!pass)).isSome = true) := by
  unfold knownComparison?
  split
  · rename_i empty
    simp [known?,empty]
  · dsimp only
    split <;> rename_i hit <;> cases hit.symm.trans entry
    have filter {α : Type} (o : Option α) (p : Bool) :
        (o.filter fun _ => p).isSome = (p && o.isSome) := by
      cases o <;> cases p <;> rfl
    rw [filter]
    simp [alternate?,and_assoc]

/-- With valid facts, the operand filter never loses a hit. This includes
    compound operands without requiring any prior proof of totality. -/
theorem knownComparison?_of_known {op swapped negated both : String}
    (entry : comparisonForms? op = some (swapped,negated,both))
    {q : Context} {m x a b pass} (pre : Holds q m x)
    (hit : (known? q (.apply swapped [] [b,a]) pass).isSome = true ∨
      (known? q (.apply negated [] [a,b]) (!pass)).isSome = true ∨
      (known? q (.apply both [] [b,a]) (!pass)).isSome = true) :
    (knownComparison? q (.apply op [] [a,b]) pass).isSome = true := by
  have read {c p} (h : (known? q c p).isSome = true) : fetch m x c = some (.boolean p) :=
    ((known? q c p).get h).down pre
  have ok := comparisonForms_ok entry
  have success := ok.original (hit.imp read (Or.imp read read))
  obtain ⟨_,law⟩ := ok.numeric
  obtain ⟨_,_,l,r,_⟩ := (law ..).mp success
  exact (knownComparison?_iff entry q a b pass).mpr
    ⟨comparisonOperand_ok l,comparisonOperand_ok r,hit⟩

/-- Learning any one alternate suffices, for either passing edge. -/
theorem knownComparison?_learn {op swapped negated both : String}
    (entry : comparisonForms? op = some (swapped,negated,both))
    (q : Context) {a b : Expr} (pass : Bool)
    (left : comparisonOperand a = true) (right : comparisonOperand b = true) :
    (knownComparison? (learn q (.apply swapped [] [b,a]) pass)
      (.apply op [] [a,b]) pass).isSome = true ∧
    (knownComparison? (learn q (.apply negated [] [a,b]) (!pass))
      (.apply op [] [a,b]) pass).isSome = true ∧
    (knownComparison? (learn q (.apply both [] [b,a]) (!pass))
      (.apply op [] [a,b]) pass).isSome = true := by
  simp [knownComparison?_iff entry,left,right,known_learn]

end Decompiler.High.Track.Repeat.Facts
