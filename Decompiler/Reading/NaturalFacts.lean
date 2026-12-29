import Decompiler.Reading.ByteLift

namespace Decompiler.Reading.NaturalFacts

open MemoryBytes ByteLift

/-- A small commutative additive form. Non-additive expressions stay exact
    atoms, including their sample identities. This is neither interval equality
    nor a string-based rewrite of displayed names. -/
structure Sum where
  atoms : List Natural := []
  offset : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def atomValue (env : Environment) (term : Natural) : Nat := (term.eval env).getD 0
def sumAtoms (env : Environment) (atoms : List Natural) : Nat :=
  (atoms.map (atomValue env)).sum
def Sum.eval (env : Environment) (sum : Sum) : Nat := sumAtoms env sum.atoms + sum.offset

private def takeAtom (term : Natural) : List Natural → Option (List Natural)
  | [] => none
  | first :: rest => if term == first then some rest else (takeAtom term rest).map (first :: ·)

private theorem takeAtom_sum (env : Environment) (term : Natural) (atoms rest : List Natural)
    (found : takeAtom term atoms = some rest) :
    sumAtoms env atoms = atomValue env term + sumAtoms env rest := by
  induction atoms generalizing rest with
  | nil => simp [takeAtom] at found
  | cons first tail ih =>
    by_cases same : term = first
    · subst first
      have restEq : tail = rest := by simpa [takeAtom] using found
      simp [← restEq,sumAtoms]
    · simp only [takeAtom,beq_iff_eq,ite_eq_right same] at found
      cases ht : takeAtom term tail with
      | none => simp [ht] at found
      | some remaining =>
        have restEq : first :: remaining = rest := by simpa [ht] using found
        have previous := ih remaining ht
        simp only [← restEq,sumAtoms,List.map_cons,List.sum_cons] at *
        omega

def cancel : List Natural → List Natural → List Natural × List Natural
  | [],right => ([],right)
  | first :: rest,right =>
      match takeAtom first right with
      | some remaining => cancel rest remaining
      | none =>
          let result := cancel rest right
          (first :: result.1,result.2)

/-- Cancellation removes exactly the same semantic summands from both sides.
    It works even for failed atoms; clients separately preserve strictness
    before using this purely natural-arithmetic identity. -/
theorem cancel_sum (env : Environment) (left right : List Natural) :
    sumAtoms env left + sumAtoms env (cancel left right).2 =
      sumAtoms env right + sumAtoms env (cancel left right).1 := by
  induction left generalizing right with
  | nil => simp [cancel,sumAtoms]
  | cons first rest ih =>
    cases found : takeAtom first right with
    | none =>
      have previous := ih right
      simp only [cancel,found,sumAtoms,List.map_cons,List.sum_cons] at *
      omega
    | some remaining =>
      have previous := ih remaining
      have removed := takeAtom_sum env first right remaining found
      simp only [cancel,found,sumAtoms,List.map_cons,List.sum_cons] at *
      omega

/-- Natural subtraction is collected only when the right additive form is
    a submultiset of the left. This is an exact cancellation, with no unsigned
    word arithmetic or interval-based aliasing hidden in the representation. -/
def collect : Natural → Sum
  | .literal n => ⟨[],n⟩
  | .add left right =>
      let a := collect left
      let b := collect right
      ⟨a.atoms ++ b.atoms,a.offset+b.offset⟩
  | whole@(.sub left right) =>
      let a := collect left
      let b := collect right
      let remaining := cancel a.atoms b.atoms
      if remaining.2.isEmpty && b.offset ≤ a.offset then
        ⟨remaining.1,a.offset-b.offset⟩
      else ⟨[whole],0⟩
  | other => ⟨[other],0⟩

theorem collect_eval (env : Environment) (term : Natural) {n : Nat}
    (evaluated : term.eval env = some n) : (collect term).eval env = n := by
  induction term generalizing n with
  | literal value => simpa [Natural.eval,collect,Sum.eval,sumAtoms] using evaluated
  | word | length => simp [collect,Sum.eval,sumAtoms,atomValue,evaluated]
  | add left right ih jh =>
    cases hl : left.eval env with
    | none => simp [Natural.eval,hl] at evaluated
    | some a =>
      cases hr : right.eval env with
      | none => simp [Natural.eval,hl,hr] at evaluated
      | some b =>
        have same : a+b = n := by simpa [Natural.eval,hl,hr] using evaluated
        have first := ih hl
        have second := jh hr
        simp only [collect,Sum.eval,sumAtoms,List.map_append,List.sum_append] at *
        omega
  | sub left right ih jh =>
    simp only [collect]
    split
    · rename_i checked
      simp only [Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at checked
      cases hl : left.eval env with
      | none => simp [Natural.eval,hl] at evaluated
      | some a =>
        cases hr : right.eval env with
        | none => simp [Natural.eval,hl,hr] at evaluated
        | some b =>
          have same : a-b = n := by simpa [Natural.eval,hl,hr] using evaluated
          have first := ih hl
          have second := jh hr
          have canceled := cancel_sum env (collect left).atoms (collect right).atoms
          rw [checked.1] at canceled
          simp only [sumAtoms,List.map_nil,List.sum_nil,Nat.add_zero] at canceled
          simp only [Sum.eval,sumAtoms] at *
          omega
    · simp [Sum.eval,sumAtoms,atomValue,evaluated]

def atMost (left right : Natural) : Bool :=
  let a := collect left
  let b := collect right
  let remaining := cancel a.atoms b.atoms
  remaining.1.isEmpty && a.offset ≤ b.offset

theorem atMost_sound (env : Environment) (left right : Natural) {a b : Nat}
    (checked : atMost left right = true)
    (hl : left.eval env = some a) (hr : right.eval env = some b) : a ≤ b := by
  have first := collect_eval env left hl
  have second := collect_eval env right hr
  have canceled := cancel_sum env (collect left).atoms (collect right).atoms
  simp only [atMost,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at checked
  simp only [Sum.eval,sumAtoms] at first second
  rw [checked.1] at canceled
  simp only [sumAtoms,List.map_nil,List.sum_nil,Nat.add_zero] at canceled
  omega

def sumTerm : List Natural → Natural
  | [] => .literal 0
  | [term] => term
  | term :: rest => .add term (sumTerm rest)

def materialize (atoms : List Natural) (offset : Nat) : Natural :=
  if offset == 0 then sumTerm atoms
  else if atoms.isEmpty then .literal offset
  else .add (sumTerm atoms) (.literal offset)

def subtract (left right : Natural) : Natural :=
  let a := collect left
  let b := collect right
  let remaining := cancel a.atoms b.atoms
  if remaining.2.isEmpty && b.offset ≤ a.offset then
    materialize remaining.1 (a.offset-b.offset)
  else .sub left right

theorem repeated_sum (env : Environment) (term : Natural) (atoms : List Natural)
    (same : atoms.all (· == term) = true) :
    sumAtoms env atoms = atoms.length * atomValue env term := by
  induction atoms with
  | nil => simp [sumAtoms]
  | cons first rest ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at same
    rcases same with ⟨rfl,same⟩
    have previous := ih same
    simp only [sumAtoms,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

def atMostLower (lower : Natural → Nat) (left right : Natural) : Bool :=
  let a := collect left
  let b := collect right
  let remaining := cancel a.atoms b.atoms
  remaining.1.isEmpty && a.offset ≤ b.offset+(remaining.2.map lower).sum

private theorem sum_lower (env : Environment) (lower : Natural → Nat)
    (valid : ∀ term, lower term ≤ atomValue env term) (atoms : List Natural) :
    (atoms.map lower).sum ≤ sumAtoms env atoms := by
  induction atoms with
  | nil => simp [sumAtoms]
  | cons first rest ih =>
    have bound := valid first
    simp only [sumAtoms,List.map_cons,List.sum_cons] at *
    omega

theorem atMostLower_sound (env : Environment) (lower : Natural → Nat)
    (valid : ∀ term, lower term ≤ atomValue env term) (left right : Natural) {a b : Nat}
    (checked : atMostLower lower left right = true)
    (hl : left.eval env = some a) (hr : right.eval env = some b) : a ≤ b := by
  have first := collect_eval env left hl
  have second := collect_eval env right hr
  have canceled := cancel_sum env (collect left).atoms (collect right).atoms
  have lowerBound := sum_lower env lower valid (cancel (collect left).atoms (collect right).atoms).2
  simp only [atMostLower,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at checked
  rw [checked.1] at canceled
  simp only [Sum.eval,sumAtoms,List.map_nil,List.sum_nil,Nat.add_zero] at *
  omega

end Decompiler.Reading.NaturalFacts
