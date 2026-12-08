import Decompiler.Reading.ByteLift

namespace Decompiler.Reading.ByteLiftGuards

open EvmSemantics MemoryBytes ByteLift

/-- Deleting a guard also deletes its strict operand evaluations. A term may
    be discarded only when those evaluations cannot fail; a raw returndata
    source is deliberately excluded by ByteQuery.total. -/
def total : Natural → Bool
  | .word value => ByteQuery.scalarTotal value
  | .length value => ByteQuery.total value
  | .literal _ => true
  | .add left right | .sub left right => total left && total right

theorem total_sound (env : Environment) (term : Natural) (checked : total term = true) :
    ∃ value, term.eval env = some value := by
  induction term with
  | word value =>
    obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words value checked
    exact ⟨n.toNat,by simp [Natural.eval,hn]⟩
  | length value =>
    obtain ⟨bytes,hb⟩ := ByteQuery.total_sound env value checked
    exact ⟨bytes.size,by simp [Natural.eval,hb]⟩
  | literal n => exact ⟨n,rfl⟩
  | add left right ih jh | sub left right ih jh =>
    simp only [total,Bool.and_eq_true] at checked
    obtain ⟨a,ha⟩ := ih checked.1
    obtain ⟨b,hb⟩ := jh checked.2
    simp [Natural.eval,ha,hb]

def add (left right : Natural) : Natural :=
  match left,right with
  | .literal 0,_ => right
  | _,.literal 0 => left
  | .literal a,.literal b => .literal (a+b)
  | .add a (.literal m),.literal n | .literal n,.add a (.literal m) => .add a (.literal (m+n))
  | .literal n,a => .add a (.literal n)
  | _,_ => .add left right

theorem add_eval (env : Environment) (left right : Natural) :
    (add left right).eval env = (Natural.add left right).eval env := by
  unfold add
  split <;> simp_all [Natural.eval,Option.bind_assoc,Nat.add_comm,Nat.add_left_comm]

def sub (left right : Natural) : Natural :=
  match left,right with
  | .literal a,.literal b => .literal (a-b)
  | _,.literal 0 => left
  | _,_ => .sub left right

theorem sub_eval (env : Environment) (left right : Natural) :
    (sub left right).eval env = (Natural.sub left right).eval env := by
  unfold sub
  split <;> simp_all [Natural.eval]

/-- Convert word arithmetic to natural arithmetic only when interval facts
    prove the two meanings coincide. Remaining modular operations stay as
    word terms, so this cannot erase a genuine wrap guard. -/
def word : Expr → Natural
  | .lit n => .literal n.toNat
  | e@(.binary 1 left right) =>
      if (bounds left).hi+(bounds right).hi < UInt256.size then add (word left) (word right)
      else .word e
  | e@(.binary 3 left right) =>
      if (bounds right).hi ≤ (bounds left).lo then sub (word left) (word right)
      else .word e
  | e => .word e

theorem word_eval (env : Environment) (expression : Expr) :
    (word expression).eval env = (Natural.word expression).eval env := by
  fun_induction word expression with
  | case1 n => rfl
  | case2 left right fits ih jh =>
    rw [add_eval]
    simp only [Natural.eval,ih,jh]
    cases hl : left.eval env.words with
    | none => simp [Expr.eval,hl]
    | some a =>
      cases hr : right.eval env.words with
      | none => simp [Expr.eval,hl,hr]
      | some b =>
        have boundA := (bounds_sound env.words left hl).2
        have boundB := (bounds_sound env.words right hr).2
        have noWrap : a.toNat+b.toNat < UInt256.size := by omega
        simp only [Expr.eval,Word.binary,hl,hr]
        change some (a.toNat+b.toNat) = some ((a.toNat+b.toNat)%UInt256.size)
        rw [Nat.mod_eq_of_lt noWrap]
  | case3 left right wraps => rfl
  | case4 left right fits ih jh =>
    rw [sub_eval]
    simp only [Natural.eval,ih,jh]
    cases hl : left.eval env.words with
    | none => simp [Expr.eval,hl]
    | some a =>
      cases hr : right.eval env.words with
      | none => simp [Expr.eval,hl,hr]
      | some b =>
        have boundA := (bounds_sound env.words left hl).1
        have boundB := (bounds_sound env.words right hr).2
        have ordered : b.toNat ≤ a.toNat := by omega
        simp only [Expr.eval,Word.binary,hl,hr]
        change some (a.toNat-b.toNat) = some ((a.val-b.val).val)
        rw [Fin.sub_val_of_le (by exact ordered)]
        rfl
  | case5 left right wraps => rfl
  | case6 => rfl

def term : Natural → Natural
  | .word value => word value
  | .length value =>
      if ByteQuery.total value then
        match ByteQuery.width value with
        | some size => if ByteQuery.scalarTotal size then word size else .length value
        | none => .length value
      else .length value
  | .literal n => .literal n
  | .add left right => add (term left) (term right)
  | .sub left right => sub (term left) (term right)

theorem term_eval (env : Environment) (input : Natural) :
    (term input).eval env = input.eval env := by
  induction input with
  | word value => exact word_eval env value
  | literal => rfl
  | length value =>
    unfold term
    split
    · rename_i valueTotal
      cases known : ByteQuery.width value with
      | none => rfl
      | some size =>
        dsimp only
        split
        · rename_i sizeTotal
          obtain ⟨bytes,bytesEval⟩ := ByteQuery.total_sound env value valueTotal
          obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words size sizeTotal
          rw [word_eval]
          simp [Natural.eval,bytesEval,hn,ByteQuery.width_sound known bytesEval hn]
        · rfl
    · rfl
  | add left right ih jh =>
    rw [term,add_eval]
    simp only [Natural.eval,ih,jh]
  | sub left right ih jh =>
    rw [term,sub_eval]
    simp only [Natural.eval,ih,jh]

/-- These intervals use ordinary natural arithmetic, not Range.add/sub's
    256-bit operations. A missing byte width simply declines simplification. -/
def interval : Natural → Option (Nat × Nat)
  | .word value => some ((bounds value).lo,(bounds value).hi)
  | .length value => do
      let size ← ByteQuery.width value
      guard (ByteQuery.scalarTotal size)
      return ((bounds size).lo,(bounds size).hi)
  | .literal n => some (n,n)
  | .add left right => do
      let a ← interval left
      let b ← interval right
      return (a.1+b.1,a.2+b.2)
  | .sub left right => do
      let a ← interval left
      let b ← interval right
      return (a.1-b.2,a.2-b.1)

theorem interval_sound (env : Environment) (input : Natural) {lo hi value : Nat}
    (known : interval input = some (lo,hi)) (actual : input.eval env = some value) :
    lo ≤ value ∧ value ≤ hi := by
  induction input generalizing lo hi value with
  | word expression =>
    cases h : expression.eval env.words with
    | none => simp [Natural.eval,h] at actual
    | some n =>
      have same : value = n.toNat := by simpa [Natural.eval,h] using actual.symm
      have shape : (bounds expression).lo = lo ∧ (bounds expression).hi = hi := by
        simpa [interval] using known
      have bound := bounds_sound env.words expression h
      change (bounds expression).lo ≤ n.toNat ∧ n.toNat ≤ (bounds expression).hi at bound
      simpa [← shape.1,← shape.2,same] using bound
  | length bytes =>
    simp [interval,Option.bind_eq_some_iff,guard] at known
    obtain ⟨size,width,sizeTotal,low,high⟩ := known
    obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words size sizeTotal
    cases hb : bytes.eval env with
    | none => simp [Natural.eval,hb] at actual
    | some data =>
      have actualSize : data.size = value := by simpa [Natural.eval,hb] using actual
      have same : value = n.toNat := actualSize.symm.trans (ByteQuery.width_sound width hb hn)
      have bound := bounds_sound env.words size hn
      change (bounds size).lo ≤ n.toNat ∧ n.toNat ≤ (bounds size).hi at bound
      simpa [← low,← high,same] using bound
  | literal n =>
    simp [interval] at known
    have actual : n = value := by simpa [Natural.eval] using actual
    omega
  | add left right ih jh | sub left right ih jh =>
    cases ha : interval left with
    | none => simp [interval,ha] at known
    | some l =>
      cases hb : interval right with
      | none => simp [interval,ha,hb] at known
      | some r =>
        simp [interval,ha,hb] at known
        cases hl : left.eval env with
        | none => simp [Natural.eval,hl] at actual
        | some a =>
          cases hr : right.eval env with
          | none => simp [Natural.eval,hl,hr] at actual
          | some b =>
            have boundA := ih ha hl
            have boundB := jh hb hr
            simp [Natural.eval,hl,hr] at actual
            omega

private def extended (left : Natural) : Natural → Bool
  | .add a b => left == a || left == b
  | _ => false

private def clipped (right : Natural) : Natural → Bool
  | .sub a _ => a == right
  | _ => false

private def ranged (left right : Natural) : Bool :=
  (interval left).any fun l => (interval right).any fun r => l.2 ≤ r.1

def atMost (left right : Natural) : Bool :=
  left == right || left == .literal 0 || extended left right || clipped right left || ranged left right

theorem atMost_sound (env : Environment) (left right : Natural) {a b : Nat}
    (checked : atMost left right = true)
    (hl : left.eval env = some a) (hr : right.eval env = some b) : a ≤ b := by
  simp only [atMost,Bool.or_eq_true,beq_iff_eq,or_assoc] at checked
  rcases checked with same | zero | added | removed | bounded
  · rw [same] at hl
    have equal := Option.some.inj (hl.symm.trans hr)
    omega
  · rw [zero] at hl
    have equal : a = 0 := by simpa [Natural.eval] using hl.symm
    omega
  · cases right with
    | add first second =>
      simp only [extended,Bool.or_eq_true,beq_iff_eq] at added
      cases hf : first.eval env with
      | none => simp [Natural.eval,hf] at hr
      | some x =>
        cases hs : second.eval env with
        | none => simp [Natural.eval,hf,hs] at hr
        | some y =>
          have sum : x+y = b := by simpa [Natural.eval,hf,hs] using hr
          rcases added with rfl | rfl
          · have equal := Option.some.inj (hl.symm.trans hf)
            omega
          · have equal := Option.some.inj (hl.symm.trans hs)
            omega
    | word | length | literal | sub => simp [extended] at added
  · cases left with
    | sub first second =>
      have same : first = right := by simpa [clipped] using removed
      subst right
      cases hs : second.eval env with
      | none => simp [Natural.eval,hr,hs] at hl
      | some x =>
        have difference : b-x = a := by simpa [Natural.eval,hr,hs] using hl
        omega
    | word | length | literal | add => simp [clipped] at removed
  · cases leftInterval : interval left with
    | none => simp [ranged,leftInterval] at bounded
    | some l =>
      cases rightInterval : interval right with
      | none => simp [ranged,leftInterval,rightInterval] at bounded
      | some r =>
        have separation : l.2 ≤ r.1 := by simpa [ranged,leftInterval,rightInterval] using bounded
        have leftBound := interval_sound env left leftInterval hl
        have rightBound := interval_sound env right rightInterval hr
        omega

def aligned : Natural → Bool
  | .word value => ByteQuery.multiple32 value
  | .length value => ByteQuery.wordSized value
  | .literal n => n%32 == 0
  | .add left right | .sub left right => aligned left && aligned right

theorem aligned_sound (env : Environment) (input : Natural) {value : Nat}
    (checked : aligned input = true) (actual : input.eval env = some value) : value%32 = 0 := by
  induction input generalizing value with
  | word expression =>
    cases h : expression.eval env.words with
    | none => simp [Natural.eval,h] at actual
    | some n =>
      have same : value = n.toNat := by simpa [Natural.eval,h] using actual.symm
      rw [same]
      exact ByteQuery.multiple32_sound checked h
  | length bytes =>
    cases h : bytes.eval env with
    | none => simp [Natural.eval,h] at actual
    | some data =>
      have same : value = data.size := by simpa [Natural.eval,h] using actual.symm
      rw [same]
      exact ByteQuery.wordSized_sound bytes checked h
  | literal n =>
    have same : value = n := by simpa [Natural.eval] using actual.symm
    simpa [aligned,same] using checked
  | add left right ih jh | sub left right ih jh =>
    simp only [aligned,Bool.and_eq_true] at checked
    cases hl : left.eval env with
    | none => simp [Natural.eval,hl] at actual
    | some a =>
      cases hr : right.eval env with
      | none => simp [Natural.eval,hl,hr] at actual
      | some b =>
        have first := ih checked.1 hl
        have second := jh checked.2 hr
        simp [Natural.eval,hl,hr] at actual
        omega

def normalizeTest : Test → Test
  | .equal left right => .equal (term left) (term right)
  | .atMost left right => .atMost (term left) (term right)
  | .wordAligned size => .wordAligned (term size)
  | .separate a b c d => .separate (term a) (term b) (term c) (term d)

def knownTrue : Test → Bool
  | .equal left right => total left && total right && atMost left right && atMost right left
  | .atMost left right => total left && total right && atMost left right
  | .wordAligned size => total size && aligned size
  | .separate a b c d => total a && total b && total c && total d && (atMost b c || atMost d a)

theorem normalizeTest_eval (env : Environment) (input : Test) :
    (normalizeTest input).eval env = input.eval env := by
  cases input <;> simp only [normalizeTest,Test.eval,term_eval]

theorem knownTrue_sound (env : Environment) (input : Test) (checked : knownTrue input = true) :
    input.eval env = true := by
  cases input with
  | equal left right =>
    simp only [knownTrue,Bool.and_eq_true] at checked
    obtain ⟨a,ha⟩ := total_sound env left checked.1.1.1
    obtain ⟨b,hb⟩ := total_sound env right checked.1.1.2
    have le := atMost_sound env left right checked.1.2 ha hb
    have ge := atMost_sound env right left checked.2 hb ha
    have same : a = b := by omega
    simp [Test.eval,ha,hb,same]
  | atMost left right =>
    simp only [knownTrue,Bool.and_eq_true] at checked
    obtain ⟨a,ha⟩ := total_sound env left checked.1.1
    obtain ⟨b,hb⟩ := total_sound env right checked.1.2
    have le := atMost_sound env left right checked.2 ha hb
    simp [Test.eval,ha,hb,le]
  | wordAligned size =>
    simp only [knownTrue,Bool.and_eq_true] at checked
    obtain ⟨n,hn⟩ := total_sound env size checked.1
    have align := aligned_sound env size checked.2 hn
    simp [Test.eval,hn,align]
  | separate a b c d =>
    simp only [knownTrue,Bool.and_eq_true,Bool.or_eq_true] at checked
    obtain ⟨p,hp⟩ := total_sound env a checked.1.1.1.1
    obtain ⟨endP,hEndP⟩ := total_sound env b checked.1.1.1.2
    obtain ⟨q,hq⟩ := total_sound env c checked.1.1.2
    obtain ⟨endQ,hEndQ⟩ := total_sound env d checked.1.2
    have apart : endP ≤ q ∨ endQ ≤ p := by
      rcases checked.2 with left | right
      · exact Or.inl (atMost_sound env b c left hEndP hq)
      · exact Or.inr (atMost_sound env d a right hEndQ hp)
    simpa [Test.eval,hp,hEndP,hq,hEndQ] using apart

/-- Normalize only to prove that a test is statically true. Retained tests
    keep their original word operands: the renderer may already have named
    each entire operand at its producing checkpoint. Splitting such a word
    into new arithmetic subterms could bypass that name and print an inlined
    SLOAD again after a later write. Unproved bounds and failing operands
    remain, with their original expression and byte-value boundaries. -/
def simplify (tests : List Test) : List Test :=
  tests.filter (fun test => !knownTrue (normalizeTest test))

/-- The simplified visible guard and the complete checker have exactly the
    same truth value for every environment, including failed source reads. -/
theorem simplify_eval (env : Environment) (tests : List Test) :
    (simplify tests).all (Test.eval env) = tests.all (Test.eval env) := by
  induction tests with
  | nil => rfl
  | cons test rest ih =>
    by_cases proved : knownTrue (normalizeTest test) = true
    · have truth := knownTrue_sound env (normalizeTest test) proved
      rw [normalizeTest_eval] at truth
      simpa [simplify,proved,truth] using ih
    · have false_ : knownTrue (normalizeTest test) = false := Bool.eq_false_iff.mpr proved
      simpa [simplify,false_] using congrArg (fun value => test.eval env && value) ih

end Decompiler.Reading.ByteLiftGuards
