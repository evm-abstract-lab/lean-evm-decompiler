import Decompiler.Reading.ByteLift
import Decompiler.Memory.ByteContext
import Decompiler.Reading.NaturalFacts
import Decompiler.Reading.LayoutArithmetic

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
  left == right || left == .literal 0 || extended left right || clipped right left || ranged left right ||
    NaturalFacts.atMost left right

theorem atMost_sound (env : Environment) (left right : Natural) {a b : Nat}
    (checked : atMost left right = true)
    (hl : left.eval env = some a) (hr : right.eval env = some b) : a ≤ b := by
  simp only [atMost,Bool.or_eq_true,beq_iff_eq,or_assoc] at checked
  rcases checked with same | zero | added | removed | bounded | linear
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
  · exact NaturalFacts.atMost_sound env left right linear hl hr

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

/-- Path facts belong to this exact sampled expression. They authorize a
    natural-arithmetic view only where the corresponding word operation is
    proved not to wrap; accepting a layout hypothesis never changes EVM ADD. -/
def wordCore (facts : List Fact) : Expr → Natural
  | .lit n => .literal n.toNat
  | e@(.binary 1 left right) =>
      if (boundsWith facts left).hi+(boundsWith facts right).hi < UInt256.size then
        add (wordCore facts left) (wordCore facts right)
      else .word e
  | e@(.binary 3 left right) =>
      let a := wordCore facts left
      let b := wordCore facts right
      if (boundsWith facts right).hi ≤ (boundsWith facts left).lo || atMost b a then
        sub a b
      else .word e
  | e => .word e

theorem wordCore_eval (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (expression : Expr) :
    (wordCore facts expression).eval env = (Natural.word expression).eval env := by
  fun_induction wordCore facts expression with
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
        have boundA := (boundsWith_sound env.words facts left valid hl).2
        have boundB := (boundsWith_sound env.words facts right valid hr).2
        have noWrap : a.toNat+b.toNat < UInt256.size := by omega
        simp only [Expr.eval,Word.binary,hl,hr]
        change some (a.toNat+b.toNat) = some ((a.toNat+b.toNat)%UInt256.size)
        rw [Nat.mod_eq_of_lt noWrap]
  | case3 => rfl
  | case4 left right aTerm bTerm fits ih jh =>
    dsimp only [aTerm,bTerm] at fits ⊢
    rw [sub_eval]
    simp only [Natural.eval,ih,jh]
    cases hl : left.eval env.words with
    | none => simp [Expr.eval,hl]
    | some a =>
      cases hr : right.eval env.words with
      | none => simp [Expr.eval,hl,hr]
      | some b =>
        have boundA := (boundsWith_sound env.words facts left valid hl).1
        have boundB := (boundsWith_sound env.words facts right valid hr).2
        have ordered : b.toNat ≤ a.toNat := by
          simp only [Bool.or_eq_true,decide_eq_true_eq] at fits
          rcases fits with ranged | structural
          · omega
          · exact atMost_sound env _ _ structural
              (by simp [jh,Natural.eval,hr])
              (by simp [ih,Natural.eval,hl])
        simp only [Expr.eval,Word.binary,hl,hr]
        change some (a.toNat-b.toNat) = some ((a.val-b.val).val)
        rw [Fin.sub_val_of_le (by exact ordered)]
        rfl
  | case5 => rfl
  | case6 => rfl

/-- Conditional word identities and path bounds feed the same arithmetic
    normalization used by later layout tests. This is analysis only: retained
    tests keep their original captured spelling. -/
def wordUnder (facts : List Fact) (expression : Expr) : Natural :=
  let normal := LayoutArithmetic.normalize facts expression
  let range := boundsWith facts normal
  if ByteQuery.scalarTotal normal && range.lo == range.hi then .literal range.lo
  else wordCore facts normal

theorem wordUnder_eval (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (expression : Expr) :
    (wordUnder facts expression).eval env = (Natural.word expression).eval env := by
  unfold wordUnder
  dsimp only
  split
  · rename_i checked
    simp only [Bool.and_eq_true,beq_iff_eq] at checked
    obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words _ checked.1
    have bound := boundsWith_sound env.words facts _ valid hn
    have actual := hn
    rw [LayoutArithmetic.normalize_eval env.words facts valid expression] at actual
    have same : (boundsWith facts (LayoutArithmetic.normalize facts expression)).lo = n.toNat := by
      have lower := bound.1
      have upper := bound.2
      omega
    simp [Natural.eval,actual,same]
  · rw [wordCore_eval env facts valid]
    simp only [Natural.eval,LayoutArithmetic.normalize_eval env.words facts valid]

def termUnder (facts : List Fact) : Natural → Natural
  | .word value => wordUnder facts value
  | .length value =>
      if ByteQuery.total value then
        match ByteQuery.width value with
        | some size => if ByteQuery.scalarTotal size then wordUnder facts size else .length value
        | none => .length value
      else .length value
  | .literal n => .literal n
  | .add left right => add (termUnder facts left) (termUnder facts right)
  | .sub left right => sub (termUnder facts left) (termUnder facts right)

theorem termUnder_eval (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (input : Natural) :
    (termUnder facts input).eval env = input.eval env := by
  induction input with
  | word value => exact wordUnder_eval env facts valid value
  | literal => rfl
  | length value =>
    unfold termUnder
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
          rw [wordUnder_eval env facts valid]
          simp [Natural.eval,bytesEval,hn,ByteQuery.width_sound known bytesEval hn]
        · rfl
    · rfl
  | add left right ih jh =>
    rw [termUnder,add_eval]
    simp only [Natural.eval,ih,jh]
  | sub left right ih jh =>
    rw [termUnder,sub_eval]
    simp only [Natural.eval,ih,jh]

def normalizeUnder (facts : List Fact) : Test → Test
  | .equal left right => .equal (termUnder facts left) (termUnder facts right)
  | .atMost left right => .atMost (termUnder facts left) (termUnder facts right)
  | .wordAligned size => .wordAligned (termUnder facts size)
  | .separate a b c d => .separate (termUnder facts a) (termUnder facts b)
      (termUnder facts c) (termUnder facts d)

theorem normalizeUnder_eval (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (input : Test) :
    (normalizeUnder facts input).eval env = input.eval env := by
  cases input <;> simp only [normalizeUnder,Test.eval,termUnder_eval env facts valid]

/-- A checked natural inequality can constrain its exact word atom. This
    communicates a layout condition such as `2*r + c ≤ M` back to arithmetic
    reasoning inside that alternative, without pretending the condition held
    on the original CFG edge. The coefficient is counted from actual syntax. -/
def upperFact : Test → Option Fact
  | .atMost left (.literal bound) =>
    let form := NaturalFacts.collect left
    match form.atoms with
    | .word expression :: rest =>
        if rest.all (· == .word expression) && form.offset ≤ bound then
          some (expression,⟨0,(bound-form.offset)/(rest.length+1)⟩)
        else none
    | _ => none
  | _ => none

theorem upperFact_sound (env : Environment) (test : Test) (fact : Fact)
    (found : upperFact test = some fact) (holds : test.eval env = true) :
    FactsHold env.words [fact] := by
  cases test with
  | equal | wordAligned | separate => simp [upperFact] at found
  | atMost left right =>
    cases right with
    | word | length | add | sub => simp [upperFact] at found
    | literal bound =>
      cases atoms : (NaturalFacts.collect left).atoms with
      | nil => simp [upperFact,atoms] at found
      | cons first rest =>
        cases first with
        | length | literal | add | sub => simp [upperFact,atoms] at found
        | word expression =>
          simp only [upperFact,atoms] at found
          split at found
          · rename_i checked
            have factEq := Option.some.inj found
            subst fact
            simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
            intro e range member value evaluated
            have shape : e = expression ∧ range =
                (⟨0,(bound-(NaturalFacts.collect left).offset)/(rest.length+1)⟩ : MemoryRange.Range) := by
              simpa only [List.mem_singleton,Prod.mk.injEq] using member
            rcases shape with ⟨same,rfl⟩
            subst e
            cases actual : left.eval env with
            | none => simp [Test.eval,actual] at holds
            | some n =>
              have limit : n ≤ bound := by simpa [Test.eval,Natural.eval,actual] using holds
              have form := NaturalFacts.collect_eval env left actual
              have repeated := NaturalFacts.repeated_sum env (.word expression)
                (.word expression :: rest) (by simp [checked.1])
              simp only [NaturalFacts.Sum.eval,atoms] at form
              rw [repeated] at form
              simp [NaturalFacts.atomValue,Natural.eval,evaluated] at form
              refine ⟨Nat.zero_le _,?_⟩
              apply (Nat.le_div_iff_mul_le (by omega : 0 < rest.length+1)).mpr
              rw [Nat.mul_comm]
              omega
          · contradiction

def hypothesisRanges (facts : List Fact) (assumptions : List Test) : List Fact :=
  (assumptions.filterMap (fun test => upperFact (normalizeUnder facts test))) ++ facts

theorem hypothesisRanges_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (assumptions : List Test)
    (hold : assumptions.all (Test.eval env) = true) :
    FactsHold env.words (hypothesisRanges facts assumptions) := by
  intro e range member value evaluated
  simp only [hypothesisRanges,List.mem_append] at member
  rcases member with derived | previous
  · obtain ⟨test,inTests,found⟩ := List.mem_filterMap.mp derived
    have truth := List.all_eq_true.mp hold test inTests
    rw [← normalizeUnder_eval env facts valid test] at truth
    exact upperFact_sound env _ _ found truth e range (by simp) value evaluated
  · exact valid e range previous value evaluated

/-- A stronger earlier end bound discharges a weaker later end bound even
    when the two were assembled by different queries. Additive cancellation
    is checked by NaturalFacts, including repeated occurrences of one atom. -/
def entails (previous next : Test) : Bool :=
  previous == next || match previous,next with
    | .atMost a b,.atMost c d => total c && total d && atMost c a && atMost b d
    | _,_ => false

theorem entails_sound (env : Environment) (previous next : Test)
    (hold : previous.eval env = true) (checked : entails previous next = true) :
    next.eval env = true := by
  simp only [entails,Bool.or_eq_true,beq_iff_eq] at checked
  rcases checked with same | derived
  · simpa [← same] using hold
  · cases previous <;> cases next <;> try contradiction
    rename_i a b c d
    simp only [Bool.and_eq_true] at derived
    obtain ⟨x,hx⟩ := total_sound env c derived.1.1.1
    obtain ⟨y,hy⟩ := total_sound env d derived.1.1.2
    cases ha : a.eval env with
    | none => simp [Test.eval,ha] at hold
    | some p =>
      cases hb : b.eval env with
      | none => simp [Test.eval,ha,hb] at hold
      | some q =>
        have ordered : p ≤ q := by simpa [Test.eval,ha,hb] using hold
        have left := atMost_sound env c a derived.1.2 hx ha
        have right := atMost_sound env b d derived.2 hb hy
        have result : x ≤ y := by omega
        simp [Test.eval,hx,hy,result]

/-- Contextual natural intervals use the same path/resource bounds as word
    analysis. The unbounded natural sum is not an EVM ADD: only the word
    atoms are evaluated modulo 2^256. Missing byte widths stay unknown. -/
def intervalWith (facts : List Fact) : Natural → Option (Nat × Nat)
  | .word value => some ((boundsWith facts value).lo,(boundsWith facts value).hi)
  | .length value => do
      let size ← ByteQuery.width value
      guard (ByteQuery.scalarTotal size)
      return ((boundsWith facts size).lo,(boundsWith facts size).hi)
  | .literal n => some (n,n)
  | .add left right => do
      let a ← intervalWith facts left
      let b ← intervalWith facts right
      return (a.1+b.1,a.2+b.2)
  | .sub left right => do
      let a ← intervalWith facts left
      let b ← intervalWith facts right
      return (a.1-b.2,a.2-b.1)

theorem intervalWith_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (input : Natural) {lo hi value : Nat}
    (known : intervalWith facts input = some (lo,hi))
    (actual : input.eval env = some value) : lo ≤ value ∧ value ≤ hi := by
  induction input generalizing lo hi value with
  | word expression =>
    cases h : expression.eval env.words with
    | none => simp [Natural.eval,h] at actual
    | some n =>
      have same : value = n.toNat := by simpa [Natural.eval,h] using actual.symm
      have shape : (boundsWith facts expression).lo = lo ∧
          (boundsWith facts expression).hi = hi := by simpa [intervalWith] using known
      have bound := boundsWith_sound env.words facts expression valid h
      change (boundsWith facts expression).lo ≤ n.toNat ∧
        n.toNat ≤ (boundsWith facts expression).hi at bound
      simpa [← shape.1,← shape.2,same] using bound
  | length bytes =>
    simp [intervalWith,Option.bind_eq_some_iff,guard] at known
    obtain ⟨size,width,sizeTotal,low,high⟩ := known
    obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words size sizeTotal
    cases hb : bytes.eval env with
    | none => simp [Natural.eval,hb] at actual
    | some data =>
      have actualSize : data.size = value := by simpa [Natural.eval,hb] using actual
      have same : value = n.toNat := actualSize.symm.trans (ByteQuery.width_sound width hb hn)
      have bound := boundsWith_sound env.words facts size valid hn
      change (boundsWith facts size).lo ≤ n.toNat ∧ n.toNat ≤ (boundsWith facts size).hi at bound
      simpa [← low,← high,same] using bound
  | literal n =>
    simp [intervalWith] at known
    have actual : n = value := by simpa [Natural.eval] using actual
    omega
  | add left right ih jh | sub left right ih jh =>
    cases ha : intervalWith facts left with
    | none => simp [intervalWith,ha] at known
    | some l =>
      cases hb : intervalWith facts right with
      | none => simp [intervalWith,ha,hb] at known
      | some r =>
        simp [intervalWith,ha,hb] at known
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

def rangedWith (facts : List Fact) (left right : Natural) : Bool :=
  (intervalWith facts left).any fun l => (intervalWith facts right).any fun r => l.2 ≤ r.1

theorem rangedWith_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (left right : Natural) {a b : Nat}
    (checked : rangedWith facts left right = true)
    (hl : left.eval env = some a) (hr : right.eval env = some b) : a ≤ b := by
  cases first : intervalWith facts left with
  | none => simp [rangedWith,first] at checked
  | some l =>
    cases second : intervalWith facts right with
    | none => simp [rangedWith,first,second] at checked
    | some r =>
      have separated : l.2 ≤ r.1 := by simpa [rangedWith,first,second] using checked
      have lower := intervalWith_sound env facts valid left first hl
      have upper := intervalWith_sound env facts valid right second hr
      omega

/-- Residual additive terms retain lower bounds from the exact path. This
    proves, for example, `d ≤ d+r-32` from `r ≥ 32` after common terms cancel. -/
def lower (facts : List Fact) : Natural → Nat
  | .word expression => if ByteQuery.scalarTotal expression then (boundsWith facts expression).lo else 0
  | _ => 0

theorem lower_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (term : Natural) :
    lower facts term ≤ NaturalFacts.atomValue env term := by
  cases term with
  | word expression =>
    change (if ByteQuery.scalarTotal expression then (boundsWith facts expression).lo else 0) ≤ _
    split
    · rename_i checked
      obtain ⟨value,evaluated⟩ := ByteQuery.scalarTotal_sound env.words expression checked
      have bound := (boundsWith_sound env.words facts expression valid evaluated).1
      simpa [NaturalFacts.atomValue,Natural.eval,evaluated] using bound
    · exact Nat.zero_le _
  | length | literal | add | sub => exact Nat.zero_le _

def atMostWith (facts : List Fact) (left right : Natural) : Bool :=
  atMost left right || NaturalFacts.atMostLower (lower facts) left right || rangedWith facts left right

theorem atMostWith_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (left right : Natural) {a b : Nat}
    (checked : atMostWith facts left right = true)
    (hl : left.eval env = some a) (hr : right.eval env = some b) : a ≤ b := by
  simp only [atMostWith,Bool.or_eq_true,or_assoc] at checked
  rcases checked with plain | contextual | intervals
  · exact atMost_sound env left right plain hl hr
  · exact NaturalFacts.atMostLower_sound env (lower facts) (lower_sound env facts valid)
      left right contextual hl hr
  · exact rangedWith_sound env facts valid left right intervals hl hr

/-- Bit-mask path facts retain word alignment even when rounding has already
    simplified to the original length. This is information exchange between
    arithmetic normalization and the placement checker, not a new guard. -/
def alignedWith (facts : List Fact) : Natural → Bool
  | .word expression => ByteQuery.multiple32 expression || LayoutArithmetic.alignedKnown facts expression
  | .length value => ByteQuery.wordSized value
  | .literal n => n%32 == 0
  | .add left right | .sub left right => alignedWith facts left && alignedWith facts right

theorem alignedWith_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (input : Natural) {value : Nat}
    (checked : alignedWith facts input = true) (actual : input.eval env = some value) :
    value%32 = 0 := by
  induction input generalizing value with
  | word expression =>
    cases evaluated : expression.eval env.words with
    | none => simp [Natural.eval,evaluated] at actual
    | some word =>
      have same : value = word.toNat := by simpa [Natural.eval,evaluated] using actual.symm
      rw [same]
      simp only [alignedWith,Bool.or_eq_true] at checked
      rcases checked with structural | contextual
      · exact ByteQuery.multiple32_sound structural evaluated
      · exact LayoutArithmetic.alignedKnown_sound env.words facts valid expression evaluated contextual
  | length bytes => exact aligned_sound env (.length bytes) checked actual
  | literal n => exact aligned_sound env (.literal n) checked actual
  | add left right ih jh | sub left right ih jh =>
    simp only [alignedWith,Bool.and_eq_true] at checked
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

def knownTrueWith (facts : List Fact) : Test → Bool
  | .equal left right => total left && total right && atMostWith facts left right && atMostWith facts right left
  | .atMost left right => total left && total right && atMostWith facts left right
  | .wordAligned size => total size && alignedWith facts size
  | .separate a b c d => total a && total b && total c && total d &&
      (atMostWith facts b c || atMostWith facts d a)

theorem knownTrueWith_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (input : Test) (checked : knownTrueWith facts input = true) :
    input.eval env = true := by
  cases input with
  | equal left right =>
    simp only [knownTrueWith,Bool.and_eq_true] at checked
    obtain ⟨a,ha⟩ := total_sound env left checked.1.1.1
    obtain ⟨b,hb⟩ := total_sound env right checked.1.1.2
    have le := atMostWith_sound env facts valid left right checked.1.2 ha hb
    have ge := atMostWith_sound env facts valid right left checked.2 hb ha
    have same : a = b := by omega
    simp [Test.eval,ha,hb,same]
  | atMost left right =>
    simp only [knownTrueWith,Bool.and_eq_true] at checked
    obtain ⟨a,ha⟩ := total_sound env left checked.1.1
    obtain ⟨b,hb⟩ := total_sound env right checked.1.2
    have le := atMostWith_sound env facts valid left right checked.2 ha hb
    simp [Test.eval,ha,hb,le]
  | wordAligned size =>
    simp only [knownTrueWith,Bool.and_eq_true] at checked
    obtain ⟨n,hn⟩ := total_sound env size checked.1
    have align := alignedWith_sound env facts valid size checked.2 hn
    simp [Test.eval,hn,align]
  | separate a b c d =>
    simp only [knownTrueWith,Bool.and_eq_true,Bool.or_eq_true] at checked
    obtain ⟨p,hp⟩ := total_sound env a checked.1.1.1.1
    obtain ⟨endP,hEndP⟩ := total_sound env b checked.1.1.1.2
    obtain ⟨q,hq⟩ := total_sound env c checked.1.1.2
    obtain ⟨endQ,hEndQ⟩ := total_sound env d checked.1.2
    have apart : endP ≤ q ∨ endQ ≤ p := by
      rcases checked.2 with left | right
      · exact Or.inl (atMostWith_sound env facts valid b c left hEndP hq)
      · exact Or.inr (atMostWith_sound env facts valid d a right hEndQ hp)
    simpa [Test.eval,hp,hEndP,hq,hEndQ] using apart

/-- Existing branch/layout hypotheses may discharge a later query. This is
    contextual entailment, never an extra source require. A retained test is
    kept at its original captured operand boundaries for safe formatting. -/
def implied (facts : List Fact) (assumptions : List Test) (test : Test) : Bool :=
  let facts := hypothesisRanges facts assumptions
  let normal := normalizeUnder facts test
  -- A semantic rewrite can change the spelling of a precisely bounded atom.
  -- Check that original atom before normalizing it, as well as the new form;
  -- an equivalent expression must not throw away an available resource fact.
  knownTrueWith facts test || knownTrueWith facts normal ||
    assumptions.any (fun old => entails (normalizeUnder facts old) normal)

theorem implied_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (assumptions : List Test)
    (hold : assumptions.all (Test.eval env) = true) (test : Test)
    (checked : implied facts assumptions test = true) : test.eval env = true := by
  have derived := hypothesisRanges_sound env facts valid assumptions hold
  simp only [implied,Bool.or_eq_true,or_assoc] at checked
  rcases checked with original | static | earlier
  · exact knownTrueWith_sound env _ derived test original
  · rw [← normalizeUnder_eval env _ derived test]
    exact knownTrueWith_sound env _ derived _ static
  · obtain ⟨old,member,same⟩ := List.any_eq_true.mp earlier
    have previous := List.all_eq_true.mp hold old member
    rw [← normalizeUnder_eval env _ derived old] at previous
    have result := entails_sound env _ _ previous same
    simpa only [normalizeUnder_eval env _ derived] using result

/-- Precision-only candidate rejection. The returned guard is still checked
    in full at runtime; rejecting a shape merely keeps its exact fallback. -/
def refuted (facts : List Fact) (assumptions : List Test) : Test → Bool
  | .atMost left right => implied facts assumptions (.atMost (.add right (.literal 1)) left)
  | .equal left right =>
      implied facts assumptions (.atMost (.add left (.literal 1)) right) ||
      implied facts assumptions (.atMost (.add right (.literal 1)) left)
  | .wordAligned _ | .separate .. => false

/-- Sequential conjunction reduction shares earlier checks with later ones.
    Only proved implications disappear; a limit or unknown relationship
    simply leaves the test visible. -/
def simplifyUnder (facts : List Fact) (assumptions : List Test) : List Test → List Test
  | [] => []
  | test :: rest =>
      if implied facts assumptions test then simplifyUnder facts assumptions rest
      else test :: simplifyUnder facts (test :: assumptions) rest

theorem simplifyUnder_eval (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (assumptions : List Test)
    (hold : assumptions.all (Test.eval env) = true) (tests : List Test) :
    (simplifyUnder facts assumptions tests).all (Test.eval env) = tests.all (Test.eval env) := by
  induction tests generalizing assumptions with
  | nil => rfl
  | cons test rest ih =>
    by_cases proved : implied facts assumptions test = true
    · have truth := implied_sound env facts valid assumptions hold test proved
      simpa [simplifyUnder,proved,truth] using ih assumptions hold
    · have false_ : implied facts assumptions test = false := Bool.eq_false_iff.mpr proved
      by_cases truth : test.eval env = true
      · have next : (test :: assumptions).all (Test.eval env) = true := by simp [truth,hold]
        simpa [simplifyUnder,false_,truth] using ih (test :: assumptions) next
      · have testFalse : test.eval env = false := Bool.eq_false_iff.mpr truth
        simp [simplifyUnder,false_,testFalse]

end Decompiler.Reading.ByteLiftGuards
