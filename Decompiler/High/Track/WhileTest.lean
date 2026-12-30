import Decompiler.High.Simplify.Counter
import Decompiler.High.Simplify.Hidden
import Decompiler.High.Track.WhileInline

/-!
Execute one counter-loop test on the two real continuation stacks. The
original branch exits on true. The while condition has the opposite
polarity and drops any local read by the test before entering the body.
-/
namespace Decompiler.High.Track.WhileTest
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before beginBoth)

variable {d d' : Document} {s : State} {x y xs : Locals} {a b : List Kont}
  {w v : Scalar} {p : Counter}

private def testFrame (p : Counter) (b : List Kont) :=
  Kont.choose p.iteration (.exitLoop (.literal .unit)) :: .boundary (.repeatBody p.iterationBody) :: b

private def branch (index : Nat) (test body : Expr) : Expr :=
  .branch test (.exitLoop (.var index)) body

private theorem now {c : Control} {m : Machine} (live : s.isDone = false)
    (step : transition d (machine s x a c) = some (m,[])) :
    Silent d (machine s x a c) m := .one ((step_live live).trans step)

/-- A completed test leaves its private scope in the while condition. -/
private theorem restore (xs : Locals) (live : s.isDone = false) :
    Silent d (machine s (xs++x) (popMany xs a) (.values [v]))
      (machine s x a (.values [v])) := by
  induction xs with
  | nil => exact ⟨0,.nil _⟩
  | cons _ _ ih => exact (now live rfl).then ih

/-- In the original loop a break transfers control through the same
    lexical pops and then skips the temporary's binding. -/
private theorem unwind (xs : Locals) (live : s.isDone = false) :
    Silent d (machine s (xs++x) (popMany xs a) (.transfer (some [w])))
      (machine s x a (.transfer (some [w]))) := by
  induction xs with
  | nil => exact ⟨0,.nil _⟩
  | cons _ _ ih => exact (now live rfl).then ih

private theorem readIndex {i : Nat} (live : s.isDone = false) (read : x.lookup i = some w) :
    Silent d (machine s x a (.eval (.var i))) (machine s x a (.values [w])) := by
  apply now live
  change (do let val ← x.lookup i
             some (machine s x a (.values [val]),[])) = _
  rw [read]; rfl

private theorem exitIndex {body : Expr} (live : s.isDone = false)
    (hit : (xs++(p.index,w)::x).lookup p.index = some w) :
    Silent d (machine s (xs++(p.index,w)::x)
      (.choose (.exitLoop (.var p.index)) body :: popMany xs (p.frame p.original a))
      (.values [.boolean true]))
      (machine s ((p.index,w)::x) a (.values [w])) := by
  apply Silent.then (now live rfl)
  apply Silent.then (now live rfl)
  apply Silent.then (readIndex live hit)
  apply Silent.then (now live rfl)
  apply Silent.then (unwind xs live)
  exact (now live rfl).then (now live rfl)

private theorem exitUnit (p : Counter) (live : s.isDone = false) :
    Silent d (machine s y (testFrame p b) (.values [.boolean false]))
      (machine s y b (.values [.unit])) := by
  apply Silent.then (now live rfl)
  apply Silent.then (now live rfl)
  apply Silent.then (now live rfl)
  exact (now live rfl).then (now live rfl)

private theorem enter (p : Counter) (live : s.isDone = false) :
    Silent d (machine s y (testFrame p b) (.values [.boolean true]))
      (machine s y (p.advanceFrame b) (.eval (p.charged.getD p.body))) :=
  (now live rfl).then (now live rfl)

private theorem finishGate (p : Counter) (plain : p.charged = none) (xs : Locals) (live : s.isDone = false)
    (complete : Completion {} p.scope xs [])
    (hit : (xs++(p.index,w)::x).lookup p.index = some w) (bit : Bool) :
    Pair d d' (p.After x y a b w)
      (machine s (xs++(p.index,w)::x)
        (.choose (.exitLoop (.var p.index)) p.body :: popMany xs (p.frame p.original a))
        (.values [.boolean bit]))
      (machine s ((p.index,w)::y) (testFrame p b) (.values [.boolean (Condition.sense true bit)])) := by
  cases bit with
  | true =>
    apply before (exitIndex (body := p.body) live hit) (exitUnit p live)
    exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.success .stop⟩
  | false =>
    have first := enter (d := d') (y := (p.index,w)::y) (b := b) p live
    rw [plain,Option.getD_none] at first
    apply before (now live rfl) first
    exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.success (.enter complete)⟩

private theorem decideGate (p : Counter) (plain : p.charged = none) (c : Condition.Comparison true) (xs : Locals)
    (live : s.isDone = false)
    (eq : Scope.agree {} (xs++(p.index,w)::x) (xs++(p.index,w)::y))
    (complete : Completion {} p.scope xs [])
    (hit : (xs++(p.index,w)::x).lookup p.index = some w) :
    Pair d d' (p.After x y a b w)
      (machine s (xs++(p.index,w)::x) (popMany xs (p.frame p.original a))
        (.eval (branch p.index c.original p.body)))
      (machine s (xs++(p.index,w)::y) (popMany xs (testFrame p b)) (.eval c.changed)) := by
  apply before (now live rfl) ⟨0,.nil _⟩
  apply c.test live eq
  intro bit
  apply before ⟨0,.nil _⟩ (restore xs live)
  exact finishGate p plain xs live complete hit bit

private theorem checked (p : Counter)
    (start : ∀ {d d' : Document} {s : State} {x y : Locals} {a b : List Kont} {w : Scalar},
      s.isDone = false → Scope.agree {} ((p.index,w)::x) ((p.index,w)::y) →
      Pair d d' (p.After x y a b w)
        (machine s ((p.index,w)::x) (p.frame p.original a) (.eval p.header))
        (machine s ((p.index,w)::y) (testFrame p b) (.eval p.condition))) :
    p.Checked := by
  intro d d' s live x y eq a b w
  apply beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
  exact before (now live rfl) (now live rfl) (start live (Condition.push eq p.index w))

private def direct (index temp : Nat) (fees : List Fee) (c : Condition.Comparison true)
    (body : Expr) : Counter :=
  ⟨index,temp,.meter fees (branch index c.original body),.meter fees c.changed,body,{},none⟩

private theorem direct_checked (index temp : Nat) (fees : List Fee)
    (c : Condition.Comparison true) (body : Expr) :
    (direct index temp fees c body).Checked := by
  apply checked
  intro d d' s x y a b w live eq
  apply Repeat.priced live eq
  intro t active _
  exact decideGate (direct index temp fees c body) rfl c [] active eq (.same {})
    (by simp)

private def withRead (index temp n : Nat) (head gate : List Fee) (load : Expr)
    (c : Condition.Comparison true) (body : Expr) : Counter :=
  let wrap := fun e => Expr.meter head (.bind false [some n] load (.meter gate e))
  ⟨index,temp,wrap (branch index c.original body),wrap c.changed,body,Scope.hide n,none⟩

private theorem install {n : Nat} {e : Expr} (live : s.isDone = false) :
    Silent d (machine s x (.bind [some n] e::a) (.values [v]))
      (machine s ((n,v)::x) (.pop 1::a) (.eval e)) := by
  apply now live
  rw [Simplify.bindStep]
  cases v <;> rfl

/-- Both machines perform the read before evaluating the gate. The read
    may fail, as may any one of the three original groups of prices. -/
private theorem read_checked (index temp n : Nat) (head gate : List Fee) (load : Expr)
    (c : Condition.Comparison true) (body : Expr) (fresh : index ≠ n)
    (valid : Repeat.Evaluates load 1) :
    (withRead index temp n head gate load c body).Checked := by
  apply checked
  intro d d' s x y a b w live eq
  apply Repeat.priced live eq
  intro t active _
  apply before (now active rfl) (now active rfl)
  apply valid.run active eq
  intro z vs ready _ _ len
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
  apply before (install ready) (install ready)
  have both := Condition.push eq n v
  apply Repeat.priced ready both
  intro u running _
  exact decideGate (withRead index temp n head gate load c body) rfl c [(n,v)] running both
    (.frame (Extension.hide n v)) (by
      simp [withRead,List.lookup,beq_eq_false_iff_ne.mpr fresh])

private def inlinedRead (index temp n : Nat) (head fees gate : List Fee) (value : Expr)
    (c : Condition.Comparison true) (body : Expr) : Counter :=
  {withRead index temp n head gate (.meter fees value) c body with
    condition := .meter head (.meter fees (.meter gate (Inline.insert n value c.changed).1))}

/-- Pay all three price lists in order. A stuck read can block the source
    before the gate. On success, the gate does not need the binding and
    preserves the bytes needed to re-evaluate the operand at its use. -/
private theorem inlined_checked (index temp n : Nat) (head fees gate : List Fee) (value : Expr)
    (c : Condition.Comparison true) (body : Expr) (fresh : index ≠ n)
    (allowed : admissible true 65536 value = true) (independent : gate.all (Choice.independent n) = true) :
    (inlinedRead index temp n head fees gate value c body).Checked := by
  apply checked
  intro d d' s x y a b w live eq
  let counter := inlinedRead index temp n head fees gate value c body
  change Scope.agree {} ((index,w)::x) ((index,w)::y) at eq
  apply Repeat.priced live eq
  intro t active _
  apply before (now active rfl) ⟨0,.nil _⟩
  apply Repeat.priced active eq
  intro u ready _
  let ks := Kont.bind [some n] (.meter gate (branch index c.original body)) ::
    counter.frame counter.original a
  have source := evaluateWith (d := d) true ((index,w)::x) ks ready value allowed
  rw [Choice.read_eq _ (fun i _ => Condition.locals eq i) value allowed] at source
  cases sampled : readTerm (image u true) ((index,w)::y) value with
  | none =>
    rw [sampled] at source
    obtain ⟨_,path,running,blocked⟩ := source
    exact before path ⟨0,.nil _⟩ (Outline.stuck running ready blocked)
  | some v =>
    rw [sampled] at source
    apply before (Silent.then source (install ready)) ⟨0,.nil _⟩
    have apart : Choice.Apart n ((n,v)::(index,w)::x) ((index,w)::y) := by
      intro i ne
      simp only [List.lookup,beq_eq_false_iff_ne.mpr ne]
      exact Condition.locals eq i
    apply (Choice.Prices.keep apart independent).run ready
    intro z running memory
    have still : readTerm (image z true) ((index,w)::y) value = some v := by
      simpa only [image,memory] using sampled
    apply before (now running rfl) ⟨0,.nil _⟩
    apply Inline.test c running eq allowed still
    intro bit
    exact finishGate counter rfl [(n,v)] running (.frame (Extension.hide n v)) (by
      simp [counter,inlinedRead,withRead,List.lookup,beq_eq_false_iff_ne.mpr fresh]) bit

/-- Positions of a redundant initial guard in the original loop body.
    Each group of prices still has its own physical instruction range. -/
structure Rechecked where
  read : List Fee
  test : List Fee
  inOperand : Bool

/-- The source has a private binding exactly when nested is true. For
    an inlined read, the target stores its prices between first and gate. -/
structure Site where
  first : List Fee
  nested : Bool
  gate : List Fee
  inlined : Option Inlined := none
  rechecked : Option Rechecked := none

structure Header (index temp : Nat) (e : Expr) where
  counter : Counter
  site : Site
  checked : counter.Checked
  index_eq : counter.index = index
  temp_eq : counter.temp = temp
  header_eq : counter.header = e
  untracked : counter.scope.tracks = false

/-- Compare only the recovered predicate and the index on the break.
    The body is carried directly from the original branch. Its own
    scope and assignment checks belong to the loop transformation. -/
def header? (index temp : Nat) : (e : Expr) → Option (Header index temp e)
  | .meter first (.branch test (.exitLoop (.var i)) body) => do
    let c ← Condition.comparison? true test
    if ok : i = index ∧ test = c.original then
      return ⟨direct index temp first c body,⟨first,false,[],none,none⟩,
        direct_checked index temp first c body,rfl,rfl,by rw [ok.1,ok.2]; rfl,rfl⟩
    else none
  | .meter first (.bind false [some n] load
        (.meter gate (.branch test (.exitLoop (.var i)) body))) => do
    let c ← Condition.comparison? true test
    if ok : i = index ∧ test = c.original ∧ index ≠ n then
      let value ← Repeat.recognize load 1
      match shape : load with
      | .meter fees term =>
        if safe : admissible true 65536 term = true ∧ gate.all (Choice.independent n) = true then
          if let [path] := (Inline.insert n term c.changed).2 then
            return ⟨inlinedRead index temp n first fees gate term c body,
              ⟨first,true,gate,some ⟨fees,path⟩,none⟩,
              inlined_checked index temp n first fees gate term c body ok.2.2 safe.1 safe.2,
              rfl,rfl,by rw [ok.1,ok.2.1,shape]; rfl,rfl⟩
      | _ => pure ()
      return ⟨withRead index temp n first gate load c body,⟨first,true,gate,none,none⟩,
        read_checked index temp n first gate load c body ok.2.2 value.down,
        rfl,rfl,by rw [ok.1,ok.2.1]; rfl,rfl⟩
    else none
  | _ => none

end Decompiler.High.Track.WhileTest
