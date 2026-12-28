import Decompiler.High.Track.ChoiceGuard

/-!
Expose the successful pair and the branch bit together. Both reads and
the decision are pure on a fixed image. Their first evaluation may
fail. The second one can only be omitted after an actual first success.
-/
namespace Decompiler.High.Track.Choice
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Outline (before stuck)
open private Decompiler.High.Track.Repeat.valuesLength
  Decompiler.High.Track.Repeat.valuesRetains from Decompiler.High.Track.RepeatValues

structure Outputs (limit : Nat) where
  left : Expr
  right : Expr
  valid : admissibleList true limit [left,right] = true

structure Pick (limit : Nat) where
  test : Expr
  yes : Outputs limit
  no : Outputs limit
  valid : admissible true limit test = true

variable {d d' : Document} {s t : State} {x y : Locals} {a b : List Kont}
    {R : Machine → Machine → Prop} {n k : Nat} {w z : Scalar} {flag : Bool}

def Outputs.items (o : Outputs n) := [o.left,o.right]
def Outputs.marked (o : Outputs n) (flag : Bool) :=
  [o.left,o.right,Expr.literal (.boolean flag)]
def Pick.out (p : Pick n) (flag : Bool) := if flag then p.yes else p.no

def Pick.arm (p : Pick n) (tag flag : Bool) (cost : List Nat) : Expr :=
  let o := p.out flag
  .meter (cost.map Fee.fixed) (.tuple (if tag then o.marked flag else o.items))

def Pick.body (p : Pick n) (tag : Bool) (yes no : List Nat) : Expr :=
  .branch p.test (p.arm tag true yes) (p.arm tag false no)

structure Found (p : Pick n) (s : State) (x : Locals) (flag : Bool) (w z : Scalar) : Prop where
  test : readTerm (image s true) x p.test = some (.boolean flag)
  pair : readTerms (image s true) x (p.out flag).items = some [w,z]

theorem Found.preserve {p : Pick n} (got : Found p s x flag w z) (mem : t.memory = s.memory)
    (eq : ∀ i < n, x.lookup i = y.lookup i) : Found p t y flag w z := by
  have same : image t true = image s true := by simp [image,mem]
  constructor
  · rw [same,← read_eq _ eq _ p.valid]; exact got.test
  · rw [same,← reads_eq _ eq (p.out flag).items (p.out flag).valid]; exact got.pair

private theorem evaluateTuple {es : List Expr} {vs : List Scalar}
    (ok : admissibleList true n es = true) (active : s.isDone = false)
    (hit : readTerms (image s true) x es = some vs) :
    Silent d (machine s x a (.eval (.tuple es))) (machine s x a (.values vs)) := by
  have start : d.step (machine s x a (.eval (.tuple es))) =
      some (machine s x a (.args .tuple [] es),[]) := by rw [step_live active]; rfl
  have path := evaluateList (d := d) true x a active .tuple [] es ok
  rw [hit] at path
  have finish : d.step (machine s x a (.args .tuple (vs.reverse ++ []) [])) =
      some (machine s x a (.values vs),[]) := by
    rw [step_live active,List.append_nil]
    simp only [transition,List.reverse_reverse]
    rfl
  exact (Silent.one start).then (Silent.then path (.one finish))

private theorem Outputs.tagged (o : Outputs n) (im : Option Scalar)
    (got : readTerms im x o.items = some [w,z]) (flag : Bool) :
    readTerms im x (o.marked flag) = some [w,z,.boolean flag] := by
  cases l : readTerm im x o.left <;> cases r : readTerm im x o.right <;>
    simp [items,readTerms,l,r] at got
  obtain ⟨rfl,rfl⟩ := got
  simp [marked,readTerms,readTerm,l,r]

private theorem Outputs.admitted (o : Outputs n) (flag : Bool) :
    admissibleList true n (o.marked flag) = true := by
  have valid := o.valid
  simpa [marked,admissibleList,admissible] using valid

private theorem Outputs.first (o : Outputs n) (bit : Bool)
    (active : s.isDone = false) (eq : Scope.agree {} x y)
    (next : ∀ w z, readTerms (image s true) x o.items = some [w,z] →
      Pair d d' R (machine s x a (.values [w,z])) (machine s y b (.values [w,z,.boolean bit]))) :
    Pair d d' R (machine s x a (.eval (.tuple o.items)))
      (machine s y b (.eval (.tuple (o.marked bit)))) := by
  cases result : readTerms (image s true) x o.items with
  | none =>
    have run := evaluateList (d := d) true x a active .tuple [] o.items o.valid
    rw [result] at run
    obtain ⟨_,path,ready,bad⟩ := run
    refine before ((Silent.one ?_).then path) ⟨0,.nil _⟩ (stuck ready active bad)
    rw [step_live active]; rfl
  | some vs =>
    have count : vs.length = 2 := Decompiler.High.Track.Repeat.valuesLength result
    have pair : ∃ u v, vs = [u,v] := ⟨_,_,List.eq_getElem_of_length_eq_two vs count⟩
    obtain ⟨u,v,rfl⟩ := pair
    have right := o.tagged _ result bit
    have known : ∀ i < n, x.lookup i = y.lookup i :=
      fun i _ => eq.present (Decompiler.High.Track.Repeat.valuesRetains i)
    rw [reads_eq _ known _ (o.admitted bit)] at right
    exact before (evaluateTuple o.valid active result) (evaluateTuple (o.admitted bit) active right)
      (next u v result)

private def frame (p : Pick n) (tag : Bool) (yes no : List Nat) : Kont :=
  .choose (p.arm tag true yes) (p.arm tag false no)

private theorem beginPick (p : Pick n) (tag : Bool) (yes no : List Nat) (active : s.isDone = false) :
    Silent d (machine s x a (.eval (p.body tag yes no)))
      (machine s x (frame p tag yes no::a) (.eval p.test)) := by
  apply Silent.one; rw [step_live active]; rfl

private theorem takeArm (p : Pick n) (tag : Bool) (yes no : List Nat) (active : s.isDone = false) :
    Silent d (machine s x (frame p tag yes no::a) (.values [.boolean flag]))
      (machine s x a (.eval (p.arm tag flag (if flag then yes else no)))) := by
  apply Silent.one; rw [step_live active]; cases flag <;> rfl

theorem Pick.first (p : Pick n) (yes no : List Nat) (active : s.isDone = false)
    (eq : Scope.agree {} x y)
    (next : ∀ {t : State} (bit : Bool) (w z : Scalar), t.isDone = false → Found p t x bit w z →
      Pair d d' R (machine t x a (.values [w,z])) (machine t y b (.values [w,z,.boolean bit]))) :
    Pair d d' R (machine s x a (.eval (p.body false yes no)))
      (machine s y b (.eval (p.body true yes no))) := by
  apply before (beginPick _ _ _ _ active) (beginPick _ _ _ _ active)
  apply scalar p.valid active (fun i _ => eq.present (Decompiler.High.Track.Repeat.valuesRetains i))
  intro test read
  cases test <;> try exact stuck active active (by rw [step_live active]; rfl)
  case boolean bit =>
    apply before (takeArm p false yes no active) (takeArm p true yes no active)
    apply Repeat.priced active eq
    intro t ready mem
    apply (p.out bit).first bit ready eq
    intro u v got
    exact next bit u v ready ⟨by simpa [image,mem] using read,got⟩

theorem Pick.repeat {p : Pick n} (yes no : List Nat) {more : List Fee} {rest : Expr}
    (active : s.isDone = false) (result : Found p s x flag w z)
    (bit : y.lookup k = some (.boolean flag))
    (next : ∀ {t : State}, t.isDone = false →
      Pair d d' R (machine t x a (.values [w,z])) (machine t y b (.eval (.meter more rest)))) :
    Pair d d' R (machine s x a (.eval (p.body false yes no)))
      (machine s y b (.eval (.meter (schedule k yes no ++ more) rest))) := by
  have test := evaluateWith (d := d) true x (frame p false yes no::a) active p.test p.valid
  rw [result.test] at test
  have choose := (beginPick (d := d) (a := a) (x := x) p false yes no active).then
    (Silent.then test (takeArm p false yes no active))
  apply before choose ⟨0,.nil _⟩
  apply (Prices.branch bit yes no).prefix active
  intro t live mem
  have still := result.preserve (t := t) (y := x) mem (fun _ _ => rfl)
  exact before (evaluateTuple (p.out flag).valid live still.pair) ⟨0,.nil _⟩ (next live)

end Decompiler.High.Track.Choice
