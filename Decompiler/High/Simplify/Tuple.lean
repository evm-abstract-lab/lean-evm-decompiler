import Batteries.Tactic.OpenPrivate
import EvmLang.Inline
import Decompiler.High.Simplify.Code
import Decompiler.High.Outline.Payments

/-!
A single-use immutable binding at the end of a scope can be placed in
a returned tuple. Its source prices still run first. Only fixed prices
may separate the sample from the tuple. In particular, this rule does
not put a buffer sample into the general substitution environment.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Outline

namespace Tuple

mutual
/-- All names read by the expression must still refer to the same
    values. This excludes earlier substitutions, even in nested terms. -/
private def kept (q : Scope) : Expr → Bool
  | .var i => q.retains i
  | .apply _ _ es => keptList q es
  | .literal _ | .buffer => true
  | _ => false
termination_by structural e => e

private def keptList (q : Scope) : List Expr → Bool
  | [] => true
  | e::es => kept q e && keptList q es
termination_by structural es => es
end

variable {d d' : Document} {s : State} {q : Scope} {x y : Locals}
  {a b : List Kont} {n : Nat} {e : Expr} {w : Scalar} {xs : List Expr}

mutual
private theorem kept_eq (im : Option Scalar) (ag : q.agree x y) (e : Expr) (h : kept q e = true) :
    readTerm im x e = readTerm im y e := by
  cases e <;> try contradiction
  case var => exact ag.present h
  case apply op fs es => rw [readTerm,readTerm,keptList_eq im ag es h]
  all_goals rfl
termination_by structural e

private theorem keptList_eq (im : Option Scalar) (ag : q.agree x y) (es : List Expr)
    (h : keptList q es = true) : readTerms im x es = readTerms im y es := by
  cases es with
  | nil => rfl
  | cons v vs =>
    obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp h
    rw [readTerms,readTerms,kept_eq im ag v head,keptList_eq im ag vs tail]
termination_by structural es
end

private def accepts (q : Scope) (n : Nat) : Expr → Bool
  | .literal (.uint k) => k.toNat < 65536
  | .var i => i == n || q.retains i
  | _ => false

private def replace (n : Nat) (e : Expr) : Expr → Expr
  | .var i => if i == n then e else .var i
  | v => v

private theorem read_back (im : Option Scalar) (ag : q.agree x y)
    (read : readTerm im y e = some w) (items : xs.all (accepts q n) = true) :
    readTerms im ((n,w)::x) xs = readTerms im y (xs.map (replace n e)) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp items
    rw [List.map_cons,readTerms,readTerms,ih tail]
    cases v <;> try contradiction
    case literal => rfl
    case var i =>
      by_cases h : i = n
      · subst i; simp [replace,readTerm,List.lookup,read]
      · have ok : q.retains i = true := by simpa [accepts,h] using head
        simp [replace,readTerm,List.lookup,beq_eq_false_iff_ne.mpr h,ag.present ok]

private def fixed : Fee → Bool
  | .fixed _ => true
  | _ => false

private def noInputs : Names := ⟨[],0,0,false⟩

private theorem fixedPrices {fs : List Fee} (ok : fs.all fixed = true) : Prices noInputs fs fs := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
    cases f <;> try contradiction
    case fixed k =>
      exact .cons (f := .fixed k) ⟨.fixed k,fun _ _ => rfl,fun _ _ h => by contradiction⟩ (ih tail)

private theorem finish (d : Document) (live : s.isDone = false)
    (env : Locals) (ks : List Kont) (vs : List Scalar) :
    d.step (machine s env ks (.args .tuple (vs.reverse++[]) [])) =
      some (machine s env ks (.values vs),[]) := by
  rw [step_live live,List.append_nil]
  simp only [transition,List.reverse_reverse]
  rfl

private theorem tuple (live : s.isDone = false) (ag : q.agree x y)
    (read : readTerm (image s true) y e = some w) (items : xs.all (accepts q n) = true)
    (source : admissibleList true limit xs = true)
    (target : admissibleList true limit (xs.map (replace n e)) = true) :
    Pair d d' (SameValues x y a b)
      (machine s ((n,w)::x) (.pop 1::a) (.eval (.tuple xs)))
      (machine s y b (.eval (.tuple (xs.map (replace n e))))) := by
  let env : Locals := (n,w)::x
  let ks := Kont.pop 1::a
  have l : d.step (machine s env ks (.eval (.tuple xs))) =
      some (machine s env ks (.args .tuple [] xs),[]) := by rw [step_live live]; rfl
  have r : d'.step (machine s y b (.eval (.tuple (xs.map (replace n e))))) =
      some (machine s y b (.args .tuple [] (xs.map (replace n e))),[]) := by rw [step_live live]; rfl
  apply before (.one l) (.one r)
  have left := evaluateList (d := d) true ((n,w)::x) ks live .tuple [] xs source
  have right := evaluateList (d := d') true y b live .tuple [] _ target
  rw [read_back _ ag read items] at left
  cases result : readTerms (image s true) y (xs.map (replace n e)) with
  | none =>
    rw [result] at left
    obtain ⟨_,steps,active,bad⟩ := left
    exact ⟨_,_,steps,⟨0,.nil _⟩,active,live,.stuck bad⟩
  | some vs =>
    rw [result] at left right
    have pop : d.step (machine s env ks (.values vs)) =
        some (machine s x a (.values vs),[]) := by rw [step_live live]; rfl
    exact ⟨_,_,left.then ((Silent.one (finish d live env ks vs)).then (.one pop)),
      right.then (.one (finish d' live y b vs)),live,live,.success .values⟩

/-- Evaluate the source binding once. If it succeeds, the remaining
    prices see the same state and leave its bytes intact. The tuple
    then computes identical values in both lexical environments. -/
theorem join {gs : List Fee} (safe : admissible true limit e = true)
    (present : kept q e = true) (fees : gs.all fixed = true) (items : xs.all (accepts q n) = true)
    (source : admissibleList true limit xs = true)
    (target : admissibleList true limit (xs.map (replace n e)) = true) :
    LocalEvaluation q n e (Meters gs (.tuple xs)) (Meters gs (.tuple (xs.map (replace n e)))) := by
  intro d d' s live x y ag a b
  let ks := Kont.bind [some n] (Meters gs (.tuple xs))::a
  have run := evaluateWith (d := d) true x ks live e safe
  rw [kept_eq _ ag e present] at run
  cases read : readTerm (image s true) y e with
  | none =>
    rw [read] at run
    obtain ⟨_,steps,active,bad⟩ := run
    exact ⟨_,_,steps,⟨0,.nil _⟩,active,live,.stuck bad⟩
  | some w =>
    rw [read] at run
    have save : d.step (machine s x ks (.values [w])) =
        some (machine s ((n,w)::x) (.pop 1::a) (.eval (Meters gs (.tuple xs))),[]) := by
      rw [step_live live]; cases w <;> rfl
    apply before (run.then (.one save)) ⟨0,.nil _⟩
    have reads : Reads noInputs ((n,w)::x) y := by intro _ _ h; contradiction
    apply (fixedPrices fees).run (m := s.memory) reads live
    intro t active same
    rw [← same]
    have still : readTerm (image t true) y e = some w := by simpa [image,same] using read
    exact tuple active ag still items source target

open private EvmLang.High.Inline.weight from EvmLang.Inline

/-- Approximate columns for atomic tuple entries including separators.
    Reserve room for a binding, its indentation and a joined expression. -/
private def fits (xs : List Expr) : Bool :=
  xs.length ≤ 10 && xs.foldl (fun total x => total + 2 + match x with
    | .literal (.uint k) => (toString k.toNat).utf8ByteSize
    | .var i => 1 + (toString i).utf8ByteSize
    | _ => 100) 0 ≤ 40

/-- Keep compact ranges and multiple uses intact. Leave fully pure
    terms to ordinary substitution. Here only a direct, single use at
    the end of this scope can receive a read of the current buffer. -/
private def combine (q : Scope) (n : Nat) (f : Fee) (fs : List Fee) (e : Expr)
    (gs : List Fee) (xs : List Expr) :
    Option {t : Expr // Code q (.bind false [some n] (.meter (f::fs) e) (Meters gs (.tuple xs))) t} := do
  guard (xs.head?.any (· matches .literal _) && !simple limit e && fits xs &&
    xs.countP (· == .var n) == 1 && EvmLang.High.Inline.weight e ≤ 8)
  if ok : (f::fs).all q.keepFee = true ∧ admissible true limit e = true ∧
      kept q e = true ∧ gs.all fixed = true ∧ xs.all (accepts q n) = true ∧
      admissibleList true limit xs = true ∧ admissibleList true limit (xs.map (replace n e)) = true then
    return ⟨appendPrices (f::fs) (Meters gs (.tuple (xs.map (replace n e)))),by
      obtain ⟨bill,safe,visible,fees,items,source,target⟩ := ok
      exact .inlineLocal bill (join safe visible fees items source target)⟩
  else none

/-- Restrict the rewrite to a complete tail. The result cannot cross a
    branch, an assignment, another read of the binding, or a loop. -/
def combine? (q : Scope) : (w : Bool) → (ns : List (Option Nat)) → (rhs body : Expr) →
    Option {t : Expr // Code q (.bind w ns rhs body) t}
  | false,[some n],.meter (f::fs) e,.meter (g::gs) (.tuple xs) => combine q n f fs e (g::gs) xs
  | false,[some n],.meter (f::fs) e,.tuple xs => combine q n f fs e [] xs
  | _,_,_,_ => none

end Tuple
end Decompiler.High.Simplify
