import Decompiler.High.Simplify.Counter
import Decompiler.High.Simplify.Hidden
import Decompiler.High.Simplify.Bill

/-!
Checked rewrites of a lexical expression. Removing one immutable binding
preserves the order of all its prices. The remaining body still starts
with the same first evaluated operand. Merging two lists does not add
their prices; the machine can fail after any one of the original steps.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow

def pending (fees : List Fee) : Expr → List Fee × Expr
  | .meter next body =>
    if !next.isEmpty && fees.length + next.length ≤ 128 then (next,body)
    else ([],.meter next body)
  | e => ([],e)

def appendPrices (fees : List Fee) (e : Expr) : Expr :=
  let (more,body) := pending fees e
  .meter (fees ++ more) body

def payFirst (fees : List Fee) : Expr → Expr
  | .bind w ns v b => .bind w ns (appendPrices fees v) b
  | .seq a b => .seq (appendPrices fees a) b
  | e => appendPrices fees e

theorem afterPrices {fees : List Fee} {e : Expr} {more body}
    (shape : pending fees e = (more,body)) :
    (more = [] ∧ e = body) ∨ e = .meter more body := by
  unfold pending at shape
  split at shape <;> first
  | (split at shape <;> cases shape <;> simp)
  | (cases shape; simp)

/-- A local computation can be consumed by the final expression of
    its scope. No binding escapes this fragment on either machine. -/
inductive SameValues (x y : Locals) (a b : List Kont) : Machine → Machine → Prop where
  | values {s vs} : SameValues x y a b
      (machine s x a (.values vs)) (machine s y b (.values vs))

def LocalEvaluation (q : Scope) (n : Nat) (e u v : Expr) : Prop :=
  ∀ (d d' : Document) (s : State), s.isDone = false →
    ∀ (x y : Locals), q.agree x y → ∀ a b,
    Pair d d' (SameValues x y a b)
      (machine s x (.bind [some n] u::a) (.eval e)) (machine s y b (.eval v))

/-- Select either one live component or no result at all. -/
inductive Kept where
  | neither
  | one (first : Bool)
  deriving Inhabited

def Kept.select {α : Type} (first : Bool) (x y : α) : α :=
  if first then x else y

/- A projected value may only read names that survived earlier
    projections. Pure operands discarded by this projection still run
    on the source machine, including when a lookup would fail. -/
mutual
def Kept.available (q : Scope) : Expr → Bool
  | .var n => q.retains n
  | .apply _ _ args => Kept.allAvailable q args
  | _ => true

def Kept.allAvailable (q : Scope) : List Expr → Bool
  | [] => true
  | e::es => Kept.available q e && Kept.allAvailable q es
end

mutual
/-- The successful output is related to the actual input tree. No
    hypothesis about the accuracy of the liveness or cost estimate. -/
inductive Code : Scope → Expr → Expr → Prop where
  | literal {q} (v) : Code q (.literal v) (.literal v)
  | var {q : Scope} (n) : q.visible n = true → Code q (.var n) (q.read n)
  | buffer {q} : Code q .buffer .buffer
  | setBuffer {q a b} : Code q a b → Code q (.setBuffer a) (.setBuffer b)
  | bind {q : Scope} {w ns a b u v} : q.clear ns = true → Code q a b → Code (q.extend (ns.filterMap id)) u v →
      Code q (.bind w ns a u) (.bind w ns b v)
  /-- Preserve the pair-producing operand, but keep only the flag
      in the target scope. The continuation must justify each use. -/
  | bindFlag {q : Scope} {flag n a b u v} :
      q.limit ≤ flag → q.limit ≤ n → Code q a b → Code (q.withFlag flag n) u v →
      Code q (.bind false [some flag,none] a (.bind false [some n] (flagWord flag) u))
        (.bind false [some flag,none] b v)
  | extract {q next src dst a b} : Fragment q next src dst a b → Code next a b → Code q src dst
  | omit {q : Scope} {n f fs g gs e e' a b} :
      q.limit ≤ n → Bill q (f::fs) (g::gs) →
      simple n e = true → simple n e' = true → Code q e e' →
      Code (q.define n e') a b →
      Code q (.bind false [some n] (.meter (f::fs) e) a) (payFirst (g::gs) b)
  | inlineLocal {q : Scope} {n f fs e u v} :
      (f::fs).all q.keepFee = true → LocalEvaluation q n e u v →
      Code q (.bind false [some n] (.meter (f::fs) e) u) (appendPrices (f::fs) v)
  | assign {q : Scope} {n a b} : q.limit ≤ n → Code q a b →
      Code q (.assign n a) (.assign n b)
  | discard {q a b u v} : Discard q a b → Code q u v → Code q (.seq a u) (.seq b v)
  | tuple {q es es'} : Codes q es es' → Code q (.tuple es) (.tuple es')
  | branch {q e e' a b u v} : Code q e e' → Code q a b → Code q u v →
      Code q (.branch e a u) (.branch e' b v)
  | andThen {q a b u v} : Code q a b → Code q u v → Code q (.andThen a u) (.andThen b v)
  | orElse {q a b u v} : Code q a b → Code q u v → Code q (.orElse a u) (.orElse b v)
  /-- Hide the entire output tuple, including from price operands. -/
  | ignored {o : Omissions} {ns : List (Option Nat)} {fs a b u v} :
      ns.filterMap id ≠ [] → Finish o.scope .neither (.meter fs a) b →
      Code (o.hide (ns.filterMap id)).scope u v →
      Code o.scope (.bind false ns (.meter fs a) u) (.seq b v)
  | component {o : Omissions} {n m : Nat} {first fs a b u v} :
      Finish o.scope (.one first) (.meter fs a) b → Code (o.single n m first).scope u v →
      Code o.scope (.bind false [some n,some m] (.meter fs a) u) (.bind false [some (Kept.select first n m)] b v)
  /-- The source still pushes a result. Check every use in the
      continuation with its name hidden, even for dynamic charges. -/
  | counter {p : Counter} {n src dst u v} :
      p.Starts n src dst → p.Checked → Code p.scope p.body p.body →
      Code (Scope.hide n) u v →
      Code {} (.bind false [some n] src u) (.seq dst v)
  | whileLoop {q c c' a b} : Code q c c' → Code q a b →
      Code q (.whileDo c a) (.whileDo c' b)
  | loop {q ks a b} : Code q a b → Code q (.loop ks a) (.loop ks b)
  | exitLoop {q a b} : Code q a b → Code q (.exitLoop a) (.exitLoop b)
  | nextIter {q} : Code q .nextIter .nextIter
  | apply {q name fs es es'} : Codes q es es' → Code q (.apply name fs es) (.apply name fs es')
  | reduce {q : Scope} {name fs es op gs args limit} :
      simple limit (.apply name fs es) = true → simple limit (.apply op gs args) = true →
      (∀ {x y}, q.agree x y → compute x (.apply name fs es) = compute y (.apply op gs args)) →
      Code q (.apply name fs es) (.apply op gs args)
  /-- A bare Boolean variable is only valid after proving that both
      the whole predicate and the read succeed with the same flag. -/
  | flagTest {q : Scope} {name fs es flag limit} :
      simple limit (.apply name fs es) = true →
      (∀ {x y}, q.agree x y → ∃ b, compute x (.apply name fs es) = some (.boolean b) ∧
        y.lookup flag = some (.boolean b)) →
      Code q (.apply name fs es) (.var flag)
  | constant {q : Scope} {name fs es value limit} :
      simple limit (.apply name fs es) = true →
      (∀ {x y}, q.agree x y → compute x (.apply name fs es) = some value) →
      Code q (.apply name fs es) (.literal value)
  | priced {q fs gs a b} : Bill q fs gs → Code q a b → Code q (.meter fs a) (.meter gs b)
/-- The prefix of each branch still evaluates all its original
    statements. Only pure terminal values may be removed. -/
inductive Finish : Scope → Kept → Expr → Expr → Prop where
  | tuple {q xs} : admissibleList true 65536 xs = true →
      Finish q .neither (.tuple xs) (.literal .unit)
  | part {q first a b} : admissible true 65536 a = true → admissible true 65536 b = true →
      Kept.available q (Kept.select first a b) = true →
      Finish q (.one first) (.tuple [a,b]) (Kept.select first a b)
  | price {q keep fs gs a b} : Bill q fs gs → Finish q keep a b → Finish q keep (.meter fs a) (.meter gs b)
  | seq {q keep e f a b} : Code q e f → Finish q keep a b → Finish q keep (.seq e a) (.seq f b)
  | bind {q keep w names e f a b} : Code q e f → Finish q keep a b →
      Finish q keep (.bind w names e a) (.bind w names f b)
  | branch {q keep c c' a b e f} : Code q c c' → Finish q keep a b → Finish q keep e f →
      Finish q keep (.branch c a e) (.branch c' b f)
inductive Codes : Scope → List Expr → List Expr → Prop where
  | nil {q} : Codes q [] []
  | cons {q a b xs ys} : Code q a b → Codes q xs ys → Codes q (a::xs) (b::ys)
/-- Only the first expression of a sequence discards its result. A meter
    preserves this context. No other expression constructor inherits it. -/
inductive Discard : Scope → Expr → Expr → Prop where
  | same {q a b} : Code q a b → Discard q a b
  | priced {q fs gs a b} : Bill q fs gs → Discard q a b → Discard q (.meter fs a) (.meter gs b)
  | orElse {q c c' e e'} : Code q c c' → Code q e e' →
      Discard q (.branch c (.literal .unit) e) (.orElse c' e')
  | andThen {q c c' e e'} : Code q c c' → Code q e e' →
      Discard q (.branch c e (.literal .unit)) (.andThen c' e')
end

theorem Code.meter {q : Scope} {fs : List Fee} {a b} (paid : fs.all q.keepFee = true) (v : Code q a b) :
    Code q (.meter fs a) (.meter fs b) := .priced (.keep paid) v

theorem Code.seq {q a b u v} (first : Code q a b) (rest : Code q u v) :
    Code q (.seq a u) (.seq b v) := .discard (.same first) rest

mutual
theorem Code.compute_eq {q : Scope} {old new : Locals} {limit a b}
    (ok : q.agree old new) (rewrite : Code q a b) (pure : simple limit a = true) :
    readTerm none old a = readTerm none new b := by
  cases a <;> try contradiction
  case literal =>
    cases rewrite with
    | literal => rfl
    | extract h _ => have bad := h.statement; contradiction
  case var n =>
    cases rewrite with
    | var _ allowed => exact ok.read n allowed
    | extract h _ => have bad := h.statement; contradiction
  case apply =>
    cases rewrite with
    | extract h _ => rw [boundary_not_simple h.statement limit] at pure; contradiction
    | apply h =>
      rw [readTerm,readTerm,Codes.compute_eq ok h ((Bool.and_eq_true _ _).mp pure).2]
    | reduce _ _ same => exact same ok
    | flagTest _ known =>
      obtain ⟨_,value,read⟩ := known ok
      exact value.trans read.symm
    | constant _ known => exact known ok
termination_by structural a

theorem Codes.compute_eq {q : Scope} {old new : Locals} {limit xs ys}
    (ok : q.agree old new) (rewrite : Codes q xs ys) (pure : simpleList limit xs = true) :
    readTerms none old xs = readTerms none new ys := by
  cases xs with
  | nil => cases rewrite; rfl
  | cons =>
    cases rewrite with | cons a rest =>
      obtain ⟨x,xs⟩ := (Bool.and_eq_true _ _).mp pure
      rw [readTerms,readTerms,a.compute_eq ok x,rest.compute_eq ok xs]
termination_by structural xs
end

end Decompiler.High.Simplify
