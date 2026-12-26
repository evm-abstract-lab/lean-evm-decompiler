import Decompiler.High.Outline.Invoke

/-!
A pure computation of the bytes supplied to RETURN or REVERT can be
shared even when the payment for the final window uses local names.
The caller retains the actual exit. The function computes only the
argument and pays the original prices in their original order.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

structure Ending where
  name : String
  fees : List Fee
  arg : Expr

namespace Ending

def parse? (e : Expr) : Option Ending := do
  let (fees,v) := match e with | .meter fs e => (fs,e) | v => ([],v)
  let .apply op [] [arg] := v | none
  guard (op == "return" || op == "revert")
  return ⟨op,fees,arg⟩

def source (a : Ending) := Meters a.fees (.apply a.name [] [a.arg])

end Ending

structure Payload (ρ : Names) where
  src : Ending
  fees : List Fee
  prices : Prices ρ src.fees fees
  result : Value ρ src.arg

namespace Payload

def prepare (ρ : Names) (e : Ending) : Option (Payload ρ) := do
  let ⟨fees,ok⟩ ← liftPrices ρ e.fees
  let result ← liftValue ρ e.arg
  return ⟨e,fees,ok,result⟩

variable {ρ : Names} {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}

def term (p : Payload ρ) := Meters p.fees p.result.term

def pending (p : Payload ρ) := Kont.collect (.prim p.src.name []) [] []

def invoke (p : Payload ρ) (arg : Expr) := Expr.apply p.src.name [] [arg]

theorem enter {i prices ns head} (p : Payload ρ) (live : s.isDone = false) (pre : Bool) :
    Segment (language d) (Prepared s y b (p.invoke (call i prices head ns)) pre) []
      (machine s y (gather i ns (p.pending::b)) (.eval (Meters prices head))) := by
  let operand := call i prices head ns
  let primitive := Target.prim p.src.name []
  let ks := p.pending::b
  let args := Meters prices head::ns.map Expr.var
  have beginOp : d.step (machine s y b (.eval (p.invoke operand))) =
      some (machine s y b (.args primitive [] [operand]),[]) := by
    rw [step_live live]; rfl
  have start : d.step (Prepared s y b (p.invoke operand) pre) =
      some (machine s y b (.args primitive [] [operand]),[]) := by cases pre <;> exact beginOp
  have take : d.step (machine s y b (.args primitive [] [operand])) =
      some (machine s y ks (.eval operand),[]) := by rw [step_live live]; rfl
  have prepare : d.step (machine s y ks (.eval operand)) =
      some (machine s y ks (.args (.fn i) [] args),[]) := by rw [step_live live]; rfl
  have begin : d.step (machine s y ks (.args (.fn i) [] args)) =
      some (machine s y (gather i ns ks) (.eval (Meters prices head)),[]) := by rw [step_live live]; rfl
  exact scopes start (scopes take (scopes prepare ⟨0,Steps.one begin⟩))

/-- A return from the helper must restore the caller with the very
    same argument ready for its primitive. This proof also covers an
    unaffordable price or a partial argument computation. -/
theorem finish {q : Scope} {ls m u v} {xs z : Locals} (p : Payload ρ)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (live : s.isDone = false) (bound : xs.map Prod.fst = boundNames ls) (same : m = s.memory)
    (reached : Matches ρ (xs++x) z m) (count : Nat) :
    Pair d d' (Resume q (afterImage q ls) x y a b u v)
      (machine (withMemory s m) (xs++x) (popMany xs a) (.eval p.src.source))
      (machine s z (List.replicate count (.pop 1) ++ .restore y::p.pending::b)
        (.eval p.term)) := by
  apply p.prices.run reached.lookup live
  intro t ready kept
  let base := withMemory t m
  let env := xs ++ x
  let stack := popMany xs a
  let op := Target.prim p.src.name []
  have ok : base.isDone = false := ready
  have start : d.step (machine base env stack (.eval (p.invoke p.src.arg))) =
      some (machine base env stack (.args op [] [p.src.arg]),[]) := by rw [step_live ok]; rfl
  have take : d.step (machine base env stack (.args op [] [p.src.arg])) =
      some (machine base env (p.pending::stack) (.eval p.src.arg),[]) := by rw [step_live ok]; rfl
  apply before ((Silent.one start).then (.one take)) ⟨0,.nil _⟩
  apply value ready reached p.result
  intro val
  have eq : withMemory t m = t := by rw [same,← kept]; rfl
  rw [eq]
  exact ⟨_,machine t y (p.pending::b) (.values [val]), ⟨0,.nil _⟩,
    returnFrom ready [val] count,ready,ready,.success (.operand (imageCompletion active clean bound))⟩

end Payload
end Decompiler.High.Outline
