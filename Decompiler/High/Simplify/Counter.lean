import Decompiler.High.Simplify.Fragment

/-!
A single-counter loop can test its exit at the top. The statement
using the loop must justify ignoring the result. The body runs with the
same counter on both sides and may have a private test binding on the left.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow

structure Counter where
  index : Nat
  temp : Nat
  header : Expr
  condition : Expr
  body : Expr
  scope : Scope
  /-- Optional first-operand charges executed by the header proof
      before resuming the common body. -/
  charged : Option Expr := none

namespace Counter
variable (p : Counter)

def assign : Expr := .assign p.index (.var p.temp)
def update : Expr := .seq p.assign .nextIter

def original : Expr := .bind false [some p.temp] p.header p.update
def iteration : Expr := .bind false [some p.temp] (p.charged.getD p.body) p.assign
def iterationBody : Expr := .branch p.condition p.iteration (.exitLoop (.literal .unit))

def frame (e : Expr) (a : List Kont) :=
  Kont.bind [some p.temp] p.update :: .boundary (.repeatBody e) :: a

def advanceFrame (b : List Kont) :=
  Kont.bind [some p.temp] p.assign :: .boundary (.repeatBody p.iterationBody) :: b

inductive After (x y : Locals) (a b : List Kont) (w : Scalar) :
    Machine → Machine → Prop where
  | stop {s} : After x y a b w
      (machine s ((p.index,w)::x) a (.values [w]))
      (machine s ((p.index,w)::y) b (.values [.unit]))
  | enter {s xs} : Completion {} p.scope xs [] → After x y a b w
      (machine s (xs++(p.index,w)::x) (popMany xs (p.frame p.original a)) (.eval p.body))
      (machine s ((p.index,w)::y) (p.advanceFrame b) (.eval p.body))
  | prepaid {s xs} : Completion {} p.scope xs [] → 0 < p.scope.limit → After x y a b w
      (machine s (xs++(p.index,w)::x) (popMany xs (p.frame p.original a)) (.eval p.body))
      (machine s ((p.index,w)::y) (feeStack p.body (p.advanceFrame b)) (.eval (feeOperand p.body)))

def Checked : Prop :=
  ∀ {d d' : Document} {s : State}, s.isDone = false →
    ∀ {x y : Locals}, Scope.agree {} x y → ∀ (a b : List Kont) (w : Scalar),
    Both d d' (p.After x y a b w)
      (machine s ((p.index,w)::x) a (.runLoop (.repeatBody p.original)))
      (machine s ((p.index,w)::y) b (.runLoop (.repeatBody p.iterationBody)))

inductive Ready (result : Nat) (x y : Locals) (a b : List Kont) (u v : Expr) :
    Machine → Machine → Prop where
  | start {s w} : Ready result x y a b u v
      (machine s ((p.index,w)::x) (.pop 1::.bind [some result] u::a)
        (.runLoop (.repeatBody p.original)))
      (machine s ((p.index,w)::y) (.pop 1::.next v::b)
        (.runLoop (.repeatBody p.iterationBody)))

def Starts (result : Nat) (before after : Expr) : Prop :=
  ∀ {d d' : Document} {s : State}, s.isDone = false →
    ∀ {x y : Locals}, Scope.agree {} x y → ∀ (a b : List Kont) (u v : Expr),
    Both d d' (p.Ready result x y a b u v)
      (machine s x a (.eval (.bind false [some result] before u)))
      (machine s y b (.eval (.seq after v)))

end Counter
end Decompiler.High.Simplify
