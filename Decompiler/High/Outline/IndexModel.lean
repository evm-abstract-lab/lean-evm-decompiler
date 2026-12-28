import Decompiler.High.Outline.IndexLoop
import Decompiler.High.Outline.Invoke

/-!
Share a loop with one carried word and a straight-line body of local
calculations and byte updates. All values and prices pass through the
same renaming, including the final computation of the next word.
-/
namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

structure Site where
  index : Nat
  seed : UInt256
  checks : List Fee
  test : Expr
  onTrue : Bool
  lines : List Line
  prices : List Fee
  step : Expr

def decideArm (c : Expr) (leave : Bool) (exit next : Expr) : Expr :=
  if leave then .branch c exit next else .branch c next exit

def Site.payload (p : Site) := block p.lines (Meters p.prices p.step)
def Site.choice (p : Site) := decideArm p.test p.onTrue (stop p.index) p.payload
def Site.rhs (p : Site) := Meters p.checks p.choice
def Site.source (p : Site) := first p.index p.seed p.rhs

/-- In the helper x0 is the initial image. The captured words follow,
    then two loop variables and two names for the parallel update. -/
abbrev cursor (ns : List Nat) := (initial ns).next

def loopNames (ns : List Nat) (i : Nat) : Names :=
  let head := ((initial ns).save i).write
  {head with next := head.next + 2}

theorem atHead {ns i x env m} {buf : ByteArray}
    (h : Matches (initial ns) x env m) (w : Scalar) :
    Matches (loopNames ns i) (localWord i w x) (locals (cursor ns) w buf env) buf := by
  have bound := (h.save i w).write buf.data.toList
  rw [show (⟨buf.data.toList.toArray⟩ : ByteArray) = buf by simp] at bound
  refine ⟨bound.buffer,fun enabled => Nat.lt_of_lt_of_le (bound.bound enabled) (Nat.le_add_right _ 2),?_⟩
  intro n v key
  obtain ⟨lt,agree⟩ := bound.lookup n v key
  exact ⟨Nat.lt_of_lt_of_le lt (Nat.le_add_right _ 2),agree⟩

structure Lowered (p : Site) (ns : List Nat) where
  checks : List Fee
  choice : Prices (loopNames ns p.index) p.checks checks
  test : Value (loopNames ns p.index) p.test
  code : Body (loopNames ns p.index) p.lines
  prices : List Fee
  final : Prices code.finalNames p.prices prices
  step : Value code.finalNames p.step
  image : code.finalNames.image = true

def lower? (p : Site) (ns : List Nat) : Option (Lowered p ns) := do
  let names := loopNames ns p.index
  let ⟨cs,before⟩ ← liftPrices names p.checks
  let test ← liftValue names p.test
  let code ← lower names p.lines
  let ⟨fs,after⟩ ← liftPrices code.finalNames p.prices
  let step ← liftValue code.finalNames p.step
  if image : code.finalNames.image then
    return ⟨cs,before,test,code,fs,after,step,image⟩
  else none

variable {p : Site} {ns : List Nat}

def Lowered.payload (t : Lowered p ns) :=
  block t.code.lines (Meters t.prices (.tuple [t.step.term,.var t.code.finalNames.current]))

def Lowered.rhs (t : Lowered p ns) (withIndex := true) :=
  Meters t.checks (decideArm t.test.term p.onTrue (finish (cursor ns) withIndex) t.payload)

def Lowered.declaration (t : Lowered p ns) (id : Nat) (withIndex := true) : Func :=
  ⟨id,(Parameters.buffered ns).signature,outputs withIndex,
    second (cursor ns) p.seed (t.rhs withIndex) withIndex⟩

end Decompiler.High.Outline.IndexLoop
