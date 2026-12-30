import Decompiler.High.Track.Steps
import Decompiler.High.Simplify.Scope

/-!
Availability of pure words across native effects. A table entry refers
only to older immutable names. It never describes a memory image,
a storage value or a native operation. No two keys are assumed distinct.
-/
namespace Decompiler.High.Track.Common
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

abbrev Table := List (Nat × EvmLang.High.Expr)

def available (q : Table) : Pre := fun _ env =>
  ∀ k e, (k,e) ∈ q → simple k e = true ∧ env.lookup k = compute env e

/-- A lower-numbered binding may shadow either the computed name or an
    operand. Discard those entries. This also covers parallel binders. -/
def keep (q : Table) (ns : List (Option Nat)) :=
  q.filter (fun p => ns.all (fun n => n.all (fun i => p.1 < i)))

/-- Bound the linear lookup while leaving room for transient stride
    and address computations between mapping-slot references. -/
def save (q : Table) (n : Nat) (e : EvmLang.High.Expr) :=
  (n,e)::(keep q [some n]).take 11

theorem save_length (q : Table) (n : Nat) (e : EvmLang.High.Expr) :
    (save q n e).length ≤ 12 := by
  simp only [save,List.length_cons,List.length_take]
  omega

abbrev Safe (q : Table) := Tail false (available q)

end Decompiler.High.Track.Common
