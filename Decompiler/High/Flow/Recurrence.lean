import Decompiler.High.Flow.Frame
import EvmIR.IR.Targets
import Std.Data.HashSet.Lemmas
import Std.Data.TreeMap.Lemmas

/-!
An active path contains one stack of operands per jump destination in
the common case. Only materialize normalized shapes on revisiting the
same PC at the same height. Neither a height match nor a hash match
alone can trigger a loop candidate.
-/
namespace Decompiler.High.Flow.Recurrence

private def normalize (targets : IR.Targets) (names : Std.HashMap Nat Nat)
    (acc : List Nat) : List Arg → List Nat
  | [] => acc.reverse
  | .literal v::rest =>
    let code := if targets.accepts v.toNat then 3*v.toNat+2 else 0
    normalize targets names (code::acc) rest
  | .local n::rest | .signed n _::rest | .bounded n ..::rest | .fragment n ..::rest | .choices n _::rest =>
    let fresh := names.size
    let entry := names.getThenInsertIfNew? n fresh
    let index := entry.1.getD fresh
    normalize targets entry.2 ((3*index+1)::acc) rest

/-- Alpha-normalize the live stack. Keep known jump destinations
    distinct and preserve the equality of word aliases. -/
def shapeKey (targets : IR.Targets) (slots : List Arg) : List Nat :=
  normalize targets {} [] slots

theorem shapeKey_length (targets : IR.Targets) (slots : List Arg) :
    (shapeKey targets slots).length = slots.length := by
  suffices h : ∀ names acc, (normalize targets names acc slots).length = slots.length + acc.length by
    exact h {} []
  induction slots with
  | nil => simp [normalize]
  | cons a rest ih =>
    intro names acc
    cases a <;> simp only [normalize,ih,List.length_cons] <;> omega

/-- Most jump destinations occur once on a path. Retain the original
    stack until a second visit with the same PC and height. Only then
    does the search need to compare the normalized aliases and labels. -/
inductive Stacks where
  | first (slots : List Arg)
  | many (keys : Std.HashSet (List Nat))

/-- Sibling arms and retries retain the incoming path. Inserting a new
    destination into a shared tree copies only the search path, avoiding
    a copy of the entire hash bucket array. -/
abbrev Visited := Std.TreeMap (Nat × Nat) Stacks lexOrd.compare

private def keysAt (targets : IR.Targets) : Option Stacks → Std.HashSet (List Nat)
  | none => {}
  | some (.first slots) => ({} : Std.HashSet (List Nat)).insert (shapeKey targets slots)
  | some (.many keys) => keys

private def visit (targets : IR.Targets) (slots : List Arg) (prior : Option Stacks) :
    Bool × Stacks :=
  match prior with
  | none => (false,.first slots)
  | some _ =>
    let (seen, keys) := (keysAt targets prior).containsThenInsert (shapeKey targets slots)
    (seen,.many keys)

/-- Deferring normalization preserves both the recurrence test and the
    entire set of shapes available to the next visit in this bucket. -/
private theorem visit_spec (targets : IR.Targets) (slots : List Arg) (prior : Option Stacks) :
    (visit targets slots prior).1 = (keysAt targets prior).contains (shapeKey targets slots) ∧
      keysAt targets (some (visit targets slots prior).2) =
        (keysAt targets prior).insert (shapeKey targets slots) := by
  cases prior with
  | none => simp [visit, keysAt]
  | some seen =>
    simp only [visit, keysAt, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd,
      and_self]

/-- Extensional view indexed by the full normalized stack. -/
def contains (targets : IR.Targets) (path : Visited) (pc : Nat) (shape : List Nat) : Bool :=
  (keysAt targets path[(pc,shape.length)]?).contains shape

def record (targets : IR.Targets) (path : Visited) (pc : Nat) (slots : List Arg) :
    Bool × Visited :=
  let k := (pc,slots.length)
  let entry := visit targets slots path[k]?
  (entry.1,path.insert k entry.2)

private theorem empty_matches (k : Nat × Nat) :
    ({} : Visited)[k]? = ({} : Std.HashMap (Nat × Nat) Stacks)[k]? := by
  simp

/-- The old hash table and the tree give the same recurrence decision and
    retain identical buckets for every subsequent visit on either arm. -/
private theorem record_matches (targets : IR.Targets) (path : Visited)
    (old : Std.HashMap (Nat × Nat) Stacks) (same : ∀ k : Nat × Nat, path[k]? = old[k]?)
    (pc : Nat) (slots : List Arg) :
    let k := (pc,slots.length)
    let entry := visit targets slots old[k]?
    (record targets path pc slots).1 = entry.1 ∧
      ∀ q : Nat × Nat, (record targets path pc slots).2[q]? = (old.insert k entry.2)[q]? := by
  simp [record,Std.TreeMap.getElem?_insert,Std.HashMap.getElem?_insert,same]

/-- Every visit returns the result of testing the exact pair
    (PC, normalized stack), then inserts just that pair. -/
theorem record_spec (targets : IR.Targets) (path : Visited) (pc : Nat) (slots : List Arg) :
    (record targets path pc slots).1 = contains targets path pc (shapeKey targets slots) ∧
    ∀ q shape, contains targets (record targets path pc slots).2 q shape =
      ((pc == q && shapeKey targets slots == shape) || contains targets path q shape) := by
  constructor
  · simp only [record,contains,shapeKey_length,(visit_spec ..).1]
  intro q shape
  simp only [contains, record, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
  split
  · rename_i eq
    obtain ⟨rfl, height⟩ := Prod.mk.inj eq
    simp only [← height, (visit_spec ..).2,Std.HashSet.contains_insert,beq_self_eq_true,Bool.true_and]
  · rename_i h
    have diff : (pc == q && shapeKey targets slots == shape) = false := by
      apply Bool.eq_false_iff.mpr
      intro same
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp same
      apply h
      rw [eq_of_beq a, ← eq_of_beq b, shapeKey_length]
    rw [diff, Bool.false_or]

end Decompiler.High.Flow.Recurrence
