import Decompiler.SSA
import Decompiler.Expression
import Decompiler.Reading.SnapshotTargets
import Decompiler.Reading.SnapshotScope

namespace Decompiler.Reading.SnapshotControl

open EvmSemantics

/-- The original source-row successor query used by snapshot lifetime
    checking. Unknown dynamic transfers remain none, while known terminals
    return an empty list. Conditional fallthrough and target order are kept
    exactly because the bounded traversal consumes that order. -/
def next (rows : Std.HashMap Nat SSA.Line) (discharged : Std.HashSet Nat)
    (destinations : Nat → List Nat) (pc : Nat) : Option (List Nat) := do
  let row ← rows[pc]?
  let op := row.instruction.opcode
  if [0x00,0xf3,0xfd,0xfe,0xff].contains op then return []
  let fall := pc+row.instruction.size
  if op != 0x56 && op != 0x57 then
    return if rows.contains fall then [fall] else []
  let destination : Option Expr := do
    let .word source ← row.inputs[0]? | none
    let sourceRow ← rows[source]?
    guard (0x5f ≤ sourceRow.instruction.opcode && sourceRow.instruction.opcode ≤ 0x7f)
    return Expr.lit (UInt256.ofNat sourceRow.instruction.pushedValue)
  let targets ← match destination with
    | some (.lit word) => some [word.toNat]
    | _ => if discharged.contains pc then some (destinations pc) else none
  return (if op == 0x57 && rows.contains fall then fall :: targets else targets).eraseDups

theorem next_absent (rows : Std.HashMap Nat SSA.Line) (discharged : Std.HashSet Nat)
    (destinations : Nat → List Nat) (pc : Nat) (absent : rows[pc]? = none) :
    next rows discharged destinations pc = none := by
  simp [next,absent]

/-- Every field that affects the bounded lifetime traversal is part of the
    key. Dependency order and repetitions are preserved. -/
structure Request where
  producer : Nat
  consumer : Nat
  dependencies : List Nat
  budget : Nat
  deriving DecidableEq, Hashable

def Request.check (q : Request) (next : SnapshotScope.Next) : Bool :=
  SnapshotScope.check next q.producer q.consumer q.dependencies q.budget

/-- The dependent lookup compares the complete request. Each lazy answer is
    tied to the exact successor relation, including unknown transfers. -/
abbrev Queries (next : SnapshotScope.Next) :=
  Std.DHashMap Request (fun q => Thunk {answer : Bool // answer = q.check next})

def queryLimit := 4096

/-- Suggesting a key never certifies a snapshot. Force the existing checked
    traversal only when the caller actually asks that same question. -/
def suggest {next : SnapshotScope.Next} (table : Queries next) (q : Request) : Queries next :=
  if table.size ≥ queryLimit then table
  else table.insertIfNew q ⟨fun _ => ⟨q.check next,rfl⟩⟩

/-- The complete source relation is part of the cache's type. In particular,
    changing raw input refs, literal producers, discharged jumps or incoming
    destinations cannot reuse this table without a new equality proof. -/
structure Cache (rows : Std.HashMap Nat SSA.Line) (discharged : Std.HashSet Nat)
    (incoming : SnapshotTargets.Input) where
  entries : Std.HashMap Nat (Option (List Nat))
  correct : ∀ pc, entries.getD pc none =
    next rows discharged (SnapshotTargets.targets incoming) pc
  queries : Option (Queries (fun pc => entries.getD pc none)) := none

def Cache.query {rows : Std.HashMap Nat SSA.Line} {discharged : Std.HashSet Nat}
    {incoming : SnapshotTargets.Input} (cache : Cache rows discharged incoming) (q : Request) : Bool :=
  match cache.queries.bind (fun table => table.get? q) with
  | some answer => answer.get.val
  | none => q.check (fun pc => cache.entries.getD pc none)

theorem Cache.query_eq {rows : Std.HashMap Nat SSA.Line} {discharged : Std.HashSet Nat}
    {incoming : SnapshotTargets.Input} (cache : Cache rows discharged incoming) (q : Request) :
    cache.query q = q.check (fun pc => cache.entries.getD pc none) := by
  unfold query
  split
  · rename_i answer _
    exact answer.get.property
  · rfl

def compute (rows : Std.HashMap Nat SSA.Line) (discharged : Std.HashSet Nat)
    (incoming : SnapshotTargets.Input) (targets : SnapshotTargets.Cache incoming) :
    Cache rows discharged incoming := by
  let destinations := fun pc => targets.entries.getD pc []
  refine ⟨rows.map (fun pc _ => next rows discharged destinations pc),?_,none⟩
  intro pc
  rw [Std.HashMap.getD_map]
  cases found : rows[pc]? with
  | none =>
      simp only [Option.map_none,Option.getD_none]
      exact (next_absent rows discharged _ pc found).symm
  | some row =>
      simp only [Option.map_some,Option.getD_some]
      exact congrArg (fun query => next rows discharged query pc) (funext targets.lookup_eq)

theorem Cache.lookup_eq {rows : Std.HashMap Nat SSA.Line} {discharged : Std.HashSet Nat}
    {incoming : SnapshotTargets.Input} (cache : Cache rows discharged incoming) (pc : Nat) :
    cache.entries.getD pc none = next rows discharged (SnapshotTargets.targets incoming) pc :=
  cache.correct pc

end Decompiler.Reading.SnapshotControl
