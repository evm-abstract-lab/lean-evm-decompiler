import Decompiler.Reading.ByteCanonicalRanges

namespace Decompiler.Reading.ByteCanonical.RangeCache

open MemoryBytes

/-- One immutable scalar-fact expansion belongs to the exact original ordered
    fact list. Keeping the equality in the type prevents a caller from using
    a previous branch's facts after adding a new path condition. -/
structure Prepared (facts : List Fact) where
  scalarFacts : List Fact
  checked : scalarFacts = Scalars.facts facts

def prepare (facts : List Fact) : Prepared facts :=
  ⟨Scalars.facts facts,rfl⟩

/-- Reuse the expanded facts across all expressions in this byte value. The
    scalar normalizer, range-sensitive pass, and final normalizer retain their
    original order and their original refusal budgets. -/
def Prepared.normalize {facts : List Fact} (context : Prepared facts)
    (expression : Expr) : Expr :=
  Ranges.finish context.scalarFacts (Scalars.normalize expression)

theorem Prepared.normalize_eq {facts : List Fact} (context : Prepared facts)
    (expression : Expr) : context.normalize expression = Ranges.normalize facts expression := by
  simp only [Prepared.normalize,context.checked,Ranges.normalize_eq,Ranges.finish_eq]

/-- The suffix of `scalarFacts` already contains the first scalar pass for
    each original entry. Finish range refinement on that suffix in order,
    keeping all original spellings, duplicate keys and ranges. -/
def Prepared.facts {facts : List Fact} (context : Prepared facts) : List Fact :=
  let scalarFacts := context.scalarFacts
  facts ++ (scalarFacts.drop facts.length).map (fun (scalar,range) =>
    (Ranges.finish scalarFacts scalar,range))

theorem Prepared.facts_eq {facts : List Fact} (context : Prepared facts) :
    context.facts = Ranges.facts facts := by
  simp only [Prepared.facts,context.checked,Scalars.facts,List.drop_left,
    List.map_map,Function.comp_def,Ranges.facts,Ranges.normalize_eq,Ranges.finish_eq]

/-- The context is shared only while the fact list is unchanged. Each lazy
    choice receives the original branch assumption and its own fresh context;
    its condition still uses the parent's facts. -/
def Prepared.value {facts : List Fact} (context : Prepared facts) : Value → Value
  | .word e => .word (context.normalize e)
  | .byte e => .byte (context.normalize e)
  | .zero n => .zero (context.normalize n)
  | .source kind pc offset size => .source kind pc (context.normalize offset) (context.normalize size)
  | .saved pc size => .saved pc (context.normalize size)
  | .region reference size => .region reference (context.normalize size)
  | .returnedPrefix pc capacity => .returnedPrefix pc (context.normalize capacity)
  | .storageWords pc key count => .storageWords pc (context.normalize key) (context.normalize count)
  | .concat left right => .concat (context.value left) (context.value right)
  | .slice bytes offset size => .slice (context.value bytes) (context.normalize offset) (context.normalize size)
  | .select condition yes no => .select (context.normalize condition)
      ((prepare (BranchFacts.assume facts condition true)).value yes)
      ((prepare (BranchFacts.assume facts condition false)).value no)
  | .imageWrite previous start words bytes =>
      .imageWrite (context.value previous) (context.normalize start) words (context.value bytes)
  | .imageSlice previous start size =>
      .imageSlice (context.value previous) (context.normalize start) (context.normalize size)
  | .empty => .empty

/-- Exact computation equality for arbitrary facts and values, including
    unsupported scalar expressions, conflicting ranges, and every branch.
    No validity assumption or convergence premise is needed for this cache. -/
theorem Prepared.value_eq {facts : List Fact} (context : Prepared facts) (input : Value) :
    context.value input = Ranges.value facts input := by
  induction input generalizing facts with
  | select condition yes no ih jh =>
      simp only [Prepared.value,Ranges.value,Prepared.normalize_eq,ih,jh]
  | empty => rfl
  | word | byte | zero | source | saved | region | returnedPrefix | storageWords =>
      simp only [Prepared.value,Ranges.value,Prepared.normalize_eq]
  | concat left right ih jh =>
      simp only [Prepared.value,Ranges.value,ih context,jh context]
  | slice bytes offset size ih =>
      simp only [Prepared.value,Ranges.value,ih context,Prepared.normalize_eq]
  | imageWrite previous start words bytes ih jh =>
      simp only [Prepared.value,Ranges.value,ih context,jh context,Prepared.normalize_eq]
  | imageSlice previous start size ih =>
      simp only [Prepared.value,Ranges.value,ih context,Prepared.normalize_eq]

end Decompiler.Reading.ByteCanonical.RangeCache
