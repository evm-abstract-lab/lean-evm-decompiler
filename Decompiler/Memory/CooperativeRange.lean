import Decompiler.Memory.ByteContext
import Std.Data.HashMap
import Std.Data.HashMap.Lemmas

namespace Decompiler.MemoryBytes.CooperativeRange

open EvmSemantics MemoryRange

/-- Bounds name source *results*, never the temporary equality-class numbers
    used inside the range solver. Every published bound must hold at every
    admitted execution of that source checkpoint in this source generation. -/
abbrev Table := Std.HashMap Nat Range

def Holds (env : SSA.Ref → UInt256) (table : Table) : Prop :=
  ∀ (pc : Nat) (range : Range), table[pc]? = some range → range.holds (env (.word pc))

/-- Select only the facts used by this expression. Passing the whole program's
    table to every recursive interval query would turn a sparse analysis into
    a quadratic scan. A sampled unary denotes its checkpoint, not a fresh call. -/
def facts (table : Table) : Expr → List Fact
  | e@(.ref (.word pc)) | e@(.sampledHash pc) | e@(.sampledUnary pc _ _) =>
      (table[pc]?).toList.map fun range => (e,range)
  | .unary _ a => facts table a
  | .binary _ a b => facts table a ++ facts table b
  | .ternary _ a b c => facts table a ++ facts table b ++ facts table c
  | _ => []

/-- A bucket key for source atoms. Complete expression equality below still
    decides duplicate membership; this key alone never identifies a fact. -/
def sourceKey : Expr → Nat
  | .ref (.word pc) | .sampledHash pc | .sampledUnary pc _ _ => pc
  | _ => 0

/-- Repeated guard operands often mention the same source sample dozens of
    times. Keep distinct expression spellings in a per-source bucket, so fact
    selection is sparse without changing the facts justified by the table. -/
def distinct : List Fact → Std.HashMap Nat (List Expr) → List Fact
  | [],_ => []
  | item :: rest,seen =>
      let key := sourceKey item.1
      let bucket := seen.getD key []
      if bucket.contains item.1 then distinct rest seen
      else item :: distinct rest (seen.insert key (item.1 :: bucket))

theorem distinct_member (items : List Fact) (seen : Std.HashMap Nat (List Expr))
    (item : Fact) (member : item ∈ distinct items seen) : item ∈ items := by
  induction items generalizing seen with
  | nil => simp [distinct] at member
  | cons first rest ih =>
    simp only [distinct] at member
    split at member
    · exact List.mem_cons_of_mem _ (ih _ member)
    · rcases List.mem_cons.mp member with same | tail
      · exact List.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons_of_mem _ (ih _ tail)

/-- Collect source-atom facts directly onto a tail. The recursive reference
    above keeps the semantic specification; this implementation avoids copying
    each child list again at every binary/ternary ancestor. Sampled unary
    values remain atomic source observations, exactly as in the reference. -/
def factsAcc (table : Table) : Expr → List Fact → List Fact
  | expression@(.ref (.word site)),tail
  | expression@(.sampledHash site),tail
  | expression@(.sampledUnary site _ _),tail =>
      match table[site]? with
      | none => tail
      | some bound => (expression,bound) :: tail
  | .unary _ child,tail => factsAcc table child tail
  | .binary _ left right,tail =>
      factsAcc table left (factsAcc table right tail)
  | .ternary _ first second third,tail =>
      factsAcc table first
        (factsAcc table second (factsAcc table third tail))
  | _,tail => tail

theorem factsAcc_eq (table : Table) (expression : Expr) (tail : List Fact) :
    factsAcc table expression tail = facts table expression ++ tail := by
  induction expression generalizing tail with
  | ref reference =>
      cases reference with
      | entry => rfl
      | word site => cases found : table[site]? <;> simp [factsAcc,facts,found]
  | lit => rfl
  | sampledHash site => cases found : table[site]? <;> simp [factsAcc,facts,found]
  | sampledUnary site _ _ _ => cases found : table[site]? <;> simp [factsAcc,facts,found]
  | unary _ _ ih => exact ih tail
  | binary _ _ _ ih jh => simp [factsAcc,facts,ih,jh,List.append_assoc]
  | ternary _ _ _ _ ih jh kh => simp [factsAcc,facts,ih,jh,kh,List.append_assoc]

theorem factsAcc_fold (table : Table) (expressions : List Expr) :
    expressions.foldr (factsAcc table) [] = expressions.flatMap (facts table) := by
  induction expressions with
  | nil => rfl
  | cons expression expressions ih =>
      simp only [List.foldr_cons,factsAcc_eq,ih,List.flatMap_cons]


/-- Preserve the complete original order before the existing per-source
    distinct filter. This changes allocation work, not which facts are kept. -/
def forExprs (table : Table) (expressions : List Expr) : List Fact :=
  distinct (expressions.foldr (factsAcc table) []) {}

theorem forExprs_eq_original (table : Table) (expressions : List Expr) :
    forExprs table expressions = distinct (expressions.flatMap (facts table)) {} := by
  rw [forExprs,factsAcc_fold]

theorem facts_sound (env : SSA.Ref → UInt256) (table : Table)
    (valid : Holds env table) (expression : Expr) :
    FactsHold env (facts table expression) := by
  induction expression with
  | ref ref =>
    cases ref <;> try { simp [facts,FactsHold] }
    rename_i pc
    intro e range member value actual
    simp only [facts,List.mem_map,Option.mem_toList] at member
    obtain ⟨bound,known,same⟩ := member
    cases same
    have equal : value = env (.word pc) := by simpa [Expr.eval] using actual.symm
    exact equal ▸ valid pc range known
  | sampledHash pc | sampledUnary pc op arg ih =>
    intro e range member value actual
    simp only [facts,List.mem_map,Option.mem_toList] at member
    obtain ⟨bound,known,same⟩ := member
    cases same
    have equal : value = env (.word pc) := by simpa [Expr.eval] using actual.symm
    exact equal ▸ valid pc range known
  | lit => simp [facts,FactsHold]
  | unary op a ih => exact ih
  | binary op a b ih jh =>
    intro e range member value actual
    rcases List.mem_append.mp member with left | right
    · exact ih e range left value actual
    · exact jh e range right value actual
  | ternary op a b c ih jh kh =>
    intro e range member value actual
    rcases List.mem_append.mp member with left | right
    · rcases List.mem_append.mp left with first | second
      · exact ih e range first value actual
      · exact jh e range second value actual
    · exact kh e range right value actual

theorem forExprs_sound (env : SSA.Ref → UInt256) (table : Table)
    (valid : Holds env table) (expressions : List Expr) :
    FactsHold env (forExprs table expressions) := by
  intro e range member value actual
  rw [forExprs_eq_original] at member
  have original := distinct_member _ _ (e,range) member
  obtain ⟨expression,_,inside⟩ := List.mem_flatMap.mp original
  exact facts_sound env table valid expression e range inside value actual

/-- Publications refine an existing guarantee. They never turn a discarded
    or absent claim into a bound narrower than the new evidence itself. -/
def reduceBound (prior : Option Range) (evidence : Range) : Range :=
  prior.map (·.meet evidence) |>.getD evidence

theorem reduceBound_sound {prior : Option Range} {evidence : Range} {word : UInt256}
    (old : ∀ range, prior = some range → range.holds word)
    (new : evidence.holds word) : (reduceBound prior evidence).holds word := by
  cases prior with
  | none => exact new
  | some range => exact Range.meet_sound (old range rfl) new

def refine (prior evidence : Table) : Table :=
  evidence.fold (fun table pc range =>
    table.insert pc (reduceBound table[pc]? range)) prior

private theorem insert_sound (env : SSA.Ref → UInt256) (table : Table)
    (valid : Holds env table) (pc : Nat) (range : Range)
    (known : range.holds (env (.word pc))) :
    Holds env (table.insert pc (reduceBound table[pc]? range)) := by
  intro target bound found
  by_cases equal : target = pc
  · subst target
    rw [Std.HashMap.getElem?_insert_self] at found
    cases found
    exact reduceBound_sound (fun old present => valid pc old present) known
  · apply valid target bound
    simpa only [Std.HashMap.getElem?_insert,beq_iff_eq,ite_eq_right (Ne.symm equal)] using found

/-- The actual table reduction preserves every concrete environment satisfying
    both contributing domains. This theorem covers all publication orders;
    example tests of interval intersection would add no semantic coverage. -/
theorem refine_sound (env : SSA.Ref → UInt256) (prior evidence : Table)
    (old : Holds env prior) (new : Holds env evidence) :
    Holds env (refine prior evidence) := by
  unfold refine
  rw [Std.HashMap.fold_eq_foldl_toList]
  have fold : ∀ (items : List (Nat × Range)) (table : Table),
      Holds env table → (∀ item ∈ items, item.2.holds (env (.word item.1))) →
      Holds env (items.foldl (fun current item =>
        current.insert item.1 (reduceBound current[item.1]? item.2)) table) := by
    intro items
    induction items with
    | nil => intro table valid _; exact valid
    | cons item rest ih =>
      intro table valid facts
      apply ih
      · exact insert_sound env table valid item.1 item.2 (facts item (by simp))
      · intro other member
        exact facts other (List.mem_cons_of_mem _ member)
  apply fold _ _ old
  intro item member
  exact new item.1 item.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp member)

/-- Equality of canonical domain facts, independent of hash-table insertion
    order. Diagnostics such as visits do not create another analysis round. -/
def same (left right : Table) : Bool :=
  left.size == right.size && left.toList.all fun (pc,range) => right[pc]? == some range

end Decompiler.MemoryBytes.CooperativeRange
