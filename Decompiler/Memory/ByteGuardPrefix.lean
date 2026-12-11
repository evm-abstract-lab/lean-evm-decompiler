import Decompiler.Memory.ByteGuardSupport
import Decompiler.Memory.BytePathFacts

namespace Decompiler.MemoryBytes.ByteGuardPrefix

open MemoryRange ByteGuardSupport FactIndex

/-- Predicate normalization only removes ordinary ISZERO nodes. A sampled
    unary remains one immutable source atom, including its checkpoint. -/
theorem predicate_member (condition : Expr) (taken : Bool) :
    (condition.predicate taken).1 ∈ nodes condition := by
  fun_induction Expr.predicate condition taken with
  | case1 child taken ih => exact List.mem_cons_of_mem _ ih
  | case2 => exact nodes_self _

/-- Every consequence of a false bitwise OR queries a subtree of the
    original sampled condition; no additional source bound is consulted. -/
theorem decompose_member (condition : Expr) (taken : Bool) {atom : Expr × Bool}
    (member : atom ∈ BytePredicate.decompose condition taken) :
    atom.1 ∈ nodes condition := by
  fun_induction BytePredicate.decompose condition taken with
  | case1 child taken ih => exact List.mem_cons_of_mem _ (ih member)
  | case2 left right ih jh =>
      rcases List.mem_cons.mp member with same | nested
      · cases same; exact nodes_self _
      · rcases List.mem_append.mp nested with first | second
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih first))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (jh second))
  | case3 =>
      cases List.mem_singleton.mp member
      exact nodes_self _

private theorem derived_congr (left right : Expr → Range) (expression : Expr) (taken : Bool)
    (same : ∀ child ∈ nodes expression, left child = right child) :
    derived left expression taken = derived right expression taken := by
  cases expression with
  | binary op a b =>
      have ha := same a (List.mem_cons_of_mem _ (List.mem_append_left _ (nodes_self a)))
      have hb := same b (List.mem_cons_of_mem _ (List.mem_append_right _ (nodes_self b)))
      by_cases lt : op = 0x10
      · simp [derived,lt,ha,hb]
      by_cases gt : op = 0x11
      · simp [derived,gt,ha,hb]
      by_cases eq : op = 0x14
      · simp [derived,eq,ha,hb]
      · simp [derived,lt,gt,eq]
  | _ => rfl

private theorem ofFacts_append (facts extra : List Fact) :
    (Context.ofFacts facts).prependAll extra = Context.ofFacts (extra ++ facts) := by
  have index : (Index.ofFacts facts).prependAll extra = Index.ofFacts (extra ++ facts) := by
    induction extra with
    | nil => rfl
    | cons fact rest ih =>
        simpa only [Index.prependAll,Index.ofFacts,List.cons_append] using
          congrArg (fun index => index.prepend fact) ih
  exact congrArg (Context.mk (extra ++ facts)) index

private theorem ofFacts_prepend (facts : List Fact) (fact : Fact) :
    (Context.ofFacts facts).prepend fact = Context.ofFacts (fact :: facts) := rfl

/-- The added facts retain their original order: derived operand intervals
    precede the normalized predicate, which precedes all existing evidence. -/
def extra (context : Context) (condition : Expr) (taken : Bool) : List Fact :=
  let (expression,taken) := condition.predicate taken
  let truth := if taken then (⟨1,EvmSemantics.UInt256.size-1⟩ : Range) else .exact 0
  let withTruth := context.prepend (expression,truth)
  derived withTruth.index.bounds expression taken ++ [(expression,truth)]

private theorem extra_congr (left right : Context) (condition : Expr) (taken : Bool)
    (agrees : Agrees (nodes condition) left.facts right.facts) :
    extra left condition taken = extra right condition taken := by
  unfold extra
  generalize normalized : condition.predicate taken = normalizedPair
  rcases normalizedPair with ⟨expression,wanted⟩
  dsimp only
  congr 1
  apply derived_congr
  intro child member
  apply indexed_bounds_congr
  apply (agrees.prepend _).mono
  intro node inside
  have normalizedMember := predicate_member condition taken
  rw [normalized] at normalizedMember
  exact nodes_trans (nodes_trans normalizedMember member) inside

private theorem assumeOne_ofFacts (facts : List Fact) (condition : Expr) (taken : Bool) :
    (Context.ofFacts facts).assumeOne condition taken =
      Context.ofFacts (extra (Context.ofFacts facts) condition taken ++ facts) := by
  unfold Context.assumeOne extra
  cases condition.predicate taken
  dsimp only
  rw [ofFacts_prepend,ofFacts_append]
  simp only [List.append_assoc,List.singleton_append]

/-- The prefix builder carries a canonical index while deriving each guard.
    The second list contains only newly prepended facts, in publication order.
    Existing operand facts are not copied into that reusable prefix. -/
def buildAtoms (context : Context) (accumulated : List Fact) : List (Expr × Bool) → List Fact
  | [] => accumulated
  | atom :: rest =>
      let added := extra context atom.1 atom.2
      buildAtoms (context.prependAll added) (added ++ accumulated) rest

private theorem buildAtoms_congr (left right : Context) (accumulated : List Fact)
    (atoms : List (Expr × Bool))
    (support : List Expr) (agrees : Agrees support left.facts right.facts)
    (included : ∀ atom ∈ atoms, ∀ node ∈ nodes atom.1, node ∈ support) :
    buildAtoms left accumulated atoms = buildAtoms right accumulated atoms := by
  induction atoms generalizing left right accumulated with
  | nil => rfl
  | cons atom rest ih =>
      have same := extra_congr left right atom.1 atom.2
        (agrees.mono (included atom (by simp)))
      simp only [buildAtoms,same]
      apply ih _ _ _ (agrees.prependAll _)
      intro other member
      exact included other (List.mem_cons_of_mem _ member)

private theorem buildAtoms_replay (initial accumulated : List Fact) (atoms : List (Expr × Bool)) :
    atoms.foldl (fun current atom => current.assumeOne atom.1 atom.2)
      (Context.ofFacts (accumulated ++ initial)) =
      Context.ofFacts (buildAtoms (Context.ofFacts (accumulated ++ initial)) accumulated atoms ++ initial) := by
  induction atoms generalizing accumulated with
  | nil => rfl
  | cons atom rest ih =>
      rw [List.foldl_cons,assumeOne_ofFacts]
      simp only [buildAtoms,ofFacts_append]
      simpa only [List.append_assoc] using
        ih (extra (Context.ofFacts (accumulated ++ initial)) atom.1 atom.2 ++ accumulated)

def atoms (guards : List (Expr × Bool)) : List (Expr × Bool) :=
  guards.flatMap fun guard => BytePredicate.decompose guard.1 guard.2

private theorem atoms_supported (guards : List (Expr × Bool)) {atom : Expr × Bool}
    (member : atom ∈ atoms guards) {node : Expr} (inside : node ∈ nodes atom.1) :
    node ∈ guards.flatMap (fun guard => nodes guard.1) := by
  obtain ⟨guard,guardMember,atomMember⟩ := List.mem_flatMap.mp member
  exact List.mem_flatMap.mpr ⟨guard,guardMember,
    nodes_trans (decompose_member guard.1 guard.2 atomMember) inside⟩

private theorem path_atoms (context : Context) (guards : List (Expr × Bool)) :
    context.path guards =
      (atoms guards).foldl (fun current atom => current.assumeOne atom.1 atom.2) context := by
  simp only [Context.path,Context.assume,atoms,List.foldl_flatMap]

/-- Derive only the branch prefix. The supplied initial facts are used for
    interval queries during construction but do not enter the returned list. -/
def build (initial : List Fact) (guards : List (Expr × Bool)) : List Fact :=
  buildAtoms (Context.ofFacts initial) [] (atoms guards)

theorem build_congr (left right : List Fact) (guards : List (Expr × Bool))
    (agrees : Agrees (guards.flatMap fun guard => nodes guard.1) left right) :
    build left guards = build right guards := by
  apply buildAtoms_congr _ _ _ _ _ agrees
  exact fun _ member _ inside => atoms_supported guards member inside

/-- Replaying a proved prefix reconstructs the complete original Context,
    including its ordered facts and the exact canonical index construction.
    This is unconditional equality, not an approximation of interval meaning. -/
theorem replay (initial : List Fact) (guards : List (Expr × Bool)) :
    (Context.ofFacts initial).prependAll (build initial guards) =
      (Context.ofFacts initial).path guards := by
  rw [ofFacts_append,path_atoms]
  exact (buildAtoms_replay initial [] (atoms guards)).symm

end Decompiler.MemoryBytes.ByteGuardPrefix
