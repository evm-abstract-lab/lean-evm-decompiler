import Std.Data.HashSet
import Std.Data.HashSet.Lemmas

namespace Decompiler.Reading.CopyDemand

/-- Removable copies only read an already sampled value or a literal.
    Evaluating this source does not execute a new sampling operation. -/
inductive Source (Key Value : Type) where
  | savedRef (key : Key)
  | literal (value : Value)
  deriving DecidableEq, Repr

def Source.eval {Key Value : Type} (env : Key → Value) : Source Key Value → Value
  | .savedRef key => env key
  | .literal value => value

def Source.reads {Key Value : Type} : Source Key Value → List Key
  | .savedRef key => [key]
  | .literal _ => []

/-- Reads are actual remaining consumers. Opaque roots are explicit required
    interfaces. A binding target is neither kind of root merely by existing.
    Several fields for the same identity contribute all their dependencies. -/
structure Graph (Key : Type) where
  reads : List Key := []
  «opaque» : List Key := []
  edges : List (Key × List Key) := []

variable {Key : Type} [DecidableEq Key] [Hashable Key]

def Graph.roots (graph : Graph Key) : List Key := graph.reads ++ graph.opaque

def Graph.inputs (graph : Graph Key) (key : Key) : List Key :=
  graph.edges.flatMap fun (target,inputs) => if target = key then inputs else []

/-- A finite vocabulary is extracted from the actual graph, including both
    sides of every dependency. It is independent of the requested budget. -/
def Graph.universe (graph : Graph Key) : List Key :=
  (graph.roots ++ graph.edges.flatMap (fun (target,inputs) => target :: inputs)).eraseDups

inductive Reachable (graph : Graph Key) : Key → Prop
  | read {key} : key ∈ graph.reads → Reachable graph key
  | obligation {key} : key ∈ graph.opaque → Reachable graph key
  | input {key dependency} : Reachable graph key → dependency ∈ graph.inputs key →
      Reachable graph dependency

omit [Hashable Key] in
private theorem root_reachable (graph : Graph Key) {key : Key}
    (member : key ∈ graph.roots) : Reachable graph key := by
  obtain read | required := List.mem_append.mp member
  · exact .read read
  · exact .obligation required

/-- A witness may cite a real root or an earlier witnessed consumer. Requiring
    an earlier consumer prevents an otherwise unused cycle supporting itself. -/
structure Witness (Key : Type) where
  key : Key
  parent : Option Key := none

def Witness.valid (graph : Graph Key) (known : Std.HashSet Key) (witness : Witness Key) : Bool :=
  match witness.parent with
  | none => graph.roots.contains witness.key
  | some parent => known.contains parent && (graph.inputs parent).contains witness.key

def witnessed (graph : Graph Key) : Std.HashSet Key → List (Witness Key) → Bool
  | _,[] => true
  | known,witness :: rest => witness.valid graph known &&
      witnessed graph (known.insert witness.key) rest

def Graph.closed (graph : Graph Key) (live : List Key) : Bool :=
  let members := Std.HashSet.ofList live
  graph.roots.all members.contains &&
    live.all (fun key => (graph.inputs key).all members.contains)

def check (graph : Graph Key) (trace : List (Witness Key)) : Bool :=
  witnessed graph {} trace && graph.closed (trace.map (·.key))

structure Certificate (graph : Graph Key) where
  trace : List (Witness Key)
  checked : check graph trace = true
  members : Std.HashSet Key
  indexed : members = Std.HashSet.ofList (trace.map (·.key))

def Certificate.live {graph : Graph Key} (certificate : Certificate graph) : List Key :=
  certificate.trace.map (·.key)

def Certificate.contains {graph : Graph Key} (certificate : Certificate graph) (key : Key) : Bool :=
  certificate.members.contains key

theorem Certificate.contains_iff {graph : Graph Key} (certificate : Certificate graph) (key : Key) :
    certificate.contains key = true ↔ key ∈ certificate.live := by
  simp only [Certificate.contains,certificate.indexed,Certificate.live,
    Std.HashSet.contains_ofList,List.contains_iff_mem]

private theorem witness_reachable (graph : Graph Key) (known : Std.HashSet Key)
    (knownSound : ∀ key, known.contains key = true → Reachable graph key)
    (witness : Witness Key) (valid : witness.valid graph known = true) :
    Reachable graph witness.key := by
  cases parent : witness.parent with
  | none =>
    apply root_reachable graph
    simpa only [Witness.valid,parent,List.contains_iff_mem] using valid
  | some previous =>
    have valid := Bool.and_eq_true_iff.mp (show
      (known.contains previous && (graph.inputs previous).contains witness.key) = true by
        simpa only [Witness.valid,parent] using valid)
    exact .input (knownSound previous valid.1) (List.contains_iff_mem.mp valid.2)

private theorem witnessed_reachable (graph : Graph Key) (trace : List (Witness Key))
    (known : Std.HashSet Key)
    (knownSound : ∀ key, known.contains key = true → Reachable graph key)
    (valid : witnessed graph known trace = true) :
    ∀ witness ∈ trace, Reachable graph witness.key := by
  induction trace generalizing known with
  | nil => simp
  | cons first rest ih =>
    have parts := Bool.and_eq_true_iff.mp valid
    have firstSound := witness_reachable graph known knownSound first parts.1
    have nextSound : ∀ key, (known.insert first.key).contains key = true →
        Reachable graph key := by
      intro key present
      simp only [Std.HashSet.contains_insert,Bool.or_eq_true] at present
      obtain equal | old := present
      · have equal : first.key = key := by simpa only [beq_iff_eq] using equal
        simpa only [equal] using firstSound
      · exact knownSound key old
    intro witness member
    obtain rfl | tail := List.mem_cons.mp member
    · exact firstSound
    · exact ih (known.insert first.key) nextSound parts.2 witness tail

/-- Retention has a real demand witness, not just membership in a closed
    superset. In particular a rootless dependency cycle cannot retain itself. -/
theorem Certificate.needed {graph : Graph Key} (certificate : Certificate graph) {key : Key}
    (kept : certificate.contains key = true) : Reachable graph key := by
  have member := (certificate.contains_iff key).mp kept
  obtain ⟨witness,inTrace,equal⟩ := List.mem_map.mp member
  have checked := (Bool.and_eq_true_iff.mp certificate.checked).1
  have sound := witnessed_reachable graph certificate.trace {} (by simp) checked witness inTrace
  simpa only [equal] using sound

theorem Certificate.roots {graph : Graph Key} (certificate : Certificate graph) {key : Key}
    (root : key ∈ graph.roots) : certificate.contains key = true := by
  have closed := (Bool.and_eq_true_iff.mp certificate.checked).2
  have roots := (Bool.and_eq_true_iff.mp closed).1
  have kept := List.all_eq_true.mp roots key root
  simpa only [Certificate.contains,certificate.indexed] using kept

theorem Certificate.inputs {graph : Graph Key} (certificate : Certificate graph) {key dependency : Key}
    (kept : certificate.contains key = true) (input : dependency ∈ graph.inputs key) :
    certificate.contains dependency = true := by
  have closed := (Bool.and_eq_true_iff.mp certificate.checked).2
  have dependencies := (Bool.and_eq_true_iff.mp closed).2
  have atKey := List.all_eq_true.mp dependencies key ((certificate.contains_iff key).mp kept)
  have atDependency := List.all_eq_true.mp atKey dependency input
  simpa only [Certificate.contains,certificate.indexed] using atDependency

theorem Certificate.reachable {graph : Graph Key} (certificate : Certificate graph) {key : Key}
    (reached : Reachable graph key) : certificate.contains key = true := by
  induction reached with
  | read member => exact certificate.roots (List.mem_append_left _ member)
  | obligation member => exact certificate.roots (List.mem_append_right _ member)
  | input _ member ih => exact certificate.inputs ih member

theorem Certificate.contains_iff_reachable {graph : Graph Key}
    (certificate : Certificate graph) (key : Key) :
    certificate.contains key = true ↔ Reachable graph key :=
  ⟨certificate.needed,certificate.reachable⟩

/-- Each newly explored identity is removed from a finite vocabulary. Pending
    duplicates can only shrink the worklist. This terminates without choosing
    an arbitrary analysis fuel; the result still passes an independent check. -/
private def visit (graph : Graph Key) (pending : List (Witness Key))
    (remaining : List Key) (trace : List (Witness Key)) : List (Witness Key) :=
  match pending with
  | [] => trace.reverse
  | witness :: rest =>
    if _fresh : witness.key ∈ remaining then
      let children := (graph.inputs witness.key).map fun key => Witness.mk key (some witness.key)
      visit graph (children ++ rest) (remaining.erase witness.key) (witness :: trace)
    else visit graph rest remaining trace
termination_by (remaining.length,pending.length)
decreasing_by
  · simp_wf
    apply Prod.Lex.left
    rw [List.length_erase_of_mem _fresh]
    have positive : 0 < remaining.length := List.length_pos_iff.mpr (List.ne_nil_of_mem _fresh)
    omega
  · simp_wf
    exact Prod.Lex.right _ (Nat.lt_succ_self _)

private def remember (known : Std.HashSet Key) (trace : List (Witness Key)) : Std.HashSet Key :=
  trace.foldl (fun seen witness => seen.insert witness.key) known

private theorem remember_contains (known : Std.HashSet Key) (trace : List (Witness Key))
    (key : Key) : (remember known trace).contains key =
      (known.contains key || (trace.map (·.key)).contains key) := by
  induction trace generalizing known with
  | nil => simp [remember]
  | cons first rest ih =>
    change (remember (known.insert first.key) rest).contains key = _
    rw [ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Std.HashSet.contains_insert,Bool.or_eq_true,List.map_cons,
      List.contains_cons,beq_iff_eq]
    constructor
    · rintro ((equal | old) | inside)
      · exact Or.inr (Or.inl equal.symm)
      · exact Or.inl old
      · exact Or.inr (Or.inr inside)
    · rintro (old | (equal | inside))
      · exact Or.inl (Or.inr old)
      · exact Or.inl (Or.inl equal.symm)
      · exact Or.inr inside

private theorem witnessed_append (graph : Graph Key) (known : Std.HashSet Key)
    (front suffix : List (Witness Key)) :
    witnessed graph known (front ++ suffix) =
      (witnessed graph known front && witnessed graph (remember known front) suffix) := by
  induction front generalizing known with
  | nil => simp [witnessed,remember]
  | cons first rest ih =>
    simp only [List.cons_append,witnessed]
    rw [ih]
    simp only [remember,List.foldl_cons,Bool.and_assoc]

private theorem witness_valid_congr (graph : Graph Key) (left right : Std.HashSet Key)
    (same : ∀ key, left.contains key = right.contains key) (witness : Witness Key) :
    witness.valid graph left = witness.valid graph right := by
  cases parent : witness.parent <;> simp only [Witness.valid,parent,same]

private theorem witnessed_push (graph : Graph Key) (trace : List (Witness Key))
    (witness : Witness Key) (prior : witnessed graph {} trace.reverse = true)
    (valid : witness.valid graph (Std.HashSet.ofList (trace.map (·.key))) = true) :
    witnessed graph {} (witness :: trace).reverse = true := by
  rw [List.reverse_cons,witnessed_append]
  simp only [prior,witnessed,Bool.true_and,Bool.and_true]
  rw [witness_valid_congr graph _ (Std.HashSet.ofList (trace.map (·.key)))]
  · exact valid
  · intro key
    simp [remember_contains,List.map_reverse]

omit [Hashable Key] in
private theorem universe_root (graph : Graph Key) {key : Key}
    (root : key ∈ graph.roots) : key ∈ graph.universe := by
  simp only [Graph.universe,List.mem_eraseDups,List.mem_append]
  exact Or.inl root

omit [Hashable Key] in
private theorem universe_input (graph : Graph Key) {key input : Key}
    (member : input ∈ graph.inputs key) : input ∈ graph.universe := by
  obtain ⟨⟨target,inputs⟩,edge,inside⟩ := List.mem_flatMap.mp member
  by_cases same : target = key
  · simp only [same,↓reduceIte] at inside
    simp only [Graph.universe,List.mem_eraseDups,List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨(target,inputs),edge,List.mem_cons_of_mem _ inside⟩)
  · simp only [same,↓reduceIte,List.not_mem_nil] at inside

private theorem valid_in_universe (graph : Graph Key) (known : Std.HashSet Key)
    (witness : Witness Key) (valid : witness.valid graph known = true) :
    witness.key ∈ graph.universe := by
  cases parent : witness.parent with
  | none =>
    apply universe_root graph
    simpa only [Witness.valid,parent,List.contains_iff_mem] using valid
  | some key =>
    apply universe_input graph (key := key)
    have valid := Bool.and_eq_true_iff.mp (show
      (known.contains key && (graph.inputs key).contains witness.key) = true by
        simpa only [Witness.valid,parent] using valid)
    exact List.contains_iff_mem.mp valid.2

private structure VisitInvariant (graph : Graph Key) (pending : List (Witness Key))
    (remaining : List Key) (trace : List (Witness Key)) : Prop where
  ordered : witnessed graph {} trace.reverse = true
  valid : ∀ witness ∈ pending,
    witness.valid graph (Std.HashSet.ofList (trace.map (·.key))) = true
  vocabulary : ∀ key ∈ graph.universe, key ∈ remaining ∨ key ∈ trace.map (·.key)
  roots : ∀ key ∈ graph.roots,
    key ∈ trace.map (·.key) ∨ key ∈ pending.map (·.key)
  inputs : ∀ key ∈ trace.map (·.key), ∀ input ∈ graph.inputs key,
    input ∈ trace.map (·.key) ∨ input ∈ pending.map (·.key)

private theorem witness_valid_mono (graph : Graph Key) (left right : Std.HashSet Key)
    (subset : ∀ key, left.contains key = true → right.contains key = true)
    (witness : Witness Key) (valid : witness.valid graph left = true) :
    witness.valid graph right = true := by
  cases parent : witness.parent with
  | none => simpa only [Witness.valid,parent] using valid
  | some previous =>
    have parts := Bool.and_eq_true_iff.mp (show
      (left.contains previous && (graph.inputs previous).contains witness.key) = true by
        simpa only [Witness.valid,parent] using valid)
    simp only [Witness.valid,parent,Bool.and_eq_true_iff]
    exact ⟨subset previous parts.1,parts.2⟩

omit [DecidableEq Key] [Hashable Key] in
private theorem cover_advance (first : Witness Key) (rest trace children : List (Witness Key))
    {key : Key} (covered : key ∈ trace.map (·.key) ∨ key ∈ (first :: rest).map (·.key)) :
    key ∈ (first :: trace).map (·.key) ∨ key ∈ (children ++ rest).map (·.key) := by
  simp only [List.map_cons,List.mem_cons,List.map_append,List.mem_append] at *
  obtain seen | (equal | pending) := covered
  · exact Or.inl (Or.inr seen)
  · exact Or.inl (Or.inl equal)
  · exact Or.inr (Or.inr pending)

private theorem VisitInvariant.advance {graph : Graph Key} {first : Witness Key}
    {rest trace : List (Witness Key)} {remaining : List Key}
    (state : VisitInvariant graph (first :: rest) remaining trace) :
    VisitInvariant graph
      ((graph.inputs first.key).map (fun key => Witness.mk key (some first.key)) ++ rest)
      (remaining.erase first.key) (first :: trace) := by
  let children := (graph.inputs first.key).map (fun key => Witness.mk key (some first.key))
  have extendValid : ∀ witness : Witness Key,
      witness.valid graph (Std.HashSet.ofList (trace.map (·.key))) = true →
      witness.valid graph (Std.HashSet.ofList ((first :: trace).map (·.key))) = true := by
    intro witness valid
    apply witness_valid_mono graph _ _ _ witness valid
    intro key present
    simp only [Std.HashSet.contains_ofList,List.contains_iff_mem] at *
    exact List.mem_cons_of_mem _ present
  constructor
  · exact witnessed_push graph trace first state.ordered (state.valid first (List.mem_cons_self))
  · intro witness member
    obtain child | old := List.mem_append.mp member
    · obtain ⟨key,input,rfl⟩ := List.mem_map.mp child
      simp only [Witness.valid,Bool.and_eq_true_iff,Std.HashSet.contains_ofList,
        List.contains_iff_mem,List.map_cons,List.mem_cons]
      exact ⟨Or.inl True.intro,input⟩
    · exact extendValid witness (state.valid witness (List.mem_cons_of_mem _ old))
  · intro key inVocabulary
    by_cases equal : key = first.key
    · exact Or.inr (by simp only [List.map_cons,List.mem_cons]; exact Or.inl equal)
    · obtain still | seen := state.vocabulary key inVocabulary
      · exact Or.inl ((List.mem_erase_of_ne equal).mpr still)
      · exact Or.inr (List.mem_cons_of_mem _ seen)
  · intro key root
    exact cover_advance first rest trace children (state.roots key root)
  · intro key seen input dependency
    obtain equal | prior := List.mem_cons.mp seen
    · subst key
      apply Or.inr
      rw [List.map_append]
      apply List.mem_append_left
      change input ∈ children.map (·.key)
      apply List.mem_map.mpr
      exact ⟨⟨input,some first.key⟩,List.mem_map.mpr ⟨input,dependency,rfl⟩,rfl⟩
    · exact cover_advance first rest trace children (state.inputs key prior input dependency)

omit [DecidableEq Key] [Hashable Key] in
private theorem cover_drop (first : Witness Key) (rest trace : List (Witness Key))
    (firstSeen : first.key ∈ trace.map (·.key)) {key : Key}
    (covered : key ∈ trace.map (·.key) ∨ key ∈ (first :: rest).map (·.key)) :
    key ∈ trace.map (·.key) ∨ key ∈ rest.map (·.key) := by
  simp only [List.map_cons,List.mem_cons] at covered
  obtain seen | (equal | pending) := covered
  · exact Or.inl seen
  · exact Or.inl (equal ▸ firstSeen)
  · exact Or.inr pending

private theorem VisitInvariant.skip {graph : Graph Key} {first : Witness Key}
    {rest trace : List (Witness Key)} {remaining : List Key}
    (state : VisitInvariant graph (first :: rest) remaining trace)
    (prior : first.key ∉ remaining) : VisitInvariant graph rest remaining trace := by
  have inVocabulary := valid_in_universe graph _ first (state.valid first (List.mem_cons_self))
  have firstSeen := (state.vocabulary first.key inVocabulary).resolve_left prior
  exact {
    ordered := state.ordered
    valid := fun witness member => state.valid witness (List.mem_cons_of_mem _ member)
    vocabulary := state.vocabulary
    roots := fun key root => cover_drop first rest trace firstSeen (state.roots key root)
    inputs := fun key seen input dependency =>
      cover_drop first rest trace firstSeen (state.inputs key seen input dependency)
  }

private theorem VisitInvariant.finish {graph : Graph Key}
    {trace : List (Witness Key)} {remaining : List Key}
    (state : VisitInvariant graph [] remaining trace) : check graph trace.reverse = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨state.ordered,?_⟩
  simp only [Graph.closed,Bool.and_eq_true_iff]
  constructor
  · apply List.all_eq_true.mpr
    intro key root
    have seen := (state.roots key root).resolve_right (by simp)
    simpa only [Std.HashSet.contains_ofList,List.contains_iff_mem,List.map_reverse,
      List.mem_reverse] using seen
  · apply List.all_eq_true.mpr
    intro key seen
    apply List.all_eq_true.mpr
    intro input dependency
    have keySeen : key ∈ trace.map (·.key) := by simpa only [List.map_reverse,List.mem_reverse] using seen
    have inputSeen := (state.inputs key keySeen input dependency).resolve_right (by simp)
    simpa only [Std.HashSet.contains_ofList,List.contains_iff_mem,List.map_reverse,
      List.mem_reverse] using inputSeen

private theorem visit_checked (graph : Graph Key) (pending : List (Witness Key))
    (remaining : List Key) (trace : List (Witness Key))
    (state : VisitInvariant graph pending remaining trace) :
    check graph (visit graph pending remaining trace) = true := by
  cases pending with
  | nil => simpa only [visit] using state.finish
  | cons first rest =>
    rw [visit]
    split
    · exact visit_checked graph _ _ _ state.advance
    · rename_i prior
      exact visit_checked graph _ _ _ (state.skip prior)
termination_by (remaining.length,pending.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | apply Prod.Lex.left
      rw [List.length_erase_of_mem ‹first.key ∈ remaining›]
      have positive : 0 < remaining.length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem ‹first.key ∈ remaining›)
      omega
    | apply Prod.Lex.right
      simp_all only [List.length_cons]
      omega

private theorem initialInvariant (graph : Graph Key) :
    VisitInvariant graph (graph.roots.map (fun key => Witness.mk key none)) graph.universe [] := by
  constructor
  · rfl
  · intro witness member
    obtain ⟨key,root,rfl⟩ := List.mem_map.mp member
    exact List.contains_iff_mem.mpr root
  · intro key member
    exact Or.inl member
  · intro key root
    right
    exact List.mem_map.mpr ⟨⟨key,none⟩,List.mem_map.mpr ⟨key,root,rfl⟩,rfl⟩
  · simp

/-- List-based traversal and independent checker, including the exact witness
    and parent chosen when several roots or edges reach the same key. -/
def closeReference (graph : Graph Key) : Option (Certificate graph) :=
  let trace := visit graph (graph.roots.map fun key => Witness.mk key none) graph.universe []
  if checked : check graph trace = true then
    some ⟨trace,checked,Std.HashSet.ofList (trace.map (·.key)),rfl⟩
  else none

/-- Accumulate from the last edge to the first. Prepending each input list
    preserves the physical edge order and keeps duplicates, even when the same
    destination occurs in several tuple fields. No hash-table iteration
    supplies the order of the visitor's pending work. -/
private def inputTable (edges : List (Key × List Key)) : Std.HashMap Key (List Key) :=
  edges.foldr (fun (target,inputs) table =>
    table.insert target (inputs ++ table.getD target [])) {}

private theorem inputTable_lookup (edges : List (Key × List Key)) (key : Key) :
    (inputTable edges).getD key [] =
      edges.flatMap (fun (target,inputs) => if target = key then inputs else []) := by
  induction edges with
  | nil => simp [inputTable]
  | cons edge rest ih =>
    obtain ⟨target,inputs⟩ := edge
    change ((inputTable rest).insert target (inputs ++ (inputTable rest).getD target [])).getD key [] = _
    rw [Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert]
    by_cases equal : target = key
    · subst target
      simp [ih]
    · simpa [equal,Std.HashMap.getD_eq_getD_getElem?] using ih

private def edgePairs (edges : List (Key × List Key)) : List (Key × Key) :=
  edges.flatMap fun (target,inputs) => inputs.map (target,·)

private theorem edgePairs_contains (graph : Graph Key) (parent key : Key) :
    (Std.HashSet.ofList (edgePairs graph.edges)).contains (parent,key) =
      (graph.inputs parent).contains key := by
  apply Bool.eq_iff_iff.mpr
  simp only [edgePairs,Std.HashSet.contains_ofList,List.contains_iff_mem,Graph.inputs]
  constructor
  · intro found
    obtain ⟨⟨target,inputs⟩,edge,inside⟩ := List.mem_flatMap.mp found
    obtain ⟨input,member,equal⟩ := List.mem_map.mp inside
    cases equal
    exact List.mem_flatMap.mpr ⟨(target,inputs),edge,by simpa using member⟩
  · intro found
    obtain ⟨⟨target,inputs⟩,edge,inside⟩ := List.mem_flatMap.mp found
    by_cases equal : target = parent
    · subst target
      have member : key ∈ inputs := by simpa using inside
      exact List.mem_flatMap.mpr ⟨(parent,inputs),edge,
        List.mem_map.mpr ⟨key,member,rfl⟩⟩
    · simp [equal] at inside

/-- The visitor needs ordered neighbors. The independent checker also asks
    for membership in the roots and in a parent's neighbors. Index all three
    queries directly from the original graph, never from the visitor's trace. -/
private structure GraphIndex (graph : Graph Key) where
  neighbors : Key → List Key
  root : Key → Bool
  edge : Key → Key → Bool
  neighbors_eq : ∀ key, neighbors key = graph.inputs key
  root_eq : ∀ key, root key = graph.roots.contains key
  edge_eq : ∀ parent key, edge parent key = (graph.inputs parent).contains key

private def GraphIndex.prepare (graph : Graph Key) : GraphIndex graph :=
  let adjacent := inputTable graph.edges
  let roots := Std.HashSet.ofList graph.roots
  let pairs := Std.HashSet.ofList (edgePairs graph.edges)
  { neighbors := fun key => adjacent.getD key []
    root := roots.contains
    edge := fun parent key => pairs.contains (parent,key)
    neighbors_eq := inputTable_lookup graph.edges
    root_eq := fun _ => Std.HashSet.contains_ofList
    edge_eq := edgePairs_contains graph }

/-- Use set removal for the termination measure. The pending list, the
    order of the children and the parent recorded by a visit are unchanged. -/
private def visitIndexed (neighbors : Key → List Key) (pending : List (Witness Key))
    (remaining : Std.HashSet Key) (trace : List (Witness Key)) : List (Witness Key) :=
  match pending with
  | [] => trace.reverse
  | witness :: rest =>
    if _fresh : witness.key ∈ remaining then
      let children := (neighbors witness.key).map fun key => Witness.mk key (some witness.key)
      visitIndexed neighbors (children ++ rest) (remaining.erase witness.key) (witness :: trace)
    else visitIndexed neighbors rest remaining trace
termination_by (remaining.size,pending.length)
decreasing_by
  · apply Prod.Lex.left
    rw [Std.HashSet.size_erase,ite_eq_left _fresh]
    have present := Std.HashSet.mem_toList.mpr _fresh
    have positive := List.length_pos_iff.mpr (List.ne_nil_of_mem present)
    rw [Std.HashSet.length_toList] at positive
    omega
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

omit [Hashable Key] in
private theorem nodup_universe (graph : Graph Key) : graph.universe.Nodup := by
  let rec dedup (items : List Key) : items.eraseDups.Nodup := by
    cases items with
    | nil => simp
    | cons first rest =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨?_,dedup _⟩
      intro member
      have selected := (List.mem_filter.mp (List.mem_eraseDups.mp member)).2
      simp at selected
  termination_by items.length
  decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ _)
  exact dedup _

private theorem visitIndexed_eq (graph : Graph Key) (index : GraphIndex graph)
    (pending trace : List (Witness Key)) (remaining : List Key) (indexed : Std.HashSet Key)
    (unique : remaining.Nodup) (members : ∀ key, key ∈ indexed ↔ key ∈ remaining) :
    visitIndexed index.neighbors pending indexed trace = visit graph pending remaining trace := by
  cases pending with
  | nil => rw [visitIndexed,visit]
  | cons first rest =>
    by_cases fresh : first.key ∈ remaining
    · have present := (members _).mpr fresh
      rw [visitIndexed,visit,dite_eq_left present,dite_eq_left fresh,index.neighbors_eq]
      apply visitIndexed_eq graph index _ _ _ _ (unique.erase _)
      intro key
      rw [Std.HashSet.mem_erase,unique.mem_erase_iff,members]
      constructor
      · rintro ⟨different,member⟩
        exact ⟨Ne.symm (beq_eq_false_iff_ne.mp different),member⟩
      · rintro ⟨different,member⟩
        exact ⟨beq_eq_false_iff_ne.mpr different.symm,member⟩
    · have absent := fun h => fresh ((members _).mp h)
      rw [visitIndexed,visit,dite_eq_right absent,dite_eq_right fresh]
      exact visitIndexed_eq graph index _ _ _ _ unique members
termination_by (remaining.length,pending.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | apply Prod.Lex.left
      rw [List.length_erase_of_mem ‹first.key ∈ remaining›]
      have positive := List.length_pos_iff.mpr (List.ne_nil_of_mem ‹first.key ∈ remaining›)
      omega
    | exact Prod.Lex.right _ (Nat.lt_succ_self _)

private def GraphIndex.witnessesValid {graph : Graph Key} (index : GraphIndex graph) :
    Std.HashSet Key → List (Witness Key) → Bool
  | _,[] => true
  | known,witness :: rest =>
    let valid := match witness.parent with
      | none => index.root witness.key
      | some parent => known.contains parent && index.edge parent witness.key
    valid && index.witnessesValid (known.insert witness.key) rest

private theorem GraphIndex.witnessed_eq {graph : Graph Key} (index : GraphIndex graph)
    (known : Std.HashSet Key) (trace : List (Witness Key)) :
    index.witnessesValid known trace = witnessed graph known trace := by
  induction trace generalizing known with
  | nil => rfl
  | cons first rest ih =>
    cases parent : first.parent <;>
      simp only [GraphIndex.witnessesValid,witnessed,Witness.valid,parent,index.root_eq,index.edge_eq,ih]

private def GraphIndex.checkTrace {graph : Graph Key} (index : GraphIndex graph)
    (trace : List (Witness Key)) (live : List Key) (members : Std.HashSet Key) : Bool :=
  index.witnessesValid {} trace &&
    (graph.roots.all members.contains && live.all fun key => (index.neighbors key).all members.contains)

private theorem GraphIndex.check_eq {graph : Graph Key} (index : GraphIndex graph)
    (trace : List (Witness Key)) :
    index.checkTrace trace (trace.map (·.key)) (Std.HashSet.ofList (trace.map (·.key))) =
      check graph trace := by
  simp only [GraphIndex.checkTrace,GraphIndex.witnessed_eq,index.neighbors_eq,check,Graph.closed]

private def GraphIndex.certify {graph : Graph Key} (index : GraphIndex graph)
    (trace : List (Witness Key)) : Option (Certificate graph) :=
  let live := trace.map (·.key)
  let members := Std.HashSet.ofList live
  if checked : index.checkTrace trace live members = true then
    some ⟨trace,(index.check_eq trace).symm.trans checked,members,rfl⟩
  else none

private theorem GraphIndex.certify_eq {graph : Graph Key} (index : GraphIndex graph)
    (trace : List (Witness Key)) :
    index.certify trace =
      if checked : check graph trace = true then
        some ⟨trace,checked,Std.HashSet.ofList (trace.map (·.key)),rfl⟩
      else none := by
  by_cases checked : check graph trace = true <;> simp [GraphIndex.certify,index.check_eq,checked]

def close (graph : Graph Key) : Option (Certificate graph) :=
  let index := GraphIndex.prepare graph
  -- Only membership matters for this set. The ordered worklist starts at
  -- the original roots and always expands the original ordered neighbors.
  let keys := graph.roots ++ graph.edges.flatMap (fun (target,inputs) => target :: inputs)
  let trace := visitIndexed index.neighbors (graph.roots.map fun key => Witness.mk key none)
    (Std.HashSet.ofList keys) []
  index.certify trace

/-- Equality of the entire production result, including trace order, parent
    choices, membership representation and rejection by the independent
    check. Repeated edges, duplicate roots and isolated cycles are allowed. -/
theorem close_eq_reference (graph : Graph Key) : close graph = closeReference graph := by
  dsimp only [close,closeReference]
  rw [visitIndexed_eq graph (GraphIndex.prepare graph) _ _ graph.universe _ (nodup_universe graph)]
  · exact GraphIndex.certify_eq _ _
  · intro key
    simp [Graph.universe]

/-- The production visitor always passes the independent checker on a finite
    graph. A rejected or exhausted approximation is never accepted as closure. -/
theorem close_succeeds (graph : Graph Key) : ∃ certificate, close graph = some certificate := by
  have accepted := visit_checked graph _ _ _ (initialInvariant graph)
  rw [close_eq_reference]
  unfold closeReference
  simp only [accepted,↓reduceDIte]
  exact ⟨_,rfl⟩

theorem close_ne_none (graph : Graph Key) : close graph ≠ none := by
  obtain ⟨certificate,equal⟩ := close_succeeds graph
  simp [equal]

/-- `none` marks a mandatory row whose evaluation must remain. A pure copy
    carries its target identity. The target of a mandatory row is not thereby
    made a read root. Production tuple formatting calls this selector. -/
def project {graph : Graph Key} (certificate : Certificate graph)
    {α : Type} (rows : List α) (key : α → Option Key) : List α :=
  rows.filter fun row => match key row with
    | none => true
    | some target => certificate.contains target

theorem project_mem_iff {graph : Graph Key} (certificate : Certificate graph)
    {α : Type} (rows : List α) (key : α → Option Key) (row : α) :
    row ∈ project certificate rows key ↔ row ∈ rows ∧
      match key row with
      | none => True
      | some target => Reachable graph target := by
  simp only [project,List.mem_filter]
  cases selected : key row <;> simp [certificate.contains_iff_reachable]

theorem retained_some_needed {graph : Graph Key} (certificate : Certificate graph)
    {α : Type} (rows : List α) (key : α → Option Key) {row : α} {target : Key}
    (retained : row ∈ project certificate rows key) (copy : key row = some target) :
    Reachable graph target := by
  have needed := ((project_mem_iff certificate rows key row).mp retained).2
  simpa only [copy] using needed

def select {graph : Graph Key} (certificate : Certificate graph)
    {α : Type} (rows : List (Key × α)) : List (Key × α) :=
  project certificate rows (fun row => some row.1)

theorem select_mem_iff {graph : Graph Key} (certificate : Certificate graph)
    {α : Type} (rows : List (Key × α)) (row : Key × α) :
    row ∈ select certificate rows ↔ row ∈ rows ∧ Reachable graph row.1 :=
  project_mem_iff certificate rows (fun row => some row.1) row

/-- Commit precomputed right-hand-side values. `read` is fixed for the entire
    tuple: it does not receive the progressively updated binding environment. -/
def commit {Row Value : Type} (target : Row → Key) (read : Row → Value) :
    List Row → (Key → Value) → Key → Value
  | [],env => env
  | row :: rest,env =>
    commit target read rest (fun key => if key = target row then read row else env key)

omit [Hashable Key] in
theorem commit_congr_at {Row Value : Type} (target : Row → Key) (read : Row → Value)
    (rows : List Row) (left right : Key → Value) (key : Key)
    (equal : left key = right key) :
    commit target read rows left key = commit target read rows right key := by
  induction rows generalizing left right with
  | nil => exact equal
  | cons row rest ih =>
    apply ih
    split <;> simp_all

omit [Hashable Key] in
theorem commit_filter_at {Row Value : Type} (target : Row → Key) (read : Row → Value)
    (rows : List Row) (keep : Row → Bool) (env : Key → Value) (key : Key)
    (preserves : ∀ row ∈ rows, target row = key → keep row = true) :
    commit target read (rows.filter keep) env key = commit target read rows env key := by
  induction rows generalizing env with
  | nil => rfl
  | cons row rest ih =>
    have tail : ∀ next ∈ rest, target next = key → keep next = true := by
      intro next member
      exact preserves next (List.mem_cons_of_mem _ member)
    by_cases kept : keep row = true
    · simp only [List.filter_cons,kept,↓reduceIte,commit]
      exact ih _ tail
    · have different : key ≠ target row := by
        intro equal
        exact kept (preserves row (List.mem_cons_self) equal.symm)
      simp only [List.filter_cons,kept,Bool.false_eq_true,↓reduceIte,commit]
      rw [ih env tail]
      apply commit_congr_at
      simp [different]

/-- Projection preserves every demanded binding even in a tuple containing
    mandatory rows. Pure-row metadata must name the row's actual target.
    Mandatory rows remain in order; this theorem does not model their effects. -/
theorem project_commit_at {graph : Graph Key} (certificate : Certificate graph)
    {Row Value : Type} (rows : List Row) (keyOf : Row → Option Key)
    (target : Row → Key) (read : Row → Value) (env : Key → Value) {observed : Key}
    (metadata : ∀ row key, keyOf row = some key → target row = key)
    (demanded : Reachable graph observed) :
    commit target read (project certificate rows keyOf) env observed =
      commit target read rows env observed := by
  apply commit_filter_at
  intro row _ equal
  cases selected : keyOf row with
  | none => rfl
  | some targetKey =>
    have identity := metadata row targetKey selected
    have : targetKey = observed := identity.symm.trans equal
    simpa only [this] using certificate.reachable demanded

/-- A parallel copy reads all sources from the original environment, including
    swaps and repeated targets. Selecting fields never turns it into a sequence
    of assignments that reads an earlier field's newly written value. -/
def parallel {Value : Type} (env : Key → Value)
    (rows : List (Key × Source Key Value)) : Key → Value :=
  commit Prod.fst (fun row => row.2.eval env) rows env

theorem select_parallel_at {graph : Graph Key} (certificate : Certificate graph)
    {Value : Type} (env : Key → Value) (rows : List (Key × Source Key Value))
    {key : Key} (demanded : Reachable graph key) :
    parallel env (select certificate rows) key = parallel env rows key := by
  apply project_commit_at certificate rows (fun row => some row.1) Prod.fst
    (fun row => row.2.eval env) env
  · intro row target equal
    exact Option.some.inj equal
  · exact demanded

/-- The effectful/non-copy rows are neither removed nor reordered. Their
    targets are not promoted to roots to justify keeping those evaluations. -/
theorem project_mandatory {graph : Graph Key} (certificate : Certificate graph)
    {Row : Type} (rows : List Row) (keyOf : Row → Option Key) :
    (project certificate rows keyOf).filter (fun row => (keyOf row).isNone) =
      rows.filter (fun row => (keyOf row).isNone) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases selected : keyOf row with
    | none => simpa [project,List.filter_cons,selected] using congrArg (List.cons row) ih
    | some target =>
      by_cases kept : certificate.contains target = true
      · simpa [project,List.filter_cons,selected,kept] using ih
      · simpa [project,List.filter_cons,selected,kept] using ih

end Decompiler.Reading.CopyDemand
