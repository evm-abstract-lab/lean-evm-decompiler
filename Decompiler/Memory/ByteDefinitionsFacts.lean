import Decompiler.Memory.ByteDefinitions

namespace Decompiler.MemoryBytes.ByteDefinitions

theorem definesSaved_iff (published : Published) (site : Nat) :
    published.definesSaved site = true ↔ ∃ value, (site,value) ∈ published.captures := by
  simp only [Published.definesSaved,List.any_eq_true]
  constructor
  · rintro ⟨⟨pc,value⟩,member,same⟩
    have equal : pc = site := by simpa using same
    subst pc
    exact ⟨value,member⟩
  · rintro ⟨value,member⟩
    exact ⟨(site,value),member,by simp⟩

theorem definesCall_iff (published : Published) (site : Nat) :
    published.definesCall site = true ↔ ∃ offset capacity, (site,offset,capacity) ∈ published.calls := by
  simp only [Published.definesCall,List.any_eq_true]
  constructor
  · rintro ⟨⟨pc,offset,capacity⟩,member,same⟩
    have equal : pc = site := by simpa using same
    subst pc
    exact ⟨offset,capacity,member⟩
  · rintro ⟨offset,capacity,member⟩
    exact ⟨(site,offset,capacity),member,by simp⟩

theorem savedClosed_root {published : Published} (closed : savedClosed published = true)
    {pc : Nat} {value : Value} (root : (pc,value) ∈ published.roots)
    {site : Nat} (reference : site ∈ value.savedSites) :
    ∃ definition, (site,definition) ∈ published.captures := by
  simp only [savedClosed,List.all_eq_true] at closed
  exact (definesSaved_iff published site).mp (closed (pc,value) root site reference)

/-- Actual transitive saved-name references in the published values. The
    second constructor follows a real RHS in the final capture table. -/
inductive SavedPath (published : Published) (root : Value) : Nat → Prop
  | direct {site : Nat} (reference : site ∈ root.savedSites) : SavedPath published root site
  | next {site target : Nat} {definition : Value}
      (path : SavedPath published root site)
      (defined : (site,definition) ∈ published.captures)
      (reference : target ∈ definition.savedSites) : SavedPath published root target

/-- Checking all RHSs makes recursive dependency closure explicit: every
    node reached from a published root has a final capture definition. This
    is absence of dangling names, not a claim of acyclicity or availability. -/
theorem savedClosed_path {published : Published} (closed : savedClosed published = true)
    {pc : Nat} {value : Value} (root : (pc,value) ∈ published.roots)
    {site : Nat} (path : SavedPath published value site) :
    ∃ definition, (site,definition) ∈ published.captures := by
  cases path with
  | direct reference => exact savedClosed_root closed root reference
  | @next site target definition path defined reference =>
    apply savedClosed_root closed (pc := site) (value := definition) _ reference
    simp only [Published.roots,List.mem_append]
    exact Or.inr defined

theorem definitionsClosed_saved_path {source : ByteArray} {lines : Array SSA.Line}
    {published : Published} (checked : definitionsClosed source lines published = true)
    {pc : Nat} {value : Value} (root : (pc,value) ∈ published.roots)
    {site : Nat} (path : SavedPath published value site) :
    ∃ definition, (site,definition) ∈ published.captures := by
  simp only [definitionsClosed,Bool.and_eq_true] at checked
  exact savedClosed_path checked.1.1 root path

/-- Unpack the executable call check into the actual source instruction and
    both unchanged stack operands. In particular, neither an arbitrary source
    PC nor an inferred shorter returned length can define this call window. -/
theorem validCall_info {source : ByteArray} {rows : Std.HashMap Nat SSA.Line}
    {site : Nat} {offset capacity : Expr}
    (checked : validCall source rows (site,offset,capacity) = true) :
    ∃ row index, rows[site]? = some row ∧ row.pc = site ∧
      source[site]? = some row.instruction.opcode ∧
      Graph.callOutputIndex? row.instruction.opcode = some index ∧
      (row.inputs[index]?).map Expr.ref = some offset ∧
      (row.inputs[index+1]?).map Expr.ref = some capacity := by
  cases rowAt : rows[site]? with
  | none => simp [validCall,rowAt] at checked
  | some row =>
    cases indexAt : Graph.callOutputIndex? row.instruction.opcode with
    | none => simp [validCall,rowAt,indexAt] at checked
    | some index =>
      simp only [validCall,rowAt,indexAt,Bool.and_eq_true,beq_iff_eq,
        decide_eq_true_eq] at checked
      exact ⟨row,index,rfl,checked.1.1,checked.1.2,indexAt,
        checked.2.1,checked.2.2⟩

/-- Every required return-buffer name resolves to a source-validated public
    CALL definition. Merely retaining a private context's call site cannot
    satisfy this theorem. -/
theorem definitionsClosed_call {source : ByteArray} {lines : Array SSA.Line}
    {published : Published} (checked : definitionsClosed source lines published = true)
    {owner : Option Nat} {value : Value} (root : (owner,value) ∈ published.values)
    {site : Nat} (reference : site ∈ requiredCalls source owner value) :
    ∃ offset capacity, (site,offset,capacity) ∈ published.calls ∧
      validCall source (sourceRows lines) (site,offset,capacity) = true := by
  simp only [definitionsClosed,Bool.and_eq_true] at checked
  have closed := checked.1.2
  simp only [callsClosed,List.all_eq_true] at closed
  obtain ⟨offset,capacity,defined⟩ :=
    (definesCall_iff published site).mp (closed (owner,value) root site reference)
  have metadata := checked.2
  simp only [metadataValid,Bool.and_eq_true,List.all_eq_true] at metadata
  exact ⟨offset,capacity,defined,metadata.1.2 (site,offset,capacity) defined⟩

theorem definitionsClosed_size {source : ByteArray} {lines : Array SSA.Line}
    {published : Published} (checked : definitionsClosed source lines published = true)
    {sample : Nat × Nat} (member : sample ∈ published.returnDataSizes) :
    validSize source (sourceRows lines) published sample = true := by
  simp only [definitionsClosed,Bool.and_eq_true] at checked
  have metadata := checked.2
  simp only [metadataValid,Bool.and_eq_true,List.all_eq_true] at metadata
  exact metadata.2 sample member

end Decompiler.MemoryBytes.ByteDefinitions
