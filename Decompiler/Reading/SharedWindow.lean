import Decompiler.Reading.LayoutFacts

namespace Decompiler.Reading.SharedWindow

open MemoryBytes ByteLift LayoutFacts

/-- A finite shared placement prefix followed by one lazy write suffix.
    Query operands are selected by the same original condition. In particular,
    a missing suffix is no write, not a zero-length write with a new extent. -/
structure View where
  condition : Expr
  background : Value
  common : List Block
  yesStart : Expr
  yesSize : Expr
  yesWrites : List Block
  noStart : Expr
  noSize : Expr
  noWrites : List Block
  deriving Repr, DecidableEq, Inhabited

def View.resolve (view : View) (yes : Bool) : Window :=
  { background := view.background
    blocks := view.common ++ (if yes then view.yesWrites else view.noWrites)
    start := if yes then view.yesStart else view.noStart
    size := if yes then view.yesSize else view.noSize }

/-- The condition is evaluated once. The selected query operands and selected
    write suffix retain the ordinary bounded-window evaluation convention. -/
def View.eval (view : View) (env : Environment) : Option Sequence := do
  let word ← view.condition.eval env.words
  (view.resolve (if word.toNat == 0 then false else true)).fallback env

/-- Number of printed lazy choices that reuse the selected condition. This
    is distinct from the single source-expression dependency in `inputs`:
    multiple uses must refer to one existing or newly emitted binding. -/
def View.choiceUses (view : View) : Nat :=
  (if view.yesStart == view.noStart then 0 else 1) +
  (if view.yesSize == view.noSize then 0 else 1) +
  (if view.yesWrites.isEmpty && view.noWrites.isEmpty then 0 else 1)

def splitCommon : List Block → List Block → List Block × List Block × List Block
  | left :: ls,right :: rs =>
      if left == right then
        let (common,yes,no) := splitCommon ls rs
        (left :: common,yes,no)
      else ([],left :: ls,right :: rs)
  | left,right => ([],left,right)

theorem splitCommon_restore (left right : List Block) :
    left = (splitCommon left right).1 ++ (splitCommon left right).2.1 ∧
    right = (splitCommon left right).1 ++ (splitCommon left right).2.2 := by
  induction left generalizing right with
  | nil => simp [splitCommon]
  | cons head rest ih =>
    cases right with
    | nil => simp [splitCommon]
    | cons other tail =>
      simp only [splitCommon]
      split
      · rename_i same
        simp only [beq_iff_eq] at same
        subst other
        have previous := ih tail
        simpa only [List.cons_append,List.cons.injEq,true_and] using previous
      · simp

/-- This projection never asks the legacy formatter to print an image or a
    fresh source read inside a suffix expression. Captured data stays lazy
    and can be shown directly inside its selected list of placements. -/
def plain : Value → Bool
  | .empty => true
  | .word value | .byte value | .zero value | .saved _ value | .region _ value => ByteQuery.scalarTotal value
  | .concat left right => plain left && plain right
  | .slice bytes offset size => plain bytes && ByteQuery.scalarTotal offset && ByteQuery.scalarTotal size
  | .select condition yes no => ByteQuery.scalarTotal condition && plain yes && plain no
  | _ => false

def suffixPrintable (blocks : List Block) : Bool :=
  blocks.all fun block => ByteQuery.scalarTotal block.start && plain block.data

/-- Only structurally equal immutable prefixes are shared. The additional
    printable/total checks restrict when the view is useful; semantic recovery
    below depends solely on exact reconstruction of each selected window. -/
def extract? : Plan → Option View
  | .select condition (.fallback yes) (.fallback no) =>
      if yes.background == no.background then
        let (common,yesWrites,noWrites) := splitCommon yes.blocks no.blocks
        if !common.isEmpty && ByteQuery.scalarTotal condition &&
            ByteQuery.scalarTotal yes.start && ByteQuery.scalarTotal yes.size &&
            ByteQuery.scalarTotal no.start && ByteQuery.scalarTotal no.size &&
            suffixPrintable yesWrites && suffixPrintable noWrites then
          some ⟨condition,yes.background,common,yes.start,yes.size,yesWrites,
            no.start,no.size,noWrites⟩
        else none
      else none
  | _ => none

theorem extract_resolve (condition : Expr) (yes no : Window) (view : View)
    (found : extract? (.select condition (.fallback yes) (.fallback no)) = some view) :
    view.condition = condition ∧ view.resolve true = yes ∧ view.resolve false = no := by
  simp only [extract?] at found
  split at found
  · rename_i same
    simp only [beq_iff_eq] at same
    split at found
    · have equal := Option.some.inj found
      subst view
      have restored := splitCommon_restore yes.blocks no.blocks
      constructor
      · rfl
      constructor
      · cases yes with
        | mk background blocks start size =>
          simpa only [View.resolve,↓reduceIte] using
            congrArg (fun placements : List Block =>
              ({background,blocks := placements,start,size} : Window)) restored.1.symm
      · cases no with
        | mk background blocks start size =>
          simpa only [View.resolve,Bool.false_eq_true,↓reduceIte,same] using
            congrArg (fun placements : List Block =>
              ({background,blocks := placements,start,size} : Window)) restored.2.symm
    · contradiction
  · contradiction

theorem extract_eval (env : Environment) (plan : Plan) (view : View)
    (found : extract? plan = some view) : view.eval env = plan.eval env := by
  cases plan with
  | select condition yes no =>
    cases yes with
    | fallback yesWindow =>
      cases no with
      | fallback noWindow =>
        have restored := extract_resolve condition yesWindow noWindow view found
        simp only [View.eval,restored.1,Plan.eval]
        cases computed : condition.eval env.words with
        | none => rfl
        | some word =>
          by_cases zero : word.toNat = 0
          · simp [zero,restored.2.2]
          · simp [zero,restored.2.1]
      | value | concat | slice | select | guarded => simp [extract?] at found
    | value | concat | slice | select | guarded => simp [extract?] at found
  | value | concat | slice | guarded | fallback => simp [extract?] at found

/-- Inputs for the actual immutable projection. Their multiplicity follows
    the shared prefix once; both lazy alternatives retain all dependencies. -/
structure Inputs where
  exprs : List Expr := []
  values : List Value := []

def Inputs.savedSites (inputs : Inputs) : List Nat := inputs.values.flatMap Value.savedSites
def Inputs.sourceSites (inputs : Inputs) : List Nat := inputs.values.flatMap Value.sourceSites
def Inputs.regionRefs (inputs : Inputs) : List RegionRef := inputs.values.flatMap Value.regionRefs

private def queryExprs (yes no : Expr) : List Expr := if yes == no then [yes] else [yes,no]

private def blockExprs (block : Block) : List Expr := block.start :: block.data.exprs

def View.inputs (view : View) : Inputs :=
  {exprs := view.condition :: (queryExprs view.yesStart view.noStart ++
      queryExprs view.yesSize view.noSize ++ view.background.exprs ++
      view.common.flatMap blockExprs ++ view.yesWrites.flatMap blockExprs ++
      view.noWrites.flatMap blockExprs)
   values := view.background :: (view.common.map Block.data ++
      view.yesWrites.map Block.data ++ view.noWrites.map Block.data)}

/-- Rendering, scalar DAG counting and final def-use closure use one view.
    This changes multiplicity only; it does not remove a dependency hidden in
    an exceptional or unselected alternative. Bounds still use the full Plan. -/
def presentation : Plan → Inputs
  | .value bytes => ⟨bytes.exprs,[bytes]⟩
  | .fallback window => ⟨window.source.exprs,[window.source]⟩
  | .concat left right =>
      let a := presentation left
      let b := presentation right
      ⟨a.exprs ++ b.exprs,a.values ++ b.values⟩
  | .slice bytes offset size =>
      let input := presentation bytes
      {input with exprs := input.exprs ++ [offset,size]}
  | plan@(.select condition yes no) =>
      match extract? plan with
      | some view => view.inputs
      | none =>
        let a := presentation yes
        let b := presentation no
        ⟨condition :: (a.exprs ++ b.exprs),a.values ++ b.values⟩
  | .guarded tests yes no =>
      let a := presentation yes
      let b := presentation no
      ⟨tests.flatMap Test.exprs ++ a.exprs ++ b.exprs,
        tests.flatMap Test.values ++ a.values ++ b.values⟩

def presentationExprs (plan : Plan) : List Expr := (presentation plan).exprs

private theorem queryExprs_mem (expression yes no : Expr) :
    expression ∈ queryExprs yes no ↔ expression = yes ∨ expression = no := by
  unfold queryExprs
  split
  · rename_i same
    simp only [beq_iff_eq] at same
    simp [same]
  · simp

private theorem image_exprs_mem (expression : Expr) (blocks : List Block) (background : Value) :
    expression ∈ (blocks.foldl (fun previous block => block.write previous) background).exprs ↔
      expression ∈ background.exprs ∨ expression ∈ blocks.flatMap blockExprs := by
  induction blocks generalizing background with
  | nil => simp
  | cons block rest ih =>
      rw [List.foldl_cons,ih]
      simp [Block.write,Value.exprs,blockExprs,or_assoc,or_left_comm]

private theorem window_exprs_mem (expression : Expr) (window : Window) :
    expression ∈ window.source.exprs ↔ expression = window.start ∨ expression = window.size ∨
      expression ∈ window.background.exprs ∨ expression ∈ window.blocks.flatMap blockExprs := by
  simp [Window.source,Window.image,Value.exprs,image_exprs_mem,or_assoc,or_comm]

theorem View.inputs_exprs_mem (expression : Expr) (view : View) :
    expression ∈ view.inputs.exprs ↔ expression = view.condition ∨
      expression ∈ (view.resolve true).source.exprs ∨
      expression ∈ (view.resolve false).source.exprs := by
  simp [View.inputs,queryExprs_mem,window_exprs_mem,View.resolve,or_assoc,or_left_comm]

theorem presentationExprs_mem (expression : Expr) (plan : Plan) :
    expression ∈ presentationExprs plan ↔ expression ∈ plan.exprs := by
  unfold presentationExprs
  induction plan with
  | value | fallback => rfl
  | concat left right ih jh => simpa only [presentation,Plan.exprs,List.mem_append] using or_congr ih jh
  | slice bytes offset size ih => simpa only [presentation,Plan.exprs,List.mem_append] using or_congr ih (Iff.rfl)
  | guarded tests yes no ih jh =>
      simp only [presentation,Plan.exprs,List.mem_append,ih,jh]
  | select condition yes no ih jh =>
      cases found : extract? (.select condition yes no) with
      | none => simp only [presentation,found,Plan.exprs,List.mem_cons,List.mem_append,ih,jh]
      | some view =>
        cases yes <;> cases no <;> try {simp [extract?] at found}
        rename_i first second
        have restored := extract_resolve condition first second view found
        simp only [presentation,found,View.inputs_exprs_mem,restored.1,restored.2.1,restored.2.2,
          Plan.exprs,List.mem_cons,List.mem_append]

private theorem image_sites {α : Type} (sites : Value → List α)
    (write : ∀ (block : Block) (previous : Value), sites (block.write previous) = sites previous ++ sites block.data)
    (blocks : List Block) (background : Value) :
    sites (blocks.foldl (fun previous block => block.write previous) background) =
      sites background ++ blocks.flatMap (fun block => sites block.data) := by
  induction blocks generalizing background with
  | nil => simp
  | cons block rest ih =>
      rw [List.foldl_cons,ih,write]
      simp only [List.flatMap_cons,List.append_assoc]

private theorem window_sites {α : Type} (sites : Value → List α)
    (write : ∀ (block : Block) (previous : Value), sites (block.write previous) = sites previous ++ sites block.data)
    (slice : ∀ previous start size, sites (.imageSlice previous start size) = sites previous)
    (window : Window) : sites window.source = sites window.background ++
      window.blocks.flatMap (fun block => sites block.data) := by
  rw [Window.source,slice,Window.image,image_sites sites write]

private theorem view_sites_mem {α : Type} (sites : Value → List α)
    (write : ∀ (block : Block) (previous : Value), sites (block.write previous) = sites previous ++ sites block.data)
    (slice : ∀ previous start size, sites (.imageSlice previous start size) = sites previous)
    (site : α) (view : View) :
    site ∈ view.inputs.values.flatMap sites ↔
      site ∈ sites (view.resolve true).source ∨ site ∈ sites (view.resolve false).source := by
  simp [View.inputs,window_sites sites write slice,View.resolve,
    List.flatMap_map,or_assoc,or_left_comm]

private theorem presentation_sites_mem {α : Type} (sites : Value → List α)
    (write : ∀ (block : Block) (previous : Value), sites (block.write previous) = sites previous ++ sites block.data)
    (slice : ∀ previous start size, sites (.imageSlice previous start size) = sites previous)
    (site : α) (plan : Plan) :
    site ∈ (presentation plan).values.flatMap sites ↔ site ∈ plan.values.flatMap sites := by
  induction plan with
  | value | fallback => rfl
  | concat left right ih jh =>
      simp only [presentation,Plan.values,List.flatMap_append,List.mem_append,ih,jh]
  | slice bytes offset size ih => exact ih
  | guarded tests yes no ih jh =>
      simp only [presentation,Plan.values,List.flatMap_append,List.mem_append,ih,jh]
  | select condition yes no ih jh =>
      cases found : extract? (.select condition yes no) with
      | none =>
          simp only [presentation,found,Plan.values,List.flatMap_append,List.mem_append,ih,jh]
      | some view =>
          cases yes <;> cases no <;> try {simp [extract?] at found}
          rename_i first second
          have restored := extract_resolve condition first second view found
          simp only [presentation,found,view_sites_mem sites write slice,restored.2.1,restored.2.2,
            Plan.values,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append]

theorem presentationSavedSites_mem (site : Nat) (plan : Plan) :
    site ∈ (presentation plan).savedSites ↔ site ∈ plan.savedSites :=
  presentation_sites_mem Value.savedSites (fun _ _ => rfl) (fun _ _ _ => rfl) site plan

theorem presentationSourceSites_mem (site : Nat) (plan : Plan) :
    site ∈ (presentation plan).sourceSites ↔ site ∈ plan.sourceSites :=
  presentation_sites_mem Value.sourceSites (fun _ _ => rfl) (fun _ _ _ => rfl) site plan

theorem presentationRegionRefs_mem (reference : RegionRef) (plan : Plan) :
    reference ∈ (presentation plan).regionRefs ↔ reference ∈ plan.regionRefs :=
  presentation_sites_mem Value.regionRefs (fun _ _ => rfl) (fun _ _ _ => rfl) reference plan

end Decompiler.Reading.SharedWindow
