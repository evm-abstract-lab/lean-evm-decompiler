import Decompiler.Reading.ByteLift
import Decompiler.Memory.ByteNormalizeFacts

namespace Decompiler.Reading.ByteLift

open EvmSemantics MemoryBytes

private def wordValue (env : Environment) (expression : Expr) : UInt256 :=
  (expression.eval env.words).getD (UInt256.ofNat 0)

private def byteValue (env : Environment) (value : Value) : Sequence :=
  (value.eval env).getD (Sequence.zero 0)

private def blockValue (env : Environment) (block : Block) : EvaluatedBlock :=
  ⟨(wordValue env block.start).toNat,block.words,byteValue env block.data⟩

private def blockTotal (block : Block) : Bool :=
  ByteQuery.scalarTotal block.start && ByteQuery.total block.data &&
    (!block.words || ByteQuery.wordSized block.data)

private def Ready (env : Environment) (block : Block) : Prop :=
  block.start.eval env.words = some (wordValue env block.start) ∧
  block.data.eval env = some (byteValue env block.data) ∧
  (block.words = true → (byteValue env block.data).size%32 = 0)

private theorem ready_of_total (env : Environment) (block : Block)
    (total : blockTotal block = true) : Ready env block := by
  simp only [blockTotal,Bool.and_eq_true] at total
  obtain ⟨start,hs⟩ := ByteQuery.scalarTotal_sound env.words block.start total.1.1
  obtain ⟨data,hd⟩ := ByteQuery.total_sound env block.data total.1.2
  refine ⟨by simp [wordValue,hs],by simp [byteValue,hd],?_⟩
  intro words
  have sized : ByteQuery.wordSized block.data = true := by simpa [words] using total.2
  simpa [byteValue,hd] using ByteQuery.wordSized_sound block.data sized hd

private theorem fold_total (blocks : List Block) (background : Value) :
    ByteQuery.total (blocks.foldl (fun old block => block.write old) background) =
      (ByteQuery.total background && blocks.all blockTotal) := by
  induction blocks generalizing background with
  | nil => simp
  | cons block rest ih =>
    rw [List.foldl_cons,ih]
    simp only [List.all_cons,Block.write,ByteQuery.total,blockTotal]
    simp only [Bool.and_assoc]

private def writeAll (blocks : List EvaluatedBlock) (background : Sequence) : Sequence :=
  blocks.foldl (fun old block => old.imageWrite block.start block.words block.data) background

private theorem fold_eval (env : Environment) (blocks : List Block)
    (ready : ∀ block ∈ blocks, Ready env block) (background : Value) (old : Sequence)
    (previous : background.eval env = some old) :
    (blocks.foldl (fun old block => block.write old) background).eval env =
      some (writeAll (blocks.map (blockValue env)) old) := by
  induction blocks generalizing background old with
  | nil => exact previous
  | cons block rest ih =>
    have current := ready block (by simp)
    have tail : ∀ block ∈ rest, Ready env block := by
      intro block member
      exact ready block (by simp [member])
    have permitted : block.words = false ∨ (byteValue env block.data).size%32 = 0 := by
      cases words : block.words with
      | false => exact Or.inl rfl
      | true => exact Or.inr (current.2.2 words)
    have written : (block.write background).eval env =
        some (old.imageWrite (blockValue env block).start block.words (byteValue env block.data)) := by
      simp [Block.write,Value.eval,previous,current.1,current.2.1,guard,permitted,blockValue]
    simpa [List.foldl_cons,writeAll,blockValue] using ih tail (block.write background) _ written

private theorem window_ready (env : Environment) (window : Window)
    (total : ByteQuery.total window.source = true) :
    window.background.eval env = some (byteValue env window.background) ∧
    window.start.eval env.words = some (wordValue env window.start) ∧
    window.size.eval env.words = some (wordValue env window.size) ∧
    ∀ block ∈ window.blocks, Ready env block := by
  simp only [Window.source,ByteQuery.total,Bool.and_eq_true,Window.image,fold_total] at total
  have history : ByteQuery.total window.background = true ∧
      window.blocks.all blockTotal = true := by simpa only [Bool.and_eq_true] using total.1.1
  obtain ⟨old,ho⟩ := ByteQuery.total_sound env window.background history.1
  obtain ⟨start,hs⟩ := ByteQuery.scalarTotal_sound env.words window.start total.1.2
  obtain ⟨size,hn⟩ := ByteQuery.scalarTotal_sound env.words window.size total.2
  refine ⟨by simp [byteValue,ho],by simp [wordValue,hs],by simp [wordValue,hn],?_⟩
  intro block member
  exact ready_of_total env block (List.all_eq_true.mp history.2 block member)

private theorem window_eval (env : Environment) (window : Window)
    (total : ByteQuery.total window.source = true) :
    window.fallback env = some
      ((writeAll (window.blocks.map (blockValue env)) (byteValue env window.background)).slice
        (wordValue env window.start).toNat (wordValue env window.size).toNat) := by
  have ready := window_ready env window total
  have image := fold_eval env window.blocks ready.2.2.2 window.background
    (byteValue env window.background) ready.1
  simp only [Window.fallback,Window.source,Window.image,Value.eval,ready.2.1,ready.2.2.1,
    image]
  rfl

private theorem sub_word (left right : UInt256) (ordered : right.toNat ≤ left.toNat) :
    (UInt256.sub left right).toNat = left.toNat-right.toNat :=
  Fin.sub_val_of_le ordered

private theorem sub_eval (env : Environment) (left right : Expr)
    (hl : left.eval env.words = some (wordValue env left))
    (hr : right.eval env.words = some (wordValue env right)) :
    (Expr.binary 3 left right).eval env.words =
      some (UInt256.sub (wordValue env left) (wordValue env right)) := by
  simp [Expr.eval,hl,hr,Word.binary]

private theorem equivalent_symm {left right : Sequence} (same : left.Equivalent right) :
    right.Equivalent left := ⟨same.1.symm,fun i => (same.2 i).symm⟩

private theorem concat_at (left right : Sequence) (i : Nat) :
    (left.concat right).at i = if i < left.size then left.at i else right.at (i-left.size) := by
  by_cases first : i < left.size
  · simp [Sequence.concat_left first,first]
  · by_cases inside : i < left.size+right.size
    · simp [Sequence.concat_right (by omega) inside,first]
    · have outside : ¬ i-left.size < right.size := by omega
      simp [Sequence.concat,Sequence.at,first,inside,outside]

private def packed (clipTail : Bool) : List EvaluatedBlock → Sequence
  | [] => Sequence.zero 0
  | [block] => block.data
  | [left,right] =>
    if clipTail then (left.data.slice 0 (right.start-left.start)).concat right.data
    else left.data.concat right.data
  | first :: rest => first.data.concat (packed clipTail rest)

private def lastEnd : List EvaluatedBlock → Nat
  | [] => 0
  | [block] => block.end_
  | _ :: rest => lastEnd rest

private def Fits (block : EvaluatedBlock) : Prop :=
  (block.words = true → block.data.size%32 = 0) ∧
    block.start+block.data.size ≤ UInt256.size

private theorem prepend_selected (base : Nat) (words : Bool) (data tail : Sequence)
    (later : Sequence → Sequence)
    (aligned : words = true → data.size%32 = 0)
    (fits : base+data.size ≤ UInt256.size)
    (selected : ∀ memory address, (later memory).at address =
      if base+data.size ≤ address ∧ address-(base+data.size) < tail.size then
        tail.at (address-(base+data.size)) else memory.at address)
    (memory : Sequence) (address : Nat) :
    (later (memory.imageWrite base words data)).at address =
      if base ≤ address ∧ address-base < (data.concat tail).size then
        (data.concat tail).at (address-base) else memory.at address := by
  rw [selected,linear_checked memory data base address words aligned fits,concat_at]
  change (if base+data.size ≤ address ∧ address-(base+data.size) < tail.size then
      tail.at (address-(base+data.size))
    else if base ≤ address ∧ address-base < data.size then data.at (address-base) else memory.at address) =
    if base ≤ address ∧ address-base < data.size+tail.size then
      (if address-base < data.size then data.at (address-base) else tail.at (address-base-data.size))
    else memory.at address
  by_cases starts : base ≤ address
  · by_cases first : address-base < data.size
    · have misses : ¬ (base+data.size ≤ address ∧ address-(base+data.size) < tail.size) := by omega
      have inside : address-base < data.size+tail.size := by omega
      simp [starts,first,misses,inside]
    · by_cases inside : address-base < data.size+tail.size
      · have hit : base+data.size ≤ address ∧ address-(base+data.size) < tail.size := by omega
        simp only [ite_eq_left hit,starts,inside,and_self,ite_eq_left,ite_eq_right first]
        congr 1
        omega
      · have misses : ¬ (base+data.size ≤ address ∧ address-(base+data.size) < tail.size) := by omega
        simp [starts,first,inside,misses]
  · have misses : ¬ (base+data.size ≤ address ∧ address-(base+data.size) < tail.size) := by omega
    simp [starts,misses]

private theorem clipped_selected (first last : EvaluatedBlock)
    (firstFits : Fits first) (lastFits : Fits last)
    (begins : first.start ≤ last.start)
    (_within : last.start ≤ first.end_) (ends : last.end_ = first.end_) :
    first.start+(packed true [first,last]).size = last.end_ ∧
    ∀ memory address,
      (writeAll [first,last] memory).at address =
        if first.start ≤ address ∧ address-first.start < (packed true [first,last]).size then
          (packed true [first,last]).at (address-first.start) else memory.at address := by
  have endEq : last.start+last.data.size = first.start+first.data.size := ends
  have sizeEq : (packed true [first,last]).size = first.data.size := by
    change last.start-first.start+last.data.size = first.data.size
    omega
  refine ⟨?_,?_⟩
  · rw [sizeEq]
    exact ends.symm
  intro memory address
  simp only [writeAll,List.foldl_cons,List.foldl_nil]
  rw [linear_checked _ _ _ _ _ lastFits.1 lastFits.2,
    linear_checked _ _ _ _ _ firstFits.1 firstFits.2,sizeEq]
  by_cases starts : first.start ≤ address
  · by_cases inside : address-first.start < first.data.size
    · simp only [starts,inside,and_self,↓reduceIte]
      simp only [packed,↓reduceIte]
      rw [concat_at]
      change (if last.start ≤ address ∧ address-last.start < last.data.size then
          last.data.at (address-last.start) else first.data.at (address-first.start)) =
        if address-first.start < last.start-first.start then
          (first.data.slice 0 (last.start-first.start)).at (address-first.start)
        else last.data.at (address-first.start-(last.start-first.start))
      by_cases before : address-first.start < last.start-first.start
      · have misses : ¬ (last.start ≤ address ∧ address-last.start < last.data.size) := by omega
        rw [ite_eq_right misses,ite_eq_left before,Sequence.slice_at before]
        simp
      · have hit : last.start ≤ address ∧ address-last.start < last.data.size := by omega
        rw [ite_eq_left hit,ite_eq_right before]
        congr 1
        omega
    · have misses : ¬ (last.start ≤ address ∧ address-last.start < last.data.size) := by omega
      simp [starts,inside,misses]
  · have misses : ¬ (last.start ≤ address ∧ address-last.start < last.data.size) := by omega
    simp [starts,misses]

/-- The central finite-run invariant: after every checked contiguous suffix,
    every byte in its interval comes from the packed producers and every byte
    outside still comes from the preceding image. It covers arbitrary field
    counts and the actual final-pair clipping case. -/
private theorem packed_selected (clipTail : Bool) (blocks : List EvaluatedBlock)
    (nonempty : blocks ≠ []) (fits : ∀ block ∈ blocks, Fits block)
    (adjacency : adjacent clipTail blocks = true) :
    ∀ first, blocks.head? = some first →
      first.start+(packed clipTail blocks).size = lastEnd blocks ∧
      ∀ memory address, (writeAll blocks memory).at address =
        if first.start ≤ address ∧ address-first.start < (packed clipTail blocks).size then
          (packed clipTail blocks).at (address-first.start) else memory.at address := by
  induction blocks with
  | nil => contradiction
  | cons first rest ih =>
    intro head equal
    have same : head = first := by simpa using equal.symm
    subst head
    have firstFits := fits first (by simp)
    cases rest with
    | nil =>
      refine ⟨rfl,?_⟩
      intro memory address
      exact linear_checked memory first.data first.start address first.words firstFits.1 firstFits.2
    | cons second tail =>
      cases tail with
      | nil =>
        cases clipTail with
        | true =>
          have checks : first.start ≤ second.start ∧ second.start ≤ first.end_ ∧
              second.end_ = first.end_ := by
            simpa [adjacent,and_assoc] using adjacency
          exact clipped_selected first second firstFits (fits second (by simp))
            checks.1 checks.2.1 checks.2.2
        | false =>
          have joined : first.end_ = second.start := by simpa [adjacent] using adjacency
          have secondFits := fits second (by simp)
          refine ⟨?_,?_⟩
          · change first.start+(first.data.size+second.data.size) = second.start+second.data.size
            change first.start+first.data.size = second.start at joined
            omega
          · intro memory address
            have selected : ∀ (old : Sequence) (location : Nat),
                (old.imageWrite second.start second.words second.data).at location =
                  if first.start+first.data.size ≤ location ∧
                      location-(first.start+first.data.size) < second.data.size then
                    second.data.at (location-(first.start+first.data.size)) else old.at location := by
              intro old location
              rw [linear_checked _ _ _ _ _ secondFits.1 secondFits.2]
              exact congrArg (fun start => if start ≤ location ∧ location-start < second.data.size then
                second.data.at (location-start) else old.at location) joined.symm
            exact prepend_selected first.start first.words first.data second.data
              (fun old => old.imageWrite second.start second.words second.data)
              firstFits.1 firstFits.2 selected memory address
      | cons third tail =>
        have joined : first.end_ = second.start ∧ adjacent clipTail (second::third::tail) = true := by
          simpa [adjacent] using adjacency
        have remaining : ∀ block ∈ second::third::tail, Fits block := by
          intro block member
          exact fits block (by simp [member])
        have restSummary := ih (by simp) remaining joined.2 second rfl
        refine ⟨?_,?_⟩
        · change first.start+(first.data.size+(packed clipTail (second::third::tail)).size) =
            lastEnd (second::third::tail)
          have joint := joined.1
          change first.start+first.data.size = second.start at joint
          omega
        · intro memory address
          have selected : ∀ old location,
              (writeAll (second::third::tail) old).at location =
                if first.start+first.data.size ≤ location ∧
                    location-(first.start+first.data.size) < (packed clipTail (second::third::tail)).size then
                  (packed clipTail (second::third::tail)).at (location-(first.start+first.data.size))
                else old.at location := by
            simpa only [← joined.1,EvaluatedBlock.end_] using restSummary.2
          exact prepend_selected first.start first.words first.data (packed clipTail (second::third::tail))
            (writeAll (second::third::tail)) firstFits.1 firstFits.2 selected memory address

private def placementTests (blocks : List Block) : List Test :=
  blocks.flatMap fun block =>
    [.atMost (endTerm block) (.literal UInt256.size)] ++
      (if block.words then [.wordAligned (.length block.data)] else [])

private theorem placement_fits (env : Environment) (blocks : List Block)
    (ready : ∀ block ∈ blocks, Ready env block)
    (checked : (placementTests blocks).all (Test.eval env) = true) :
    ∀ block ∈ blocks.map (blockValue env), Fits block := by
  intro block member
  obtain ⟨source,inside,rfl⟩ := List.mem_map.mp member
  have actual := ready source inside
  have present : Test.atMost (endTerm source) (.literal UInt256.size) ∈ placementTests blocks := by
    apply List.mem_flatMap.mpr
    exact ⟨source,inside,by simp⟩
  have fits := List.all_eq_true.mp checked _ present
  refine ⟨actual.2.2,?_⟩
  simpa [Test.eval,Natural.eval,endTerm,actual.1,actual.2.1,blockValue] using fits

private theorem adjacency_checked (env : Environment) (clipTail : Bool) (blocks : List Block)
    (ready : ∀ block ∈ blocks, Ready env block)
    (checked : (adjacencyTests clipTail blocks).all (Test.eval env) = true) :
    adjacent clipTail (blocks.map (blockValue env)) = true := by
  induction blocks with
  | nil => rfl
  | cons first rest ih =>
    have firstReady := ready first (by simp)
    cases rest with
    | nil => rfl
    | cons second tail =>
      have secondReady := ready second (by simp)
      cases tail with
      | nil =>
        cases clipTail with
        | false =>
          simpa [adjacencyTests,adjacent,Test.eval,Natural.eval,beginTerm,endTerm,
            firstReady.1,firstReady.2.1,secondReady.1,secondReady.2.1,blockValue,EvaluatedBlock.end_] using checked
        | true =>
          have checks : (wordValue env first.start).toNat ≤ (wordValue env second.start).toNat ∧
              (wordValue env second.start).toNat ≤ (wordValue env first.start).toNat+(byteValue env first.data).size ∧
              (wordValue env second.start).toNat+(byteValue env second.data).size =
                (wordValue env first.start).toNat+(byteValue env first.data).size := by
            simpa [adjacencyTests,Test.eval,Natural.eval,beginTerm,endTerm,
              firstReady.1,firstReady.2.1,secondReady.1,secondReady.2.1] using checked
          simp [adjacent,blockValue,EvaluatedBlock.end_,checks.1,checks.2.1,checks.2.2]
      | cons third tail =>
        have tests : (Test.equal (endTerm first) (beginTerm second)).eval env = true ∧
            (adjacencyTests clipTail (second::third::tail)).all (Test.eval env) = true := by
          simpa [adjacencyTests] using checked
        have joined : (blockValue env first).end_ = (blockValue env second).start := by
          simpa [Test.eval,Natural.eval,beginTerm,endTerm,firstReady.1,firstReady.2.1,
            secondReady.1,blockValue,EvaluatedBlock.end_] using tests.1
        have tailReady : ∀ block ∈ second::third::tail, Ready env block := by
          intro block member
          exact ready block (by simp [member])
        simpa [adjacent,joined] using ih tailReady tests.2

private theorem parts_nonempty (clipTail : Bool) (blocks : List Block) (nonempty : blocks ≠ []) :
    parts clipTail blocks ≠ [] := by
  cases blocks with
  | nil => contradiction
  | cons first rest =>
    cases rest with
    | nil => simp [parts]
    | cons second tail =>
      cases tail with
      | nil => cases clipTail <;> simp [parts]
      | cons third tail => simp [parts]

private theorem concat_cons (first : Value) (rest : List Value) (nonempty : rest ≠ []) :
    concat (first::rest) = Value.concat first (concat rest) := by
  cases rest with
  | nil => contradiction
  | cons second tail => rfl

private theorem packed_eval (env : Environment) (clipTail : Bool) (blocks : List Block)
    (ready : ∀ block ∈ blocks, Ready env block)
    (adjacency : adjacent clipTail (blocks.map (blockValue env)) = true) :
    (concat (parts clipTail blocks)).eval env = some (packed clipTail (blocks.map (blockValue env))) := by
  induction blocks with
  | nil => rfl
  | cons first rest ih =>
    have firstReady := ready first (by simp)
    cases rest with
    | nil => exact firstReady.2.1
    | cons second tail =>
      have secondReady := ready second (by simp)
      cases tail with
      | nil =>
        cases clipTail with
        | false => simp [parts,concat,packed,Value.eval,firstReady.2.1,secondReady.2.1,blockValue]
        | true =>
          have ordered : (wordValue env first.start).toNat ≤ (wordValue env second.start).toNat := by
            have tests : (blockValue env first).start ≤ (blockValue env second).start ∧
                (blockValue env second).start ≤ (blockValue env first).end_ ∧
                (blockValue env second).end_ = (blockValue env first).end_ := by
              simpa [adjacent,and_assoc] using adjacency
            exact tests.1
          have difference := sub_eval env second.start first.start secondReady.1 firstReady.1
          simp only [parts,concat,packed,Value.eval,firstReady.2.1,secondReady.2.1,difference,
            List.map_cons,List.map_nil,↓reduceIte]
          simp [blockValue,numeral,Expr.eval,sub_word _ _ ordered]
          rfl
      | cons third tail =>
        have tailReady : ∀ block ∈ second::third::tail, Ready env block := by
          intro block member
          exact ready block (by simp [member])
        have tailAdjacent : adjacent clipTail ((second::third::tail).map (blockValue env)) = true := by
          have both : (blockValue env first).end_ = (blockValue env second).start ∧
              adjacent clipTail ((second::third::tail).map (blockValue env)) = true := by
            simpa [adjacent] using adjacency
          exact both.2
        have tailEval := ih tailReady tailAdjacent
        have split : parts clipTail (first::second::third::tail) =
            first.data :: parts clipTail (second::third::tail) := rfl
        rw [split,concat_cons _ _ (parts_nonempty clipTail _ (by simp))]
        simp [Value.eval,firstReady.2.1,tailEval,packed,blockValue]

private theorem preserve_all (blocks : List EvaluatedBlock)
    (fits : ∀ block ∈ blocks, Fits block) (query size : Nat)
    (separate : ∀ block ∈ blocks, block.end_ ≤ query ∨ query+size ≤ block.start)
    (memory : Sequence) :
    ((writeAll blocks memory).slice query size).Equivalent (memory.slice query size) := by
  induction blocks generalizing memory with
  | nil => exact .refl _
  | cons first rest ih =>
    have firstFits := fits first (by simp)
    have restFits : ∀ block ∈ rest, Fits block := by
      intro block member
      exact fits block (by simp [member])
    have restSeparate : ∀ block ∈ rest, block.end_ ≤ query ∨ query+size ≤ block.start := by
      intro block member
      exact separate block (by simp [member])
    exact (ih restFits restSeparate _).trans
      (preserve_checked memory first.data first.start query size first.words firstFits.1 firstFits.2
        (separate first (by simp)))

private theorem lastEnd_map (env : Environment) (blocks : List Block) (last : Block)
    (found : blocks.getLast? = some last) :
    lastEnd (blocks.map (blockValue env)) = (blockValue env last).end_ := by
  induction blocks with
  | nil => simp at found
  | cons first rest ih =>
    cases rest with
    | nil => simp only [List.getLast?_singleton,Option.some.injEq] at found; subst last; rfl
    | cons second tail => exact ih (by simpa using found)

private theorem tests_nonempty (env : Environment) (candidate : Candidate) (window : Window)
    (checked : (candidate.tests window).all (Test.eval env) = true) :
    window.blocks.drop candidate.skip ≠ [] := by
  intro empty
  simp [Candidate.tests,empty,Test.eval,Natural.eval] at checked

private theorem tests_cons (candidate : Candidate) (window : Window)
    (first : Block) (rest : List Block) (last : Block)
    (suffix : window.blocks.drop candidate.skip = first::rest)
    (lastBlock : (first::rest).getLast? = some last) :
    candidate.tests window = placementTests (first::rest) ++
      (if candidate.preserve then
        [.atMost (beginTerm first) (.word window.start),
          .atMost (.add (.word window.start) (.word window.size)) (endTerm first)] ++
          rest.map (fun block => .separate (beginTerm block) (endTerm block)
            (.word window.start) (.add (.word window.start) (.word window.size)))
      else adjacencyTests candidate.clipTail (first::rest) ++
        [.equal (.word window.start) (beginTerm first),.atMost (beginTerm first) (endTerm last),
          .equal (.word window.size) (.sub (endTerm last) (beginTerm first))]) := by
  cases preserve : candidate.preserve <;>
    simp [Candidate.tests,suffix,lastBlock,placementTests,List.append_assoc,preserve]

private theorem suffix_image (env : Environment) (window : Window) (skip : Nat)
    (blocks : List Block) (suffix : window.blocks.drop skip = blocks) :
    writeAll (window.blocks.map (blockValue env)) (byteValue env window.background) =
      writeAll (blocks.map (blockValue env))
        (writeAll ((window.blocks.take skip).map (blockValue env)) (byteValue env window.background)) := by
  calc
    _ = writeAll (((window.blocks.take skip) ++ (window.blocks.drop skip)).map (blockValue env))
        (byteValue env window.background) := by rw [List.take_append_drop]
    _ = _ := by simp [writeAll,List.map_append,List.foldl_append,suffix]

private theorem preserve_fast (env : Environment) (candidate : Candidate) (window : Window)
    (first : Block) (preserve : candidate.preserve = true)
    (selected : window.blocks[candidate.skip]? = some first)
    (ready : Ready env first)
    (startReady : window.start.eval env.words = some (wordValue env window.start))
    (sizeReady : window.size.eval env.words = some (wordValue env window.size))
    (starts : (wordValue env first.start).toNat ≤ (wordValue env window.start).toNat) :
    ∃ value, (candidate.fast window).eval env = some value ∧
      value.Equivalent ((byteValue env first.data).slice
        ((wordValue env window.start).toNat-(wordValue env first.start).toNat)
        (wordValue env window.size).toNat) := by
  simp only [Candidate.fast,preserve,↓reduceIte,selected]
  split
  · rename_i same
    have equal : window.start = first.start ∧ ByteQuery.width first.data = some window.size := by
      simpa using same
    have width := ByteQuery.width_sound equal.2 ready.2.1 sizeReady
    refine ⟨byteValue env first.data,ready.2.1,?_⟩
    rw [equal.1,Nat.sub_self,← width]
    exact equivalent_symm (Sequence.slice_whole _)
  · have difference := sub_eval env window.start first.start startReady ready.1
    refine ⟨(byteValue env first.data).slice
      ((wordValue env window.start).toNat-(wordValue env first.start).toNat)
      (wordValue env window.size).toNat,?_,.refl _⟩
    simp only [Value.eval,ready.2.1,difference,sizeReady]
    simp [sub_word _ _ starts]

/-- The complete executable guard establishes the successful expression's
    equality to the exact finite fallback. This theorem covers arbitrary
    `skip`, every field count, ordinary adjacency, final-pair clipping, and
    preserved earlier producers; it is not limited to heuristic-selected cases.
    The whole-source totality check preserves failures in discarded history. -/
theorem Candidate.tests_sound (env : Environment) (candidate : Candidate) (window : Window)
    (total : ByteQuery.total window.source = true)
    (checked : (candidate.tests window).all (Test.eval env) = true) :
    ByteNormalize.Same ((candidate.fast window).eval env) (window.fallback env) := by
  have complete := window_ready env window total
  have nonempty := tests_nonempty env candidate window checked
  cases suffix : window.blocks.drop candidate.skip with
  | nil => exact False.elim (nonempty suffix)
  | cons first rest =>
    have ready : ∀ block ∈ first::rest, Ready env block := by
      intro block member
      apply complete.2.2.2 block
      have present : block ∈ window.blocks.drop candidate.skip := by rw [suffix]; exact member
      exact List.mem_of_mem_drop present
    have firstReady := ready first (by simp)
    cases lastBlock : (first::rest).getLast? with
    | none => simp at lastBlock
    | some last =>
      have tests := tests_cons candidate window first rest last suffix lastBlock
      have at_ : ∀ test ∈ candidate.tests window, test.eval env = true := List.all_eq_true.mp checked
      have placement : (placementTests (first::rest)).all (Test.eval env) = true := by
        apply List.all_eq_true.mpr
        intro test member
        exact at_ test (by simp [tests,member])
      have fits := placement_fits env (first::rest) ready placement
      have firstFits : Fits (blockValue env first) := fits _ (by simp)
      let before := writeAll ((window.blocks.take candidate.skip).map (blockValue env))
        (byteValue env window.background)
      have fallback : window.fallback env = some
          ((writeAll ((first::rest).map (blockValue env)) before).slice
            (wordValue env window.start).toNat (wordValue env window.size).toNat) := by
        rw [window_eval env window total,suffix_image env window candidate.skip _ suffix]
      cases preserve : candidate.preserve with
      | true =>
        have begins := at_ (.atMost (beginTerm first) (.word window.start)) (by simp [tests,preserve])
        have ends := at_ (.atMost (.add (.word window.start) (.word window.size)) (endTerm first))
          (by simp [tests,preserve])
        have starts : (blockValue env first).start ≤ (wordValue env window.start).toNat := by
          simpa [Test.eval,Natural.eval,beginTerm,firstReady.1,complete.2.1,blockValue] using begins
        have covered : (wordValue env window.start).toNat+(wordValue env window.size).toNat ≤
            (blockValue env first).end_ := by
          simpa [Test.eval,Natural.eval,endTerm,firstReady.1,firstReady.2.1,
            complete.2.1,complete.2.2.1,blockValue,EvaluatedBlock.end_] using ends
        have separate : ∀ block ∈ rest.map (blockValue env),
            block.end_ ≤ (wordValue env window.start).toNat ∨
              (wordValue env window.start).toNat+(wordValue env window.size).toNat ≤ block.start := by
          intro block member
          obtain ⟨original,inside,rfl⟩ := List.mem_map.mp member
          have actual := ready original (by simp [inside])
          have guard := at_ (.separate (beginTerm original) (endTerm original)
            (.word window.start) (.add (.word window.start) (.word window.size))) (by
              rw [tests]
              apply List.mem_append.mpr
              right
              simp only [preserve,↓reduceIte]
              apply List.mem_append.mpr
              right
              exact List.mem_map.mpr ⟨original,inside,rfl⟩)
          simpa [Test.eval,Natural.eval,beginTerm,endTerm,actual.1,actual.2.1,
            complete.2.1,complete.2.2.1,blockValue,EvaluatedBlock.end_] using guard
        have restFits : ∀ block ∈ rest.map (blockValue env), Fits block := by
          intro block member
          exact fits block (by simp [member])
        have old := preserve_all (rest.map (blockValue env)) restFits
          (wordValue env window.start).toNat (wordValue env window.size).toNat separate
          (before.imageWrite (blockValue env first).start first.words (byteValue env first.data))
        have fromFirst := covering_checked before (byteValue env first.data)
          (blockValue env first).start (wordValue env window.start).toNat (wordValue env window.size).toNat
          first.words firstFits.1 firstFits.2 starts covered
        have selected : window.blocks[candidate.skip]? = some first := by
          rw [← List.head?_drop,suffix]
          rfl
        obtain ⟨value,valueEval,equal⟩ := preserve_fast env candidate window first preserve selected
          firstReady complete.2.1 complete.2.2.1 starts
        rw [valueEval,fallback]
        exact .values (equal.trans (equivalent_symm (old.trans fromFirst)))
      | false =>
        have adjacencyTestsOK : (adjacencyTests candidate.clipTail (first::rest)).all (Test.eval env) = true := by
          apply List.all_eq_true.mpr
          intro test member
          exact at_ test (by simp [tests,preserve,member])
        have adjacency := adjacency_checked env candidate.clipTail (first::rest) ready adjacencyTestsOK
        have actual := packed_eval env candidate.clipTail (first::rest) ready adjacency
        have summary := packed_selected candidate.clipTail ((first::rest).map (blockValue env))
          (by simp) fits adjacency (blockValue env first) rfl
        have lastReady := ready last (List.mem_of_getLast? lastBlock)
        have beginTest := at_ (.equal (.word window.start) (beginTerm first)) (by simp [tests,preserve])
        have sizeTest := at_ (.equal (.word window.size) (.sub (endTerm last) (beginTerm first)))
          (by simp [tests,preserve])
        have starts : (wordValue env window.start).toNat = (blockValue env first).start := by
          simpa [Test.eval,Natural.eval,beginTerm,complete.2.1,firstReady.1,blockValue] using beginTest
        have count : (wordValue env window.size).toNat =
            (blockValue env last).end_-(blockValue env first).start := by
          simpa [Test.eval,Natural.eval,beginTerm,endTerm,complete.2.2.1,
            firstReady.1,lastReady.1,lastReady.2.1,blockValue,EvaluatedBlock.end_] using sizeTest
        have sized : (wordValue env window.size).toNat =
            (packed candidate.clipTail ((first::rest).map (blockValue env))).size := by
          have ending := lastEnd_map env (first::rest) last lastBlock
          omega
        have fastEval : (candidate.fast window).eval env =
            some (packed candidate.clipTail ((first::rest).map (blockValue env))) := by
          simpa [Candidate.fast,preserve,suffix] using actual
        rw [fastEval,fallback]
        apply ByteNormalize.Same.values
        apply equivalent_symm
        refine ⟨sized,?_⟩
        intro i
        by_cases inside : i < (wordValue env window.size).toNat
        · rw [Sequence.slice_at inside,starts,summary.2]
          have hit : (blockValue env first).start ≤ (blockValue env first).start+i ∧
              (blockValue env first).start+i-(blockValue env first).start <
                (packed candidate.clipTail ((first::rest).map (blockValue env))).size := by omega
          rw [ite_eq_left hit,Nat.add_sub_cancel_left]
        · have outside : ¬ i < (packed candidate.clipTail ((first::rest).map (blockValue env))).size := by omega
          simp only [Sequence.slice,Sequence.at,inside,outside,↓reduceIte]

theorem Candidate.check_sound (env : Environment) (candidate : Candidate) (window : Window)
    (checked : candidate.check window env = true) :
    ByteNormalize.Same ((candidate.fast window).eval env) (window.fallback env) := by
  have both : ByteQuery.total window.source = true ∧
      (candidate.tests window).all (Test.eval env) = true := by
    simpa [Candidate.check] using checked
  exact candidate.tests_sound env window both.1 both.2

/-- The actual heuristic selector cannot authorize a different transformation:
    every selected fast path passes the same proved checker. -/
theorem Window.evaluate_sound (env : Environment) (window : Window) :
    ByteNormalize.Same (window.evaluate env) (window.fallback env) := by
  unfold Window.evaluate
  cases found : window.candidates.find? (fun candidate => candidate.check window env) with
  | none => exact .refl _
  | some candidate =>
    exact candidate.check_sound env window
      (List.find?_some (p := fun result : Candidate => result.check window env) found)

end Decompiler.Reading.ByteLift
