import Decompiler.Memory.ByteCellInvariant
import Decompiler.Memory.ByteOrderFacts
import Decompiler.Memory.ByteWordDecoderFacts
import Decompiler.Memory.ByteHeapContextFacts
import Decompiler.Memory.ByteFrameFacts

namespace Decompiler.MemoryBytes.ByteCellInvariant

open EvmSemantics

def Predicate.Holds (env : SSA.Ref → UInt256) (value : UInt256) : Predicate → Prop
  | .equal expected => expected.eval env = some value
  | .between lower upper => ∃ bound, lower.eval env = some bound ∧
      bound.toNat ≤ value.toNat ∧ value.toNat ≤ upper

def Cell.Holds (env : Environment) (memory : ByteArray) (cell : Cell) : Prop :=
  ∃ address, cell.address.eval env.words = some address ∧
    cell.predicate.Holds env.words (MachineState.readWord memory address.toNat)

theorem wordWindowFits_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {point span : Expr} {p n : UInt256}
    (position : point.eval env = some p) (width : span.eval env = some n)
    (checked : wordWindowFits facts point span = true) :
    p.toNat+n.toNat ≤ UInt256.size := by
  have first := boundsWith_sound env facts point valid position
  have count := boundsWith_sound env facts span valid width
  have fit : (boundsWith facts point).hi+(boundsWith facts span).hi ≤ UInt256.size := by
    simpa [wordWindowFits] using checked
  exact Nat.le_trans (Nat.add_le_add first.2 count.2) fit

theorem eraseWords_wrapped (facts : List Fact) (cells : List Cell) (point span : Expr)
    (wrapped : wordWindowFits facts point span = false) : eraseWords facts cells point span = [] := by
  simp [eraseWords,wrapped]

theorem Predicate.accepts_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {predicate : Predicate} {actual : Expr} {value : UInt256}
    (evaluated : actual.eval env = some value)
    (checked : predicate.accepts facts actual = true) : predicate.Holds env value := by
  cases predicate with
  | equal expected =>
      have same : actual = expected := by simpa [Predicate.accepts] using checked
      simpa [Predicate.Holds,← same] using evaluated
  | between lower upper =>
      simp only [Predicate.accepts,Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨bound,computed⟩ := ByteQuery.scalarTotal_sound env lower checked.1.1
      have order := ByteOrder.atMost_sound valid checked.1.2 computed evaluated
      have range := boundsWith_sound env facts actual valid evaluated
      exact ⟨bound,computed,order,Nat.le_trans range.2 checked.2⟩

theorem check_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {heap : Heap} {lookup : ByteWordDecoder.Lookup}
    {memory : ByteArray} (contents : heap.Holds env memory)
    (captures : ByteWordDecoder.Holds env lookup) {cell : Cell}
    (checked : check facts heap lookup cell = true) : cell.Holds env memory := by
  simp only [check,Bool.and_eq_true] at checked
  obtain ⟨address,position⟩ := ByteQuery.scalarTotal_sound env.words cell.address checked.1
  cases read : heap.resolveUnder facts cell.address (numeral 32) with
  | none => simp [read] at checked
  | some bytes =>
      cases word : ByteWordDecoder.decode lookup 8 bytes with
      | none => simp [read,word] at checked
      | some expression =>
          have accepted : cell.predicate.accepts facts expression = true := by
            simpa [read,word] using checked.2
          have resolved := Heap.resolveUnder_sound valid contents 48 position
            (show (numeral 32).eval env.words = some (UInt256.ofNat 32) from rfl) read
          have sampled := ByteWordDecoder.decode_memory captures resolved word
          exact ⟨address,position,Predicate.accepts_sound valid sampled accepted⟩

theorem available_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {heap : Heap} {lookup : ByteWordDecoder.Lookup}
    {memory : ByteArray} (contents : heap.Holds env memory)
    (captures : ByteWordDecoder.Holds env lookup) {current : List Cell}
    (known : ∀ cell ∈ current, cell.Holds env memory) {cell : Cell}
    (checked : available facts heap lookup current cell = true) : cell.Holds env memory := by
  simp only [available,Bool.or_eq_true,List.contains_iff_mem] at checked
  rcases checked with present | recovered
  · exact known cell present
  · exact check_sound valid contents captures recovered

theorem Cell.map_sound {env : Environment} {memory : ByteArray} {cell : Cell}
    (known : cell.Holds env memory) {f : Expr → Expr}
    (equal : ∀ expression, (f expression).eval env.words = expression.eval env.words) :
    (cell.map f).Holds env memory := by
  obtain ⟨address,position,predicate⟩ := known
  refine ⟨address,by simpa [Cell.map,equal] using position,?_⟩
  cases shape : cell.predicate <;> simpa [Cell.map,Predicate.map,Predicate.Holds,shape,equal] using predicate

theorem Cell.test_iff (env : Environment) (memory : ByteArray) (cell : Cell) :
    cell.test env memory = true ↔ cell.Holds env memory := by
  cases position : cell.address.eval env.words with
  | none => simp [Cell.test,Cell.Holds,position]
  | some address =>
      cases predicate : cell.predicate <;>
        simp [Cell.test,Cell.Holds,position,predicate,Predicate.Holds,Option.any_eq_true]

theorem Cell.segment_sound {env : Environment} {memory : ByteArray} {cell : Cell}
    (known : cell.Holds env memory) {segment : Segment}
    (selected : cell.segment? = some segment) : segment.Holds env memory := by
  obtain ⟨address,position,predicate⟩ := known
  cases shape : cell.predicate with
  | between lower upper => simp [Cell.segment?,shape] at selected
  | equal expected =>
      have same : segment = ⟨cell.address,numeral 32,.word expected⟩ := by
        simpa [Cell.segment?,shape] using selected.symm
      rw [same]
      refine ⟨address,32,position,rfl,ByteObservedWord.word_resolves ?_⟩
      simpa only [shape,Predicate.Holds] using predicate

private theorem single_fact {env : SSA.Ref → UInt256} {expression : Expr}
    {range : MemoryRange.Range} {word : UInt256}
    (computed : expression.eval env = some word) (bounded : range.holds word) :
    FactsHold env [(expression,range)] := by
  intro e r member value actual
  cases List.mem_singleton.mp member
  have same := Option.some.inj (computed.symm.trans actual)
  simpa [← same] using bounded

theorem Cell.readFacts_sound {env : Environment} {memory : ByteArray} {cell : Cell}
    (known : cell.Holds env memory) {address : UInt256} {sample : Expr}
    (position : cell.address.eval env.words = some address)
    (sampled : sample.eval env.words = some (MachineState.readWord memory address.toNat)) :
    FactsHold env.words (cell.readFacts sample) := by
  obtain ⟨point,actual,predicate⟩ := known
  have same : point = address := Option.some.inj (actual.symm.trans position)
  subst point
  cases shape : cell.predicate with
  | equal expected => simp [Cell.readFacts,shape,FactsHold]
  | between lower upper =>
      simp only [shape,Predicate.Holds] at predicate
      obtain ⟨bound,computed,order,limit⟩ := predicate
      let word := MachineState.readWord memory address.toNat
      change bound.toNat ≤ word.toNat at order
      change word.toNat ≤ upper at limit
      have zero : UInt256.lt word bound = 0 := by
        simp [UInt256.lt,Nat.not_lt.mpr order]
        rfl
      have compared : (Expr.binary 0x10 sample lower).eval env.words = some 0 := by
        simp [Expr.eval,Word.binary,sampled,computed,← zero,word]
      have test := single_fact compared (MemoryRange.Range.exact_contains 0)
      have extent : (⟨0,min upper (UInt256.size-1)⟩ : MemoryRange.Range).holds word := by
        have small : word.toNat < UInt256.size := word.val.isLt
        change 0 ≤ word.toNat ∧ word.toNat ≤ min upper (UInt256.size-1)
        omega
      have size := single_fact sampled extent
      intro e r member value actual
      simp only [Cell.readFacts,shape,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with first | second
      · exact test e r (by simp [first]) value actual
      · exact size e r (by simp [second]) value actual

theorem readFacts_sound {env : Environment} {memory : ByteArray} {cells : List Cell}
    (known : ∀ cell ∈ cells, cell.Holds env memory) {point sample : Expr} {address : UInt256}
    (position : point.eval env.words = some address)
    (sampled : sample.eval env.words = some (MachineState.readWord memory address.toNat)) :
    FactsHold env.words (readFacts cells point sample) := by
  intro e r member value actual
  obtain ⟨cell,kept,member⟩ := List.mem_flatMap.mp member
  have ⟨present,same⟩ := List.mem_filter.mp kept
  have same : cell.address = point := by simpa using same
  exact Cell.readFacts_sound (known cell present) (same ▸ position) sampled e r member value actual

theorem separated_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {cell : Cell} {point size : Expr} {a p n : UInt256}
    (position : cell.address.eval env = some a)
    (hp : point.eval env = some p) (hn : size.eval env = some n)
    (checked : separated facts cell point size = true) :
    n.toNat = 0 ∨ a.toNat+32 ≤ p.toNat ∨ p.toNat+n.toNat ≤ a.toNat := by
  have result := disjointWith_sound valid checked position
    (show (numeral 32).eval env = some (UInt256.ofNat 32) from rfl) hp hn
  have width : (UInt256.ofNat 32).toNat = 32 := rfl
  simp only [width] at result
  omega

private theorem readWord_preserved {before after : ByteArray} {address : Nat}
    (unchanged : ∀ i, i < 32 → after[address+i]?.getD 0 = before[address+i]?.getD 0) :
    MachineState.readWord after address = MachineState.readWord before address := by
  unfold MachineState.readWord
  congr 2
  apply Proof.Memory.bytes_ext (by simp [Proof.Memory.read_size])
  intro i inside
  have inside : i < 32 := by simpa [Proof.Memory.read_size] using inside
  rw [Proof.Memory.read_byte _ _ _ _ inside,Proof.Memory.read_byte _ _ _ _ inside]
  exact unchanged i inside

/-- A capacity is an upper bound on the actual written prefix. This theorem
    does not replace a short write by a zero-padded whole-capacity store. -/
theorem Cell.disjoint_write {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {cell : Cell} {memory data : ByteArray}
    (known : cell.Holds env memory) {point capacity : Expr} {p n : UInt256}
    (hp : point.eval env.words = some p) (hn : capacity.eval env.words = some n)
    (width : data.size ≤ n.toNat)
    (checked : separated facts cell point capacity = true) :
    cell.Holds env (MachineState.writeBytes memory data p.toNat) := by
  obtain ⟨address,position,predicate⟩ := known
  have apart := separated_sound valid position hp hn checked
  refine ⟨address,position,?_⟩
  have same : MachineState.readWord (MachineState.writeBytes memory data p.toNat) address.toNat =
      MachineState.readWord memory address.toNat := by
    apply readWord_preserved
    intro i inside
    rw [MachineState.writeBytes_getElem?_getD,ite_eq_right (by omega)]
  simpa only [same] using predicate

theorem erase_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {cells : List Cell} {memory data : ByteArray}
    (known : ∀ cell ∈ cells, cell.Holds env memory) {point capacity : Expr} {p n : UInt256}
    (hp : point.eval env.words = some p) (hn : capacity.eval env.words = some n)
    (width : data.size ≤ n.toNat) :
    ∀ cell ∈ erase facts cells point capacity,
      cell.Holds env (MachineState.writeBytes memory data p.toNat) := by
  intro cell member
  have member := List.mem_filter.mp member
  exact Cell.disjoint_write valid (known cell member.1) hp hn width member.2

private theorem readWord_after_writes (memory : ByteArray) (address : Nat)
    (writes : List (Nat × ByteArray))
    (outside : ∀ write ∈ writes, write.2.size = 0 ∨
      address+32 ≤ write.1 ∨ write.1+write.2.size ≤ address) :
    MachineState.readWord
      (writes.foldl (fun current write => MachineState.writeBytes current write.2 write.1) memory)
      address = MachineState.readWord memory address := by
  revert outside
  induction writes generalizing memory with
  | nil => intro _; rfl
  | cons write rest ih =>
      intro outside
      have later : ∀ next ∈ rest, next.2.size = 0 ∨
          address+32 ≤ next.1 ∨ next.1+next.2.size ≤ address := by
        intro next member
        exact outside next (List.mem_cons_of_mem write member)
      rw [List.foldl_cons,ih _ later]
      have apart := outside write (List.mem_cons_self ..)
      apply readWord_preserved
      intro i inside
      rw [MachineState.writeBytes_getElem?_getD,ite_eq_right (by omega)]

/-- A completed word macro performs this actual sequence of natural byte
    writes at modular word starts. The shared fit gate establishes that each
    start is still inside the one checked natural window. The values may be
    arbitrary, including values computed from earlier writes: preservation
    of an outside cell does not assume a snapshot-safe source copy. -/
theorem eraseWords_scatter_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {cells : List Cell} {memory : ByteArray}
    (known : ∀ cell ∈ cells, cell.Holds env memory)
    {point span : Expr} {p n : UInt256}
    (hp : point.eval env.words = some p) (hn : span.eval env.words = some n)
    (count : Nat) (data : Nat → ByteArray) (extent : n.toNat = 32*count)
    (width : ∀ index, index < count → (data index).size ≤ 32) :
    ∀ cell ∈ eraseWords facts cells point span,
      cell.Holds env (((List.range count).map fun index =>
          ((p.toNat+32*index)%UInt256.size,data index)).foldl
        (fun current write => MachineState.writeBytes current write.2 write.1) memory) := by
  intro cell member
  by_cases fits : wordWindowFits facts point span = true
  · have included : cell ∈ erase facts cells point span := by
      simpa [eraseWords,fits] using member
    have ⟨present,separated⟩ := List.mem_filter.mp included
    obtain ⟨address,position,predicate⟩ := known cell present
    have apart := separated_sound valid position hp hn separated
    have total := wordWindowFits_sound valid hp hn fits
    refine ⟨address,position,?_⟩
    have same := readWord_after_writes memory address.toNat
      ((List.range count).map fun index => ((p.toNat+32*index)%UInt256.size,data index)) (by
        intro write member
        obtain ⟨index,inside,equal⟩ := List.mem_map.mp member
        subst write
        have inside := List.mem_range.mp inside
        have bytes := width index inside
        have nonwrapping : p.toNat+32*index < UInt256.size := by omega
        simp only [Nat.mod_eq_of_lt nonwrapping]
        omega)
    simpa only [same] using predicate
  · simp [eraseWords,fits] at member

/-- RETURN, REVERT, exceptional children and empty data all use the EVM's
    actual clipped output. An empty copied prefix preserves memory exactly. -/
theorem erase_returned_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {cells : List Cell} {memory out : ByteArray}
    (known : ∀ cell ∈ cells, cell.Holds env memory) {point capacity : Expr} {p n : UInt256}
    (hp : point.eval env.words = some p) (hn : capacity.eval env.words = some n) :
    ∀ cell ∈ erase facts cells point capacity,
      cell.Holds env (EVM.State.writeReturn memory out p.toNat n.toNat) := by
  intro cell member
  dsimp only [EVM.State.writeReturn]
  split
  · exact known cell (List.mem_filter.mp member).1
  · apply erase_sound valid known hp hn ?_ cell member
    simpa [ByteArray.size_extract] using Nat.min_le_right out.size n.toNat

theorem writeWord_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {cells : List Cell} {memory : ByteArray}
    (known : ∀ cell ∈ cells, cell.Holds env memory) {point value : Expr} {p word : UInt256}
    (hp : point.eval env.words = some p) (computed : value.eval env.words = some word) :
    ∀ cell ∈ writeWord facts cells point value,
      cell.Holds env (MachineState.writeBytes memory (IR.be32 word) p.toNat) := by
  intro cell member
  have ⟨old,retained⟩ := List.mem_filter.mp member
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at retained
  rcases retained with separated | ⟨same,accepted⟩
  · exact Cell.disjoint_write valid (known cell old) hp
      (show (numeral 32).eval env.words = some (UInt256.ofNat 32) from rfl)
      (by simp [Proof.Memory.be32_size]; exact Nat.le_refl 32) separated
  · have position : cell.address.eval env.words = some p := same ▸ hp
    have assigned : MachineState.readWord (MachineState.writeBytes memory (IR.be32 word) p.toNat)
        p.toNat = word := by
      have bytes := Sequence.consumer_exact (Sequence.inMemory_write memory (IR.be32 word) p.toNat)
      rw [Proof.Memory.be32_size] at bytes
      rw [MachineState.readWord,bytes,Proof.Memory.decode_be32]
    refine ⟨p,position,?_⟩
    rw [assigned]
    exact Predicate.accepts_sound valid computed accepted

theorem Cell.transportWith {before after : Environment} {memory : ByteArray} {cell : Cell}
    {rebound : ByteFrame.Rebound} {regions : ByteFrame.RegionRebound}
    (known : cell.Holds before memory)
    (agreement : ByteFrame.AgreesOutsideWith rebound regions before after)
    (stable : cell.stableUnder rebound = true) : cell.Holds after memory := by
  simp only [Cell.stableUnder,Bool.and_eq_true] at stable
  obtain ⟨address,position,predicate⟩ := known
  refine ⟨address,(ByteFrame.stableExpr_eval agreement cell.address stable.1).symm.trans position,?_⟩
  cases shape : cell.predicate with
  | equal expected =>
      change expected.eval after.words = _
      rw [← ByteFrame.stableExpr_eval agreement expected (by simpa [shape,Predicate.expression] using stable.2)]
      simpa only [shape,Predicate.Holds] using predicate
  | between lower upper =>
      simp only [shape,Predicate.Holds] at predicate
      obtain ⟨bound,computed,order,limit⟩ := predicate
      refine ⟨bound,?_,order,limit⟩
      rw [← ByteFrame.stableExpr_eval agreement lower (by simpa [shape,Predicate.expression] using stable.2)]
      exact computed

theorem Cell.transport {before after : Environment} {memory : ByteArray} {cell : Cell}
    {frame : ByteFrame.Frame} (known : cell.Holds before memory)
    (agreement : ByteFrame.AgreesOutsideWith frame.rebinds frame.rebindsRegion before after)
    (stable : cell.stable frame = true) : cell.Holds after memory :=
  Cell.transportWith known agreement stable

theorem retireRange_sound {first last : Nat} {cells : List Cell}
    {before after : Environment} {memory : ByteArray}
    (known : ∀ cell ∈ cells, cell.Holds before memory)
    (agreement : ByteFrame.AgreesOutside (fun site => first ≤ site && site < last) before after) :
    ∀ cell ∈ retireRange first last cells, cell.Holds after memory := by
  intro cell member
  have ⟨present,stable⟩ := List.mem_filter.mp member
  exact Cell.transportWith (known cell present) agreement stable

theorem retireFacts_sound {rebound : ByteFrame.Rebound} {regions : ByteFrame.RegionRebound}
    {before after : Environment} {facts : List Fact}
    (valid : FactsHold before.words facts)
    (agreement : ByteFrame.AgreesOutsideWith rebound regions before after) :
    FactsHold after.words (retireFacts rebound facts) := by
  intro expression range member value actual
  have ⟨present,stable⟩ := List.mem_filter.mp member
  rw [← ByteFrame.stableExpr_eval agreement expression stable] at actual
  exact valid expression range present value actual

theorem mapFacts_sound {env : SSA.Ref → UInt256} {facts : List Fact} {f : Expr → Expr}
    (valid : FactsHold env facts)
    (equal : ∀ expression, (f expression).eval env = expression.eval env) :
    FactsHold env (mapFacts f facts) := by
  intro expression range member value actual
  obtain ⟨⟨old,bound⟩,present,same⟩ := List.mem_map.mp member
  simp only [Prod.mk.injEq] at same
  rcases same with ⟨rfl,rfl⟩
  rw [equal] at actual
  exact valid old bound present value actual

end Decompiler.MemoryBytes.ByteCellInvariant
