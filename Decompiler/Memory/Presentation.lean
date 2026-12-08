import Decompiler.Memory.RangeFlow
import Decompiler.Memory.BufferFlow
import Decompiler.Memory.ByteFlow
import Decompiler.IR.Memory
import Decompiler.IR.DefUse
import Decompiler.Memory.Text
import Decompiler.Reading.LayoutFacts
import Decompiler.Reading.SharedWindow
import Decompiler.Analysis.Cooperation

namespace Decompiler.MemoryPresentation
open EvmSemantics IR MemoryRange MemoryRangeFlow

/-- Read forwarding and materializing a memory effect are separate decisions.
    `loads` reads a value captured at every reaching store in `stores`.
    A store may both capture that value and belong to `memory`: later byte
    consumers still need its physical effect. Neither decision invalidates
    an existing checked word/byte operand at another instruction. -/
structure Plan where
  memory : Std.HashSet Nat := {}
  loads : Std.HashMap Nat Nat := {}
  stores : Std.HashMap Nat Nat := {}
  hiddenStores : Std.HashSet Nat := {}
  origins : Std.HashMap Nat (List Nat) := {}
  writers : Std.HashSet Nat := {}
  buffers : MemoryBuffer.Plan := {}
  content : MemoryBytes.FlowPlan := {}
  /-- Layout decisions belong to the same analyzed source generation as the
      byte facts. Both final dependency recovery and text generation consume
      these exact structured plans. Inputs prevent reuse for a nested byte
      value that happens to be printed at the same physical checkpoint. -/
  layoutInputs : Std.HashMap Nat MemoryBytes.Value := {}
  layouts : Std.HashMap Nat Reading.LayoutFacts.Plan := {}
  cooperation : Option Analysis.Cooperation.Report := none
  aligned : Bool := true
  complete : Bool := true
  deriving Inhabited

private structure Access where
  pc : Nat
  opcode : UInt8
  reads : List Window
  writes : List Window
  sources : List Nat
  offset : Option Nat
  valueRead : Bool
  deriving Inhabited

private def single (r : Range) : Option Nat := if r.lo == r.hi then some r.lo else none

private def nonempty (windows : List Window) : List Window := windows.filter (·.size.hi != 0)

private def flowWindow (w : Flow.Window) : Window :=
  ⟨(w.offset.map Range.exact).getD Range.top,(w.size.map Range.exact).getD Range.top⟩

/-- Missing range certificates preserve the original conservative byte
    representation. Literal source operands and existing checked operands
    still give exact windows; numeric candidate lists are never consulted. -/
private def fallback (body : Body) (lines : Array SSA.Line) (mode : MemoryMode) :
    Array Row × Array (List Nat) := Id.run do
  let mut rows := Array.replicate body.statements.size ({} : Row)
  let mut edges := Array.replicate body.statements.size ([] : List Nat)
  let mut constants : Std.HashMap SSA.Ref UInt256 := {}
  for line in lines do
    let i := body.atPC (UInt256.ofNat line.pc)
    let args := line.inputs.map fun r =>
      {range := (constants[r]?.map (Range.exact ∘ UInt256.toNat)).getD Range.top : Value}
    let s : State := {stack := args}
    let mut row := observe s i
    let rule := mode.ruleAt line.pc
    if let some p := rule.offset then
      if i.action == .state .memoryLoad then
        row := {row with offset := some p,range := Range.exact p,reads := [⟨Range.exact p,Range.exact 32⟩]}
      if i.action == .state .memoryStore then
        row := {row with offset := some p,range := Range.exact p,writes := [⟨Range.exact p,Range.exact 32⟩]}
      if i.action == .hash || i.action == .system .RETURN || i.action == .system .REVERT ||
          (0xa0 ≤ line.instruction.opcode && line.instruction.opcode ≤ 0xa4) then
        let width := (rule.size.map Range.exact).getD ((row.reads.head?.map (·.size)).getD Range.top)
        row := {row with offset := some p,range := Range.exact p,reads := [⟨Range.exact p,width⟩]}
    if let some call := rule.call then
      row := {row with reads := [flowWindow call.input],writes := [flowWindow call.output]}
    rows := rows.setIfInBounds line.pc row
    -- SSA inputs are uses, not a physical stack prefix: DUP has one input
    -- and SWAP has two even when their stack-depth requirement is larger.
    -- Testing stack height here would cut valid paths at DUP2/SWAP2, leaving
    -- later scalar reads disconnected from preceding explicit writes.
    let fall := ((UInt256.ofNat line.pc) + UInt256.ofNat i.span).toNat
    let next := match i.action with
      | .stop | .invalid | .unavailable | .system .RETURN | .system .REVERT
      | .system .SELFDESTRUCT | .system .INVALID => []
      | .branch cond => MemoryValue.branchTargets ⟨cond,fall⟩ body.image.targets
          (args[0]?.bind fun a => single a.range) (args[1]?.bind fun a => single a.range)
      | _ => [fall]
    edges := edges.setIfInBounds line.pc next
    if let some out := line.output then
      let value := match i.action with
        | .constant n => some n
        | .expression f => do
          let xs ← line.inputs.mapM (constants[·]?)
          match f,xs with
          | .unary op,[a] => some (op.apply a)
          | .binary op,[a,b] => some (op.apply a b)
          | .ternary op,[a,b,c] => some (op.apply a b c)
          | _,_ => none
        | _ => match rule.word with | some (.literal n) => some n | _ => none
      if let some n := value then constants := constants.insert out n
  return (rows,edges)

private def memoryOpcode (op : UInt8) : Bool :=
  [0x20,0x37,0x39,0x3c,0x3e,0x51,0x52,0x53,0x59,0x5e,
   0xa0,0xa1,0xa2,0xa3,0xa4,0xf0,0xf1,0xf2,0xf3,0xf4,0xf5,0xfa,0xfd].contains op

/-- A half-open byte interval. Endpoints are natural numbers: an EVM word
    computes the start address, but a memory window can extend past 2^256.
    This is a presentation demand, not another executable memory model. -/
structure ByteSpan where
  lo : Nat
  hi : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ByteSpan

def contains (s : ByteSpan) (byte : Nat) : Prop := s.lo ≤ byte ∧ byte < s.hi

def hull (a b : ByteSpan) : ByteSpan := ⟨min a.lo b.lo,max a.hi b.hi⟩

def overlaps (a b : ByteSpan) : Bool := a.lo < b.hi && b.lo < a.hi

/-- All addresses touched by a represented read lie inside this envelope.
    Empty windows contribute no bytes, even when their offset is unknown. -/
def ofWindow (w : Window) : List ByteSpan :=
  if w.size.hi == 0 then [] else [⟨w.start.lo,w.start.hi+w.size.hi⟩]

/-- Subtract only bytes definitely overwritten. Keeping both remaining
    fragments is essential: overwriting a fixed field must cut that field's
    older definition even when the consumer has an unknown return window. -/
def subtract (s cut : ByteSpan) : List ByteSpan :=
  if cut.hi ≤ cut.lo then [s] else
    (if s.lo < min s.hi cut.lo then [⟨s.lo,min s.hi cut.lo⟩] else []) ++
    (if max s.lo cut.hi < s.hi then [⟨max s.lo cut.hi,s.hi⟩] else [])

theorem hull_left {a b : ByteSpan} {byte : Nat} (h : a.contains byte) :
    (a.hull b).contains byte := by
  simp only [contains,hull] at *
  omega

theorem hull_right {a b : ByteSpan} {byte : Nat} (h : b.contains byte) :
    (a.hull b).contains byte := by
  simp only [contains,hull] at *
  omega

theorem subtract_keeps {s cut : ByteSpan} {byte : Nat}
    (inside : s.contains byte) (outside : ¬ cut.contains byte) :
    ∃ part ∈ s.subtract cut, part.contains byte := by
  unfold subtract
  split
  · exact ⟨s,by simp,inside⟩
  · simp only [List.mem_append]
    by_cases before : byte < cut.lo
    · have nonempty : s.lo < min s.hi cut.lo := by
        simp only [contains] at inside
        omega
      refine ⟨⟨s.lo,min s.hi cut.lo⟩,Or.inl ?_,?_⟩
      · simp [nonempty]
      · simp only [contains] at *
        omega
    · have after : cut.hi ≤ byte := by
        simp only [contains] at outside
        omega
      have nonempty : max s.lo cut.hi < s.hi := by
        simp only [contains] at inside
        omega
      refine ⟨⟨max s.lo cut.hi,s.hi⟩,Or.inr ?_,?_⟩
      · simp [nonempty]
      · simp only [contains] at *
        omega

theorem subtract_excludes {s cut part : ByteSpan} {byte : Nat}
    (nonempty : cut.lo < cut.hi) (member : part ∈ s.subtract cut)
    (inside : part.contains byte) : ¬ cut.contains byte := by
  simp only [subtract,show ¬ cut.hi ≤ cut.lo by omega,↓reduceIte,List.mem_append] at member
  rcases member with member | member <;> split at member
  · simp only [List.mem_singleton] at member
    subst part
    simp only [contains] at *
    omega
  · simp at member
  · simp only [List.mem_singleton] at member
    subst part
    simp only [contains] at *
    omega
  · simp at member

end ByteSpan

namespace ByteSpans

def covers (spans : List ByteSpan) (byte : Nat) : Prop :=
  ∃ part ∈ spans, part.contains byte

@[simp] theorem covers_cons (span : ByteSpan) (spans : List ByteSpan) (byte : Nat) :
    covers (span :: spans) byte ↔ span.contains byte ∨ covers spans byte := by
  simp only [covers,List.mem_cons,exists_eq_or_imp]

@[simp] theorem covers_nil (byte : Nat) : ¬ covers [] byte := by simp [covers]

theorem ofWindow_covers {w : Window} {start size byte : Nat}
    (startBound : w.start.contains start) (sizeBound : w.size.contains size)
    (lower : start ≤ byte) (upper : byte < start+size) :
    covers (ByteSpan.ofWindow w) byte := by
  have positive : w.size.hi ≠ 0 := by
    simp only [Range.contains] at startBound sizeBound
    omega
  unfold ByteSpan.ofWindow
  split
  · rename_i empty
    exact False.elim (positive (by simpa using empty))
  · refine ⟨⟨w.start.lo,w.start.hi+w.size.hi⟩,by simp,?_⟩
    simp only [ByteSpan.contains]
    simp only [Range.contains] at startBound sizeBound
    omega

/-- Insert into a sorted disjoint list, merging overlap and adjacency.
    Seeds and subtraction fragments are nonempty; accepting an empty input
    conservatively would also be safe, but filtering it saves work. -/
private def insertNonempty (next : ByteSpan) : List ByteSpan → List ByteSpan
  | [] => [next]
  | first :: rest =>
    if next.hi < first.lo then next :: first :: rest
    else if first.hi < next.lo then first :: insertNonempty next rest
    else insertNonempty (next.hull first) rest

private theorem insertNonempty_covers (spans : List ByteSpan) (next : ByteSpan) (byte : Nat)
    (h : next.contains byte ∨ covers spans byte) :
    covers (insertNonempty next spans) byte := by
  induction spans generalizing next with
  | nil => simpa [insertNonempty] using h
  | cons first rest ih =>
    simp only [covers_cons] at h
    simp only [insertNonempty]
    split
    · simpa only [covers_cons] using h
    · split
      · simp only [covers_cons]
        rcases h with hn | hf | hr
        · exact Or.inr (ih next (Or.inl hn))
        · exact Or.inl hf
        · exact Or.inr (ih next (Or.inr hr))
      · apply ih
        rcases h with hn | hf | hr
        · exact Or.inl (ByteSpan.hull_left hn)
        · exact Or.inl (ByteSpan.hull_right hf)
        · exact Or.inr hr

def insert (next : ByteSpan) (spans : List ByteSpan) : List ByteSpan :=
  if next.lo < next.hi then insertNonempty next spans else spans

theorem insert_covers (spans : List ByteSpan) (next : ByteSpan) (byte : Nat)
    (h : next.contains byte ∨ covers spans byte) : covers (insert next spans) byte := by
  unfold insert
  split
  · exact insertNonempty_covers spans next byte h
  · rcases h with h | h
    · simp only [ByteSpan.contains] at h
      omega
    · exact h

private theorem foldHull_covers (spans : List ByteSpan) (first : ByteSpan) (byte : Nat)
    (h : first.contains byte ∨ covers spans byte) :
    (spans.foldl ByteSpan.hull first).contains byte := by
  induction spans generalizing first with
  | nil => simpa using h
  | cons next rest ih =>
    simp only [List.foldl]
    apply ih
    simp only [covers_cons] at h
    rcases h with hf | hn | hr
    · exact Or.inl (ByteSpan.hull_left hf)
    · exact Or.inl (ByteSpan.hull_right hn)
    · exact Or.inr hr

/-- Bounding the number of fragments limits display cost. Widening to the
    hull only adds possible live bytes, including previously excluded holes.
    Every update joins the old demand first, so widening cannot silently
    remove an old requirement or cause an optimistic partial result. -/
def limit (spans : List ByteSpan) : List ByteSpan :=
  if spans.length ≤ 32 then spans else
    match spans with
    | [] => []
    | first :: rest => [rest.foldl ByteSpan.hull first]

theorem limit_covers (spans : List ByteSpan) (byte : Nat)
    (h : covers spans byte) : covers (limit spans) byte := by
  unfold limit
  split
  · exact h
  · cases spans with
    | nil => exact h
    | cons first rest =>
      simp only [covers_cons,covers_nil,or_false]
      exact foldHull_covers rest first byte (by simpa using h)

private theorem foldInsert_covers (a b : List ByteSpan) (byte : Nat)
    (h : covers a byte ∨ covers b byte) :
    covers (b.foldl (fun spans next => insert next spans) a) byte := by
  induction b generalizing a with
  | nil => simpa using h
  | cons next rest ih =>
    simp only [List.foldl]
    apply ih
    simp only [covers_cons] at h
    rcases h with ha | hn | hr
    · exact Or.inl (insert_covers a next byte (Or.inr ha))
    · exact Or.inl (insert_covers a next byte (Or.inl hn))
    · exact Or.inr hr

def join (a b : List ByteSpan) : List ByteSpan :=
  limit (b.foldl (fun spans next => insert next spans) a)

theorem join_covers (a b : List ByteSpan) (byte : Nat)
    (h : covers a byte ∨ covers b byte) : covers (join a b) byte :=
  limit_covers _ byte (foldInsert_covers a b byte h)

def subtract (spans : List ByteSpan) (cut : ByteSpan) : List ByteSpan :=
  spans.flatMap (·.subtract cut)

theorem subtract_keeps {spans : List ByteSpan} {cut : ByteSpan} {byte : Nat}
    (inside : covers spans byte) (outside : ¬ cut.contains byte) :
    covers (subtract spans cut) byte := by
  obtain ⟨span,member,inside⟩ := inside
  obtain ⟨part,partMember,inside⟩ := ByteSpan.subtract_keeps inside outside
  exact ⟨part,List.mem_flatMap.mpr ⟨span,member,partMember⟩,inside⟩

def observes (spans : List ByteSpan) (writes : List Window) : Bool :=
  writes.any fun w => (ByteSpan.ofWindow w).any fun write =>
    spans.any (·.overlaps write)

end ByteSpans

/-- Residual byte uses and MSIZE have different lifetimes. Definite writes
    remove only their byte interval; they cannot undo memory extent. Unlike
    a single hull, a union retains holes created by overwritten fields. -/
private structure Demand where
  bytes : List ByteSpan := []
  extent : Bool := false
  deriving BEq, Inhabited

private def Demand.join (a b : Demand) : Demand :=
  {bytes := ByteSpans.join a.bytes b.bytes
   extent := a.extent || b.extent}

private def Demand.before (a : Access) (d : Demand) : Demand :=
  -- Fixed-address MSTORE and MSTORE8 definitely overwrite their bytes. A CALL's
  -- output capacity is an upper bound, not a promise to write that many
  -- bytes. COPY operations conservatively retain their predecessor demand;
  -- their own source reads are seeded independently below.
  if a.opcode != 0x52 && a.opcode != 0x53 then d else
  match a.offset with
  | none => d
  | some p => {d with bytes := ByteSpans.subtract d.bytes ⟨p,p+(if a.opcode == 0x52 then 32 else 1)⟩}

private def Demand.observes (d : Demand) (writes : List Window) : Bool :=
  !writes.isEmpty && (d.extent || ByteSpans.observes d.bytes writes)

/-- Preserve all old pointwise operands, then add captures for validated
    reaching definitions. Only unresolved byte consumers propagate a demand
    backwards through the directed control graph. A complete overwrite cuts
    older byte dependencies; there is no undirected region closure that can
    turn an already known word or byte sequence back into a memory read.

    Running out of the display budget retains every store, while preserving
    the old operands and the independently checked new captures. -/
def build (source : ByteArray) (lines : Array SSA.Line) (mode : MemoryMode)
    (ranges : Option MemoryRangeFlow.Plan := none) (buffers : MemoryBuffer.Plan := {})
    (content : MemoryBytes.FlowPlan := {}) : Plan := Id.run do
  -- Standalone source slices keep absolute PCs. They have no whole-program
  -- certificate and must not index a zero-based byte array by those PCs.
  if (lines[0]?.any (·.pc != 0)) || lines.any (·.pc ≥ source.size) then
    return {memory := Std.HashSet.ofList ((lines.toList.filter (fun l => memoryOpcode l.instruction.opcode)).map (·.pc)),
            aligned := false,complete := false}
  let fork := (ranges.map (·.fork)).getD .Osaka
  -- Existing executable word/byte rules already have the smallest reading.
  -- The new content domain fills their gaps rather than wrapping every old
  -- scalar return in a fresh byte variable.
  let content := MemoryBytes.retainCaptures {content with
    consumers := Std.HashMap.ofList (content.consumers.toList.filter fun (pc,_) =>
      let rule := mode.ruleAt pc
      rule.bytes.isNone && !(rule.call.any fun c => c.input.size == some 0))
    loads := Std.HashMap.ofList (content.loads.toList.filter fun (pc,_) => (mode.ruleAt pc).word.isNone)}
  -- A complete loop byte value also supplies its tail word. Keeping the old
  -- per-iteration lastWord capture would force an otherwise eliminated copy
  -- loop to remain solely to define a superseded scalar. Keep that fallback
  -- whenever the complete content plan has no claim for its actual reader.
  let bufferLoads := Std.HashMap.ofList (buffers.loads.toList.filter fun (pc,header) =>
    !(content.loops.contains header && content.loads.contains pc))
  let usedBuffers := Std.HashSet.ofList (bufferLoads.toList.map Prod.snd)
  let buffers := {buffers with
    loads := bufferLoads
    captures := Std.HashMap.ofList (buffers.captures.toList.filter fun (_,header) => usedBuffers.contains header)}
  let body := Body.compile (Code.compile source) fork
  let (oldRows,oldEdges) := fallback body lines mode
  let (rows,edges) := match ranges with
    | some p => if p.matchesBody body then (p.rows,p.edges) else (oldRows,oldEdges)
    | none => (oldRows,oldEdges)
  let n := body.statements.size
  let mut known : Std.HashMap Nat Row := {}
  let mut opcodes : Std.HashMap Nat UInt8 := {}
  for line in lines do
    let r := rows[line.pc]?.getD {}
    let old := oldRows[line.pc]?.getD {}
    -- Unreachable source islands have no certificate context. They still
    -- print their real memory effects rather than inheriting an empty row.
    let r := if r.reads.isEmpty && r.writes.isEmpty then old else r
    known := known.insert line.pc r
    opcodes := opcodes.insert line.pc line.instruction.opcode
  let scalarSources := fun (r : Row) =>
    r.offset.isSome && !r.sources.isEmpty && r.sources.all fun pc =>
      opcodes[pc]? == some 0x52 && (known[pc]?).any fun w =>
        w.offset == r.offset && w.writes == [⟨Range.exact (r.offset.getD 0),Range.exact 32⟩]
  let mut plan : Plan := {buffers,content}
  -- Old .argument operands also need real assignments, even if the same
  -- store is needed by a raw byte consumer. A visible mstore alone does not
  -- define the printed scalar name.
  for line in lines do
    let rule := mode.ruleAt line.pc
    if line.instruction.opcode == 0x52 then
      if let some p := rule.offset then
        if (mode.ruleAt (line.pc+1)).parameters.contains p then
          plan := {plan with stores := plan.stores.insert line.pc p}
  for line in lines do
    let r := known.getD line.pc {}
    if line.instruction.opcode == 0x51 && (mode.ruleAt line.pc).word.isNone && scalarSources r then
      if let some p := r.offset then
        -- Every dynamic occurrence of each writer must have this one fixed
        -- offset. A PC reused at another address cannot name this field.
        if r.sources.all (fun pc => (plan.stores[pc]?).all (· == p)) then
          plan := {plan with loads := plan.loads.insert line.pc p}
          for pc in r.sources do plan := {plan with stores := plan.stores.insert pc p}
  let mut accesses := #[]
  for line in lines do
    let r := known.getD line.pc {}
    let reads := nonempty r.reads
    let writes := nonempty r.writes
    let op := line.instruction.opcode
    if !memoryOpcode op then continue
    let rule := mode.ruleAt line.pc
    let knownValue := (op == 0x51 && (rule.word.isSome || plan.loads.contains line.pc ||
      buffers.loads.contains line.pc || content.loads.contains line.pc)) ||
      content.consumers.contains line.pc ||
      (op == 0x5e && content.captures.contains line.pc) ||
      ((op == 0x20 || op == 0xf3 || op == 0xfd || (0xa0 ≤ op && op ≤ 0xa4)) && rule.bytes.isSome)
    let valueRead := reads.isEmpty || knownValue
    accesses := accesses.push ⟨line.pc,op,reads,writes,r.sources,r.offset,valueRead⟩
    -- Non-word effects use explicit memory syntax. Known word/byte operands
    -- keep their value syntax, irrespective of which stores stay visible.
    if op != 0x52 && !knownValue then
      plan := {plan with memory := plan.memory.insert line.pc}
    if op == 0x51 && !valueRead && !r.sources.isEmpty then
      plan := {plan with origins := plan.origins.insert line.pc r.sources}
      for writer in r.sources do plan := {plan with writers := plan.writers.insert writer}
  let mut byPC : Array (Option Access) := Array.replicate n none
  let mut parents := Array.replicate n ([] : List Nat)
  let mut successors := Array.replicate n ([] : List Nat)
  for a in accesses do byPC := byPC.setIfInBounds a.pc (some a)
  for pc in [:n] do
    let next := if (edges[pc]?.getD []).isEmpty then oldEdges[pc]?.getD [] else edges[pc]?.getD []
    successors := successors.set! pc next
    for dst in next do
      if dst < n && !(parents[dst]!).contains pc then parents := parents.modify dst (pc :: ·)
  let mut needs := Array.replicate n ({} : Demand)
  let mut pending := []
  for a in accesses do
    if a.valueRead then continue
    let demand := if a.opcode == 0x59 then {extent := true : Demand} else
      a.reads.foldl (fun d w => d.join {bytes := ByteSpan.ofWindow w}) ({} : Demand)
    needs := needs.set! a.pc demand
    pending := a.pc :: pending
  let mut spent := 0
  let budget := max 100000 (min 8000000 (512*lines.size+1024))
  -- A segmented demand can grow more often than the old three-state window
  -- domain. Charge actual predecessor propagation, and on exhaustion keep
  -- every store; never publish an unfinished liveness conclusion.
  for _ in [:budget+n+1] do
    let pc :: rest := pending | break
    pending := rest
    if spent > budget then
      plan := {plan with complete := false}
      break
    for pred in parents[pc]! do
      spent := spent+1
      let before := (byPC[pred]!).map (fun a => Demand.before a needs[pc]!) |>.getD needs[pc]!
      let joined := needs[pred]!.join before
      if joined != needs[pred]! then
        needs := needs.set! pred joined
        pending := pred :: pending
  if !pending.isEmpty then plan := {plan with complete := false}
  for a in accesses do
    if a.opcode != 0x52 && !content.writes.contains a.pc then continue
    let visible := !plan.complete || successors[a.pc]!.any fun pc =>
      (needs[pc]?).any (·.observes a.writes)
    if visible then plan := {plan with memory := plan.memory.insert a.pc}
    else
      plan := {plan with memory := plan.memory.erase a.pc}
      if !plan.stores.contains a.pc then
        plan := {plan with hiddenStores := plan.hiddenStores.insert a.pc}
  let content := MemoryBytes.retainCaptures {plan.content with
    loads := Std.HashMap.ofList (plan.content.loads.toList.filter fun (pc,_) =>
      !plan.loads.contains pc && !plan.buffers.loads.contains pc)}
  return {plan with content}

/-- Recovered values keep their sampled scalar dependencies. These are uses
    at the capture or consumer, not permission to re-run an effectful producer. -/
private def scalarRefs : Expr → List SSA.Ref
  | .ref r => [r]
  | .sampledHash pc | .sampledUnary pc _ _ => [.word pc]
  | .lit _ => []
  | .unary _ a => scalarRefs a
  | .binary _ a b => scalarRefs a ++ scalarRefs b
  | .ternary _ a b c => scalarRefs a ++ scalarRefs b ++ scalarRefs c

/-- A site may also print nested builder values. Check the exact analysis
    input before reusing its prepared layout and corresponding dependencies. -/
def Plan.layout? (plan : Plan) (pc : Nat) (value : MemoryBytes.Value) : Option Reading.LayoutFacts.Plan :=
  let names := plan.content.scalarNames.getD pc []
  let expanded := MemoryBytes.ScalarNames.expandValue names value
  if plan.layoutInputs[pc]? == some expanded then plan.layouts[pc]? else none

def Plan.contentUses (plan : Plan) (pc : Nat) : List SSA.Ref :=
  ((plan.content.captures[pc]?).toList ++ (plan.content.consumers[pc]?).toList ++
    (plan.content.loads[pc]?).toList).flatMap fun value =>
      let expressions := ((plan.layout? pc value).map
        (fun layout => (Reading.SharedWindow.presentation layout).exprs)).getD value.exprs
      expressions.flatMap scalarRefs

def Plan.contentRefs (plan : Plan) (pc : Nat) : List SSA.Ref :=
  (plan.contentUses pc).eraseDups

/-- Source readers can have an implicit operand in addition to Value.exprs.
    `code_at(address)` obtains its address from the EXTCODECOPY source row.
    Keep each occurrence, including a source nested inside a recovered query. -/
def Plan.contentUsesWithRows (plan : Plan) (pc : Nat)
    (rowAt : Nat → Option SSA.Line) : List SSA.Ref :=
  plan.contentUses pc ++
    ((plan.content.captures[pc]?).toList ++ (plan.content.consumers[pc]?).toList ++
      (plan.content.loads[pc]?).toList).flatMap fun value =>
        let sites := ((plan.layout? pc value).map
          (fun layout => (Reading.SharedWindow.presentation layout).sourceSites)).getD value.sourceSites
        sites.filterMap fun site => do
          let row ← rowAt site
          guard (row.instruction.opcode == 0x3c)
          row.inputs[0]?

/-- Original operands replaced by the actual reading representation. A CALL
    still prints its output offset and capacity; LOG topics and CREATE's
    value/salt likewise survive. Hidden source copies still need their source
    offset/length, and EXTCODECOPY's address is an implicit `code_at` operand
    of ByteText.sourceText even though it is absent from Value.exprs. -/
def Plan.omitInputs (plan : Plan) (pc : Nat) (op : UInt8) : List Nat :=
  if plan.content.loads.contains pc || plan.loads.contains pc || plan.buffers.loads.contains pc then [0]
  else if plan.content.consumers.contains pc then
    ((MemoryBytes.consumerIndex op).map fun i => [i,i+1]).getD []
  else if !plan.memory.contains pc && plan.content.captures.contains pc then
    if [0x52,0x53,0x37,0x39,0x3e].contains op then [0]
    else if op == 0x3c then [1]
    else if op == 0x5e then [0,1,2]
    else []
  else if plan.hiddenStores.contains pc && op == 0x3e then [0]
  else []

/-- The capture replaces these original operand uses, rather than adding a
    second evaluation. Visible source-copy operations retain an independent
    set of arguments: their explicit copy and their byte snapshot are both
    printed. Word stores instead write the one captured byte value, except
    for the printer's safe literal/already-sampled-word shortcut. -/
private def Plan.sharedInputs (plan : Plan) (pc : Nat) (op : UInt8) : List Nat :=
  if !plan.content.captures.contains pc || plan.content.consumers.contains pc ||
      plan.content.loads.contains pc then []
  else if op == 0x52 || op == 0x53 then [1]
  else if !plan.memory.contains pc then
    if [0x37,0x39,0x3e].contains op then [1,2]
    else if op == 0x3c then [0,2,3]
    else []
  else []

/-- Keep captured RHS values and raw-store operands live. Forwarded loads
    remain read-point snapshots (`vPC = memN`): substituting a mutable memN
    name at a later consumer could read a subsequent capture instead.
    The actual executable's `Program.valueFlow` is not changed here. -/
def Plan.flow (plan : Plan) (source : ByteArray) (lines : Array SSA.Line)
    (mode : MemoryMode) (old : DefUse) : DefUse :=
  -- DefUse.compile is indexed from byte zero. A standalone absolute-PC
  -- slice must retain its definitions rather than reuse mismatched indices.
  if (lines[0]?.any (·.pc != 0)) || lines.any (·.pc ≥ source.size) then {} else
  let rows := Std.HashMap.ofList (lines.toList.map fun row => (row.pc,row))
  let at_ := fun pc =>
    let r := mode.ruleAt pc
    let parts := r.bytes.map fun xs => xs.zipIdx.map fun (op,k) =>
      (r.byteSources[k]?.join,match op with | .input n => some n | _ => none)
    let stable := r.bytes.any fun xs => xs.zipIdx.all fun (op,k) => match op with
      | .argument _ => (r.byteSources[k]?.join).isSome
      | _ => true
    {copy := (plan.content.scalarAliases[pc]?).bind fun
       | .ref r@(.word _) => some r
       | _ => none
     constantResult := (plan.content.scalarAliases[pc]?).any fun e => e matches .lit _
     word := if plan.loads.contains pc || plan.buffers.loads.contains pc then none else r.wordSource
     bytes := parts, immutableBytes := stable
     inputWrite := r.stored.bind fun op => match op with | .input n => some n | _ => none
     hiddenStore := plan.hiddenStores.contains pc && !plan.buffers.captures.contains pc &&
       !plan.content.captures.contains pc && source[pc]?.getD 0 != 0x3e
     omitInputs := plan.omitInputs pc (source[pc]?.getD 0)
     sharedInputs := plan.sharedInputs pc (source[pc]?.getD 0)
     extra := plan.contentUsesWithRows pc (rows[·]?) : MemoryUses}
  if old.enabled then Id.run do
    let mut result := DefUse.compile source (lines.toList.map (·.instruction)) old.entries at_
    -- A proven repeated storage read names a word that was sampled earlier.
    -- Keep that source sample as a binding even when the old graph used to
    -- inline it only once: the new alias can survive another effect or a
    -- block interface. Pure/literal source values need no new sampling.
    for (_,alias) in plan.content.scalarAliases.toList do
      if let .ref ref := alias then
        if let .word producer := result.original ref then
          result := {result with
            single := if DefUse.immutable (source[producer]?.getD 0) then result.single
              else result.single.erase producer
            dead := result.dead.erase producer
            captured := result.captured.insert producer}
    -- A saved byte value may outlive later storage/call effects. Such a
    -- sample must stay at its source checkpoint. Pure computations over
    -- captured operands, however, may still inline into their one consumer:
    -- keeping a producer live is not a reason to force an extra scalar name.
    for line in lines do
      for ref in (plan.contentUsesWithRows line.pc (rows[·]?)).eraseDups do
        -- Counted dependencies use the canonical copy source. Preserve its
        -- sampling restriction as well as the source-addressed alias that
        -- still appears in a captured byte expression.
        for ref in [ref,result.original ref].eraseDups do
          if let .word producer := ref then
            result := {result with
              single := if DefUse.immutable (source[producer]?.getD 0) then result.single
                else result.single.erase producer
              dead := result.dead.erase producer
              captured := result.captured.insert producer}
    return result
  else old

end Decompiler.MemoryPresentation
