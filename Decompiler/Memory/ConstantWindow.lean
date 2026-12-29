import Decompiler.Memory.ResidualControl
import Decompiler.Memory.ByteValue
import Decompiler.Reading.CallData

namespace Decompiler.MemoryPresentation.ConstantWindow

open EvmSemantics MemoryRange MemoryRangeFlow MemoryBytes

private inductive Data where
  | unknown
  | word (bytes : ByteArray)
  | code (offset : Nat)
  deriving Inhabited

private structure Writer where
  area : Window
  data : Data
  deriving Inhabited

private def at_ (s : State) (i : Nat) : Range := ((s.stack[i]?).map (·.range)).getD Range.top
private def exact (r : Range) := if r.lo == r.hi then some r.lo else none

private def event (op : UInt8) (state : State) (instruction : IR.Instruction) : Option Writer := do
  let windows := (observe state instruction).writes
  let window ← windows.head?
  if !windows.tail.isEmpty then
    return ⟨⟨Range.top,Range.top⟩,.unknown⟩
  let data := match exact (at_ state 1) with
    | some v =>
      if op == 0x52 then Data.word (IR.be32 (UInt256.ofNat v))
      else if op == 0x53 then .word ⟨#[UInt8.ofNat v]⟩
      else if op == 0x39 then .code v
      else .unknown
    | none => .unknown
  return ⟨window,data⟩

private def upper (w : Option Writer) : Nat :=
  match w with
  | some write => if write.area.size.hi == 0 then 0 else write.area.start.hi + write.area.size.hi
  | none => 0

/-- All possible writes on an incoming edge end below the successor's
    ceiling. It is safe to forget the entire ceiling table on budget failure. -/
def covered (parents : Array (List Nat)) (ends bounds : Array Nat) : Bool :=
  parents.size == ends.size && parents.size == bounds.size && (List.range parents.size).all fun dst =>
    (parents[dst]?.getD []).all fun src =>
      src < parents.size && max (bounds[src]?.getD 0) (ends[src]?.getD 0) ≤ bounds[dst]?.getD 0

private def ceilings (parents : Array (List Nat)) (ends : Array Nat) : Option { b : Array Nat // covered parents ends b = true } := Id.run do
  let mut children := Array.replicate parents.size ([] : List Nat)
  for dst in [:parents.size] do
    for src in parents[dst]! do
      if src ≥ parents.size then return none
      children := children.modify src (dst :: ·)
  let mut bounds := Array.replicate parents.size 0
  -- Only a positive possible write or an increased predecessor can change
  -- a zero initial ceiling. The final check covers all edges, including cycles.
  let mut pending := (List.range parents.size).filter fun i => ends[i]?.getD 0 != 0
  for _ in [:64*parents.size+1] do
    let src::rest := pending | break
    pending := rest
    let next := max bounds[src]! (ends[src]?.getD 0)
    for dst in children[src]! do
      if next > bounds[dst]! then
        bounds := bounds.set! dst next
        pending := dst :: pending
  if !pending.isEmpty then return none
  if valid : covered parents ends bounds then return some ⟨bounds,valid⟩ else return none

def ZeroAbove (memory : ByteArray) (limit : Nat) : Prop :=
  ∀ i, limit ≤ i → memory[i]?.getD 0 = 0

theorem empty_zero : ZeroAbove .empty 0 := by intro i _; simp

theorem write_zero {m bytes : ByteArray} {old address limit : Nat}
    (previous : ZeroAbove m old) (past : old ≤ limit) (fits : address+bytes.size ≤ limit) :
    ZeroAbove (MachineState.writeBytes m bytes address) limit := by
  intro i bound
  rw [MachineState.writeBytes_getElem?_getD,ite_eq_right (by omega)]
  exact previous i (by omega)

theorem edge_bounds {parents : Array (List Nat)} {ends bounds : Array Nat}
    (closed : covered parents ends bounds = true) {src dst : Nat}
    (exists_ : dst < parents.size) (edge : src ∈ parents[dst]?.getD []) :
    max (bounds[src]?.getD 0) (ends[src]?.getD 0) ≤ bounds[dst]?.getD 0 := by
  simp only [covered,Bool.and_eq_true,List.all_eq_true] at closed
  exact of_decide_eq_true (closed.2 dst (List.mem_range.mpr exists_) src edge).2

theorem edge_zero {parents : Array (List Nat)} {ends bounds : Array Nat}
    (closed : covered parents ends bounds = true) {src dst : Nat}
    (exists_ : dst < parents.size) (edge : src ∈ parents[dst]?.getD [])
    {m data : ByteArray} {address : Nat} (old : ZeroAbove m (bounds[src]?.getD 0))
    (writeBound : data.size ≠ 0 → address+data.size ≤ ends[src]?.getD 0) :
    ZeroAbove (MachineState.writeBytes m data address) (bounds[dst]?.getD 0) := by
  have limit := edge_bounds closed exists_ edge
  by_cases empty : data.size = 0
  · intro i hi
    rw [MachineState.writeBytes_getElem?_getD,ite_eq_right (by omega)]
    exact old i (by omega)
  · exact write_zero old (by omega) (Nat.le_trans (writeBound empty) (by omega))

private def readByte (source : ByteArray) (data : Data) (offset : Nat) : Option UInt8 :=
  match data with
  | .unknown => none
  | .word bytes => bytes[offset]?
  | .code start => some (source[start+offset]?.getD 0)

/-- From newest to oldest, assign only bytes still missing. An uncertain
    overlapping write refuses the query. A call output is an unknown prefix
    of its capacity and can only be skipped when it misses the pending bytes. -/
private def sample (source : ByteArray) (graph : ResidualControl.Data) (events : Array (Option Writer))
    (bounds : Option (Array Nat)) (site start width : Nat) : Option ByteArray := Id.run do
  if width > 256 then return none
  let mut slots := Array.replicate width (none : Option UInt8)
  let mut missing := width
  let mut node := site
  for _ in [:192] do
    if let some limit := bounds.bind (·[node]?) then
      if limit < start+width then
        for k in [limit-start:width] do
          if slots[k]!.isNone then
            slots := slots.set! k (some 0)
            missing := missing-1
    if missing == 0 then return some ⟨slots.map (·.getD 0)⟩
    let [pred] := graph.parents[node]?.getD [] | return none
    node := pred
    let some w := events[pred]?.join | continue
    let first := w.area.start.lo
    let end_ := w.area.start.hi + w.area.size.hi
    if w.area.size.hi == 0 || start+width ≤ first || end_ ≤ start then continue
    for k in [first-start:min width (end_-start)] do
      if slots[k]!.isSome then continue
      if w.area.start.lo != w.area.start.hi || w.area.size.lo != w.area.size.hi then return none
      let some b := readByte source w.data (start+k-first) | return none
      slots := slots.set! k (some b)
      missing := missing-1
    if missing == 0 then return some ⟨slots.map (·.getD 0)⟩
  return none

private def consensus (get : Nat → Option ByteArray) : (ids : List Nat) →
    Option { bytes : ByteArray // ∀ id ∈ ids, get id = some bytes }
  | [] => none
  | first::rest =>
    match found : get first with
    | none => none
    | some bytes =>
      if agree : rest.all (fun id => decide (get id = some bytes)) then
        some ⟨bytes, by
          intro id member
          rcases List.mem_cons.mp member with rfl | later
          · exact found
          · exact of_decide_eq_true (List.all_eq_true.mp agree _ later)⟩
      else none

private def errorSelector : ByteArray := ⟨#[8,195,121,160]⟩

def encodeError (message : String) : ByteArray :=
  let bytes := message.toUTF8
  errorSelector ++ IR.be32 32 ++ IR.be32 (UInt256.ofNat bytes.size) ++ bytes ++
    (⟨Array.replicate ((32-bytes.size%32)%32) 0⟩ : ByteArray)

private def errorMessage? (data : ByteArray) : Option String := do
  guard (data.size ≥ 68 && data.extract 0 4 == errorSelector)
  let n := EvmSemantics.Data.Bytes.bytesToBigEndianNat (data.extract 36 68)
  guard (n ≤ data.size-68)
  String.fromUTF8? (data.extract 68 (68+n))

/-- Accept the ABI spelling only when it preserves the entire buffer,
    including the offset word, UTF-8 byte count and every padding byte. -/
def errorString? (data : ByteArray) : Option String :=
  (errorMessage? data).filter (fun message => decide (encodeError message = data))

theorem errorString?_exact {data : ByteArray} {message : String}
    (selected : errorString? data = some message) : encodeError message = data :=
  of_decide_eq_true (Option.filter_eq_some_iff.mp selected).2

structure Results where
  absolute : Std.HashMap Nat ByteArray := {}
  /-- Individual successful instances of a REVERT whose bytes are not
      universal. Missing context indices deliberately have no interpretation. -/
  partialErrors : Std.HashMap Nat (Std.HashMap Nat String) := {}
  terminalRanges : Std.HashMap Nat (Std.HashMap Nat (Nat × Nat)) := {}
  deriving Inhabited

/-- A reader can be published only when *every* certified context gives
    the same fully known bytes. Different concrete buffer bases are allowed. -/
def analyzeContexts (plan : MemoryRangeFlow.Plan) (graph : ResidualControl.Plan plan)
    (wanted : Option (Std.HashSet Nat) := none) : Results := Id.run do
  if wanted.any (·.isEmpty) then return {}
  let body := plan.body
  let mut events := #[]
  let mut readers : Std.HashMap Nat (List Nat) := {}
  for (key,id) in graph.keys.toList.zipIdx do
    let some state := plan.states[key]? | return {}
    let pc := key.1
    let i := body.atPC (UInt256.ofNat pc)
    let op := plan.source[pc]?.getD 0
    events := events.push (event op state i)
    let demanded := match wanted with
      | some pcs => pcs.contains pc
      | none => [0x20,0x51,0xf0,0xf1,0xf2,0xf3,0xf4,0xf5,0xfa,0xfd].contains op || (0xa0 ≤ op && op ≤ 0xa4)
    if demanded then readers := readers.insert pc (id :: readers.getD pc [])
  let bounds := (ceilings graph.parents (events.map upper)).map (·.val)
  let mut result : Results := {}
  for (pc,ids) in readers.toList do
    let location := fun id => do
      let key ← graph.keys[id]?
      let state ← plan.states[key]?
      let window ← (observe state (body.atPC (UInt256.ofNat pc))).reads.head?
      return (← exact window.start, ← exact window.size)
    let get := fun id => do
      let (start,width) ← location id
      sample plan.source graph.toData events bounds id start width
    if plan.source[pc]? == some 0xfd then
      let fixed := Std.HashMap.ofList (ids.filterMap fun id => do
        let pair ← location id
        guard (pair.2 ≥ 68 && pair.2 ≤ 324)
        return (id,pair))
      if !fixed.isEmpty then result := {result with terminalRanges := result.terminalRanges.insert pc fixed}
      let samples := Std.HashMap.ofList (ids.filterMap fun id => (get id).map (id,·))
      if let some agreed := consensus (samples[·]?) ids then
        result := {result with absolute := result.absolute.insert pc agreed.val}
      else
        let messages := Std.HashMap.ofList (samples.toList.filterMap fun (id,data) =>
          (errorString? data).map (id,·))
        if !messages.isEmpty then
          result := {result with partialErrors := result.partialErrors.insert pc messages}
    else if let some agreed := consensus get ids then
      result := {result with absolute := result.absolute.insert pc agreed.val}
  return result

def analyze (plan : MemoryRangeFlow.Plan) (graph : ResidualControl.Plan plan)
    (wanted : Option (Std.HashSet Nat) := none) : Std.HashMap Nat ByteArray :=
  (analyzeContexts plan graph wanted).absolute

private inductive Image where
  | empty
  | chunk (w : UInt256) (width : Nat)
  | append (l r : Image)

private def Image.value : Image → MemoryBytes.Value
  | .empty => .empty
  | .chunk w n => if n == 32 then .word (.lit w) else .slice (.word (.lit w)) (.lit 0) (.lit (UInt256.ofNat n))
  | .append l r => .concat l.value r.value

private theorem Image.independent (image : Image) (a b : Environment) :
    image.value.eval a = image.value.eval b := by
  induction image with
  | empty => rfl
  | chunk w n => by_cases h : n = 32 <;> simp [Image.value,h,MemoryBytes.Value.eval,Expr.eval]
  | append l r hl hr => simp only [Image.value,MemoryBytes.Value.eval,hl,hr]

private def emptyEnv : Environment := ⟨fun _ => 0,fun _ _ => .empty,fun _ => .empty,fun _ _ => 0,fun _ => .empty⟩

/-- The encoding admits a deterministic literal only after replaying its
    actual evaluator and comparing every emitted byte with the query. -/
def literal? (data : ByteArray) :
    Option { v : MemoryBytes.Value // ∀ env, (v.eval env).map Sequence.toBytes = some data } := Id.run do
  let mut image := Image.empty
  let mut pos := 0
  for _ in [:(data.size+31)/32+1] do
    if pos == data.size then break
    let width := if pos == 0 && data.size%32 == 4 then 4 else min 32 (data.size-pos)
    let chunk := data.extract pos (pos+width)
    let w := UInt256.ofNat (EvmSemantics.Data.Bytes.bytesToBigEndianNat chunk * 256^(32-width))
    let part := Image.chunk w width
    image := if pos == 0 then part else .append image part
    pos := pos+width
  if valid : (image.value.eval emptyEnv).map Sequence.toBytes = some data then
    return some ⟨image.value, fun env => (congrArg (Option.map Sequence.toBytes) (image.independent env emptyEnv)).trans valid⟩
  else return none


end Decompiler.MemoryPresentation.ConstantWindow
