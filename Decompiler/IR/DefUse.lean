import Decompiler.SSA
import Decompiler.Reading.WordSources
import Decompiler.Word

namespace Decompiler.IR
open EvmSemantics EVM SSA

structure MaskUse where
  bits : UInt256
  argument : Nat
  deriving DecidableEq, Repr

/-- Semantic uses supplied by the verified memory pass. A linked use reads
    the RHS sampled at that store. The meter still has the original operands. -/
structure MemoryUses where
  word : Option Nat := none
  bytes : Option (List (Option Nat × Option Nat)) := none
  immutableBytes : Bool := false
  inputWrite : Option Nat := none
  hiddenStore : Bool := false
  /-- Additional sampled operands of a recovered byte expression. Reading
      analyses supply these at the original capture/consumer; the ordinary
      executable pass leaves this list empty. They must remain definitions,
      rather than being re-evaluated after a later storage/call effect. -/
  extra : List Ref := []
  deriving Inhabited

/-- Executable def-use graph. Copies use their original definition, and a
    sampled single-use operand is delivered directly to its consuming site. -/
structure DefUse where
  enabled : Bool := false
  single : Std.HashMap Nat Nat := {}
  localUses : Std.HashMap Nat Nat := {}
  exportUses : Std.HashMap Nat Nat := {}
  blockEffect : Std.HashMap Nat Nat := {}
  dead : Std.HashSet Nat := {}
  liveOut : Std.HashSet Nat := {}
  captured : Std.HashSet Nat := {}
  byteRefs : Std.HashMap Nat (List (Option Ref)) := {}
  masks : Std.HashMap Nat MaskUse := {}
  addresses : Std.HashSet Nat := {}
  entries : Std.HashMap Nat Reading.Operand.WordSources := {}
  copies : Std.HashMap Nat Ref := {}
  deriving Inhabited

private def pureOp (op : UInt8) :=
  (Word.unary op).isSome || (Word.binary op).isSome || op == 0x08 || op == 0x09

def DefUse.immutable (op : UInt8) := pureOp op || op == 0x35
def DefUse.ordered (op : UInt8) := op == 0x54 || op == 0x5c || op == 0x31 || op == 0x3b || op == 0x3f

private def wiring (op : UInt8) := op == 0x50 || op == 0x5b || (0x80 ≤ op && op ≤ 0x9f)
private def literal (op : UInt8) := 0x5f ≤ op && op ≤ 0x7f

def DefUse.resultMask (flow : DefUse) (pc : Nat) : Option UInt256 :=
  if flow.addresses.contains pc then some (UInt256.ofNat (2^160-1)) else (flow.masks[pc]?).map MaskUse.bits

def DefUse.refMask (flow : DefUse) : Ref → Option UInt256
  | .word pc => flow.resultMask pc
  | .entry b d => (Reading.Operand.lookup (flow.entries.getD b #[]) d).bind fun
    | .producer pc => flow.resultMask pc
    | _ => none

def DefUse.original (flow : DefUse) (r : Ref) : Ref := match r with
  | .word p => flow.copies.getD p r
  | .entry .. => r

private structure OperationUses where
  pc : Nat
  opcode : UInt8
  inputs : List Ref
  output : Bool
  observable : Bool
  hashValue : Bool
  lastEffect : Nat

/-- Count real consumers backwards after substituting copies, connecting
    verified byte uses to their stores, and propagating cross-block formal
    demands. Unresolved dynamic jumps conservatively export reaching stacks. -/
def DefUse.compile (source : ByteArray) (code : List Instr)
    (entries : Std.HashMap Nat Reading.Operand.WordSources := {})
    (memory : Nat → MemoryUses := fun _ => {}) : DefUse := Id.run do
  let mut labels : Std.HashSet Nat := {}
  let mut scanPC := 0
  for i in code do
    if i.opcode == 0x5b then labels := labels.insert scanPC
    scanPC := scanPC + i.size
  let endPC := scanPC
  let mut flow : DefUse := {enabled := true, entries}
  let mut pc := 0
  let mut head := 0
  let mut stack : Stack := ⟨0,0,[]⟩
  let mut words := entries.getD 0 #[]
  let mut exported : Std.HashSet Nat := {}
  let mut exportCount : Std.HashMap Nat Nat := {}
  let mut literals : Std.HashMap Nat UInt256 := {}
  let mut stores : Std.HashMap Nat Ref := {}
  let mut inputs : Std.HashMap Nat Ref := {}
  let mut rows : Array OperationUses := #[]
  let mut rowIndex : Std.HashMap Nat Nat := {}
  let mut exitStacks : Std.HashMap Nat Stack := {}
  let mut preds : Std.HashMap Nat (List Nat) := {}
  let mut openExits : List Nat := []
  let mut lastEffect := 0
  let keepLive (used : Std.HashSet Nat) (s : Stack) (f : DefUse) :=
    s.words.foldl (fun acc r =>
      let acc := match r with | .word p => acc.insert p | _ => acc
      match f.original r with | .word p => acc.insert p | _ => acc) used
  for i in code do
    let op := i.opcode
    if op == 0x5b && pc != head then
      exitStacks := exitStacks.insert head stack
      flow := {flow with blockEffect := flow.blockEffect.insert head lastEffect}
      preds := preds.insert pc (head :: preds.getD pc [])
      head := pc
      stack := ⟨pc,0,[]⟩
      words := entries.getD pc #[]
      stores := {}
      inputs := {}
      lastEffect := 0
    let (row,next) := SSA.bind pc stack i
    let args := row.inputs.map flow.original
    let facts := memory pc
    let mut copy := facts.word.bind (stores[·]?)
    if literal op then literals := literals.insert pc (UInt256.ofNat i.pushedValue)
    if [0x30,0x32,0x33].contains op then flow := {flow with addresses := flow.addresses.insert pc}
    if op == 0x16 then
      for (r,k) in args.zipIdx do
        if let .word p := r then
          if let some bits := literals[p]? then
            let index := 1-k
            flow := {flow with masks := flow.masks.insert pc ⟨bits,index⟩}
            if let some other := args[index]? then
              if flow.refMask other == some bits then copy := some other
            break
    if let some r := copy then
      flow := {flow with copies := flow.copies.insert pc r}
      if let .word src := r then flow := {flow with captured := flow.captured.insert src}
    if op == 0x52 then
      if let some rhs := args[1]? then stores := stores.insert pc rhs
    let refs := facts.bytes.map fun parts => parts.map fun (writer,input) =>
      writer.bind (stores[·]?) <|> input.bind (inputs[·]?)
    if let some xs := refs then
      if xs.any Option.isSome then flow := {flow with byteRefs := flow.byteRefs.insert pc xs}
    if let some index := facts.inputWrite then
      if let some rhs := args[1]? then inputs := inputs.insert index rhs
    let operands := (if let some xs := refs then xs.filterMap id ++ args.drop 2
      else if copy.isSome || wiring op || facts.hiddenStore then [] else args) ++ facts.extra
    for ref in facts.extra do
      if let .word producer := ref then
        flow := {flow with captured := flow.captured.insert producer}
    let hashValue := op == 0x20 && facts.immutableBytes
    let observable := copy.isNone && !wiring op && !literal op && !DefUse.immutable op && !facts.hiddenStore
    let barrier := observable && !DefUse.ordered op && !hashValue
    rowIndex := rowIndex.insert pc rows.size
    rows := rows.push ⟨pc,op,operands,row.output.isSome,observable,hashValue,lastEffect⟩
    if barrier then lastEffect := pc
    if op == 0x56 || op == 0x57 then
      let litTarget := match args[0]? with
        | some (.word p) => literals[p]?.map UInt256.toNat
        | _ => none
      let target? := litTarget <|> match Reading.Operand.lookup words 0 with
        | some (.literal t) => some t.toNat
        | _ => none
      if let some t := target? then
        if labels.contains t then preds := preds.insert t (head :: preds.getD t [])
      else openExits := head :: openExits
      if op == 0x57 && pc + i.size < endPC then
        preds := preds.insert (pc + i.size) (head :: preds.getD (pc + i.size) [])
    words := Reading.Operand.transferWords pc (Reading.Operand.callerAtPC source pc) true words
    pc := pc+i.size
    if SSA.boundaryAfter i then
      exitStacks := exitStacks.insert head next
      flow := {flow with blockEffect := flow.blockEffect.insert head lastEffect}
      head := pc
      stack := ⟨pc,0,[]⟩
      words := entries.getD pc #[]
      stores := {}
      inputs := {}
      lastEffect := 0
    else stack := next
  if head < endPC && !exitStacks.contains head then
    exitStacks := exitStacks.insert head stack
    flow := {flow with blockEffect := flow.blockEffect.insert head lastEffect}
  let mut liveRefs : Std.HashSet Ref := {}
  let mut refTodo : List Ref := []
  let mut overflowed := false
  for r in rows do
    if r.observable || !r.output then refTodo := r.inputs ++ refTodo
  for bpc in openExits.eraseDups do
    if let some s := exitStacks[bpc]? then
      exported := keepLive exported s flow
      for x in s.words do
        refTodo := flow.original x :: x :: refTodo
      for k in [:48] do
        if s.skipped + k < 64 then
          refTodo := .entry bpc (s.skipped + k) :: refTodo
  for _ in [:64 * rows.size + 1024] do
    let r :: rest := refTodo | break
    refTodo := rest
    if liveRefs.contains r then continue
    liveRefs := liveRefs.insert r
    match r with
    | .word p =>
      if let some idx := rowIndex[p]? then
        if let some row := rows[idx]? then
          refTodo := row.inputs ++ refTodo
    | .entry bpc d =>
      if d ≥ 64 then
        overflowed := true
      else
        for predPC in preds.getD bpc [] do
          if let some exitS := exitStacks[predPC]? then
            let raw := exitS.peek d
            let orig := flow.original raw
            if let .word p := raw then
              exported := exported.insert p
              exportCount := exportCount.insert p (exportCount.getD p 0 + 1)
            match orig with
            | .word p =>
              exported := exported.insert p
              if orig != raw then exportCount := exportCount.insert p (exportCount.getD p 0 + 1)
              if !liveRefs.contains (.word p) then refTodo := .word p :: refTodo
            | .entry _ _ =>
              if !liveRefs.contains orig then refTodo := orig :: refTodo
  if !refTodo.isEmpty || overflowed then
    for (_,exitS) in exitStacks.toList do
      exported := keepLive exported exitS flow
  let mut once : Std.HashMap Nat Nat := {}
  let mut localCount : Std.HashMap Nat Nat := {}
  let mut multiple := exported
  let mut finalUse : Std.HashMap Nat Nat := {}
  let mut barriers : Std.HashMap Nat Nat := {}
  let mut single := {}
  let mut dead := {}
  for r in rows.reverse do
    let used := multiple.contains r.pc || once.contains r.pc
    barriers := barriers.insert r.pc r.lastEffect
    if !used && r.output && (DefUse.immutable r.opcode || flow.copies.contains r.pc) then dead := dead.insert r.pc
    if used || r.observable || !r.output then
      for input in r.inputs do
        if let .word p := input then
          localCount := localCount.insert p (localCount.getD p 0 + 1)
          if once.contains p then multiple := multiple.insert p else once := once.insert p r.pc
    if multiple.contains r.pc || flow.copies.contains r.pc then continue
    let some u := once[r.pc]? | continue
    let end_ := finalUse.getD u u
    if DefUse.immutable r.opcode || r.hashValue || (DefUse.ordered r.opcode && barriers.getD end_ 0 ≤ r.pc) then
      single := single.insert r.pc u
      finalUse := finalUse.insert r.pc end_
  return {flow with single,localUses := localCount,exportUses := exportCount,dead,liveOut := exported}

end Decompiler.IR
