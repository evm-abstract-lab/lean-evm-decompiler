import Decompiler

namespace Regression.Reading

open Decompiler Decompiler.Reading EvmSemantics EvmSemantics.EVM

private def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)

private structure Frame where
  loopId : Option Nat
  joinId : Option Nat
  next : Route
  origins : SSA.Origins := .unknown

/-- Resolve lexical transfers exactly as in the listing, including the follow
    *outside* a named block or the next round of the correct enclosing loop. -/
private def resolve (l : Layout) (route : Route) (frames : List Frame) (pred : Option Nat) : Option (Route × List Frame) := Id.run do
  let admitted (f : Frame) := match f.origins with
    | .known pcs => pred.any pcs.contains
    | .unknown => true
  let mut r := route
  let mut k := frames
  for _ in [:frames.length+2] do
    match r with
    | .placed _ | .eof => return some (r,k)
    | .label pc =>
      let some (_,id) := l.anchors.find? (·.1 == pc) | return none
      return some (.placed id,[])
    | .back id _ | .leave id _ =>
      let stop (f : Frame) := match r with
        | .back .. => f.loopId == some id
        | _ => f.joinId == some id
      let f::rest := k.dropWhile (!stop ·) | return none
      if !admitted f then return none
      r := f.next
      k := rest
    | .joined =>
      let f::rest := k.dropWhile (·.loopId.isSome) | return none
      if !admitted f then return none
      r := f.next
      k := rest
  return none

private inductive Event where
  | terminal | sourceEscape
  | transfer (i : Nat) (test : Bool) (operand : Nat)

private def canEscape : Region → Bool
  | .payloadCases _ b => canEscape b
  | .sharedGuard .. => true
  | .seq a b => canEscape a || canEscape b
  | .single k b | .postLoop k b | .preLoop _ k _ b | .failPath k b =>
    !(k matches .literal _) || canEscape b
  | .diamond k _ a b => !(k matches .literal _) || canEscape a || canEscape b
  | .require_ k _ => !(k matches .literal _)
  | _ => false

private def transfer (piece : Piece) (states : Array State) (first : Nat) : IO Event := do
  let start := states[first]!
  for i in [first:states.size-1] do
    let s := states[i]!
    let t := states[i+1]!
    if t.isDone then return .terminal
    if t.callStack.length != start.callStack.length then continue
    let word := (s.stack[0]?.map UInt256.toNat).getD 0
    let test := (s.stack[1]?.map UInt256.toNat).getD 0 != 0
    match piece.exit with
    | .fixed _ => if s.pc.toNat+1 == piece.endPC then return .transfer (i+1) true word
    | .branch site .. | .guard_ site .. | .openJump site .. =>
      if s.pc.toNat == site then return .transfer (i+1) test word
    | .table _ _ =>
      if s.decodedOp == some .JUMPI && (test || s.pc.toNat+1 == piece.endPC) then
        let .switchWord depth _ := piece.body | throw (IO.userError "invalid switch")
        let some key := start.stack[depth]? | throw (IO.userError "missing selector")
        return .transfer (i+1) test key.toNat
    | .fall next =>
      if t.pc.toNat == next then return .transfer (i+1) true 0
      if t.pc.toNat < piece.pc || t.pc.toNat ≥ piece.endPC then
        if canEscape piece.body then return .sourceEscape
        throw (IO.userError s!"unexpected escape @{s.pc.toNat} -> {t.pc.toNat}")
    | .island _ =>
      if t.pc.toNat < piece.pc || t.pc.toNat ≥ piece.endPC then return .transfer (i+1) true t.pc.toNat
    | .halt => pure ()
  throw (IO.userError s!"source trace truncated inside @{piece.pc}")

/-- Sample the predecessor valuation before rebinding its successor's slots.
    This also checks shared definitions, DUP, SWAP and CALL results on real runs. -/
private def checkArguments (src : Source) (states : Array State) : IO Unit := do
  let image := Graph.index src.bytes src.ops.toList
  let mut exits : Std.HashMap Nat SSA.Stack := {}
  let mut rows : Std.HashMap Nat SSA.Line := {}
  for b in image.blocks do
    if let some last := b.lines.back? then exits := exits.insert last.pc b.exitStack
    for row in b.lines do rows := rows.insert row.pc row
  let root := states.filter (fun s => s.callStack.length == states[0]!.callStack.length && s.isRunning)
  let mut entries : Std.HashMap Nat (Array UInt256) := {}
  let mut values : Std.HashMap Nat UInt256 := {}
  for i in [:root.size-1] do
    let s := root[i]!
    let next := root[i+1]!
    let pc := s.pc.toNat
    if image.blockIndex.contains pc then entries := entries.insert pc s.stack.toArray
    if (rows[pc]?).any (·.output.isSome) then
      if let some produced := next.stack.head? then values := values.insert pc produced
    let some args := exits[pc]? | continue
    let actual := next.stack.toArray
    for (depth,ref) in args.arguments (List.range actual.size) do
      let expected := match ref with
        | .word producer => values[producer]?
        | .entry block slot => (entries[block]?).bind (·[slot]?)
      check s!"wrong argument to @{next.pc.toNat}[{depth}] from @{pc}" (expected == actual[depth]?)

/-- Walk actual Osaka states through the *individual displayed occurrences*.
    Replaying the linear source alone would not exercise join, case or backedge
    ownership. Returns the number of explicit original-machine escapes taken. -/
def trace (src : Source) (l : Layout) (path : List State) : IO Nat := do
  let states := path.toArray
  let follows := l.followOrigins src
  let evidence := l.operandEvidence src
  let known := evidence.targets
  let mut scanned := 0
  let mut previous : Option Nat := none
  let mut producers : Std.HashMap Nat UInt256 := {}
  check "empty EVM trace" (!states.isEmpty)
  checkArguments src states
  let mut i := 0
  let mut route := l.root
  let mut frames := []
  for _ in [:states.size+1] do
    let pred := if i == 0 then none else (states[i-1]?).map (·.pc.toNat)
    let some (r,outer) := resolve l route frames pred |
      throw (IO.userError s!"unbound transfer or missing concrete predecessor {pred} at state {i}")
    if r == .eof then
      check "implicit end at wrong PC" (states[i]!.pc.toNat == src.endPC)
      return 0
    let .placed id := r | throw (IO.userError "invalid materialized arm")
    let p := l.nodes[id]!
    -- Snapshot only the caller. A reentrant invocation of the same bytecode
    -- must not replace what the suspended caller produced.
    for j in [scanned:i+1] do
      let now := states[j]!
      if now.callStack.length == states[0]!.callStack.length && now.isRunning then
        if let some pc := previous then producers := producers.insert pc (now.stack.head?.getD 0)
        previous := some now.pc.toNat
    scanned := i+1
    if let some args := evidence.entries[id]? then
      for (origin,depth) in args.toList.zipIdx do
        if let some r := origin then
          let expected := match r with
            | .literal w => some w
            | .producer pc => producers[pc]?
          check s!"incorrect source for occurrence {id} at PC {p.pc}, input {depth}"
            (expected.isSome && expected == states[i]!.stack[depth]?)
    let some piece := src.pieces[p.pc]? | throw (IO.userError "missing source fragment")
    check s!"listing entered @{p.pc} but EVM is at @{states[i]!.pc.toNat}" (states[i]!.pc.toNat == p.pc)
    match ← transfer piece states i with
    | .terminal => return 0
    | .sourceEscape => return 1
    | .transfer next test word =>
      if let some proved := known[id]? then
        check s!"wrong certified operand at occurrence {id}, PC {p.pc}" (proved == word)
      let actual := states[next]!.pc.toNat
      check s!"wrong scheduled destination from @{p.pc}" (p.resume l.nodes src.endPC piece.exit test word == some actual)
      match piece.exit.choose p.targets test word with
      | .halted => throw (IO.userError "lost continuation")
      | .source pc =>
        check "fallback changed operand" (actual == pc && (src.labels.contains pc || (piece.exit matches .island ..)))
        return 1
      | .arm n =>
        let some arm := p.arms[n]? | throw (IO.userError "missing chosen case")
        frames := outer
        if let some b := p.binder then frames := ⟨some b,none,.placed id,.unknown⟩ :: frames
        if let some (_,follow) := p.follow then frames := ⟨none,p.joinBinder,follow,follows[id]?.getD .unknown⟩ :: frames
        route := arm
        i := next
  throw (IO.userError "listing failed to finish the source trace")

def prepareLayout (p : Program) : IO (Source × Layout) := do
  let [⟨.control tree,rows⟩] := p | throw (IO.userError "missing region tree")
  let some src := source? tree rows | throw (IO.userError "missing source-fragment table")
  let some checked := layout? src | throw (IO.userError "reading plan failed admission")
  return (src,checked.val)

def rejects : IO Unit := do
  let raw := Hex.hexToBytes "5f3580600114601f57806001146028578060021460285760035f5260205ff35b60015f5260205ff35b60025f5260205ff3"
  let (src,l) ← prepareLayout (decompile fullTrace raw)
  let some idx := l.nodes.findIdx? (fun p => src.pieces[p.pc]?.any (fun s => s.exit matches .table ..)) |
    throw (IO.userError "missing selector table")
  let change (f : Occurrence → Occurrence) := {l with nodes := l.nodes.modify idx f}
  check "missing switch default accepted" (!(change (fun p => {p with arms := p.arms.dropLast})).check src)
  check "wrong switch body accepted" (!(change (fun p => {p with arms := p.arms.reverse})).check src)
  check "orphan occurrence accepted" (!({l with nodes := l.nodes.push l.nodes[idx]!}).check src)
  check "an unbound loop accepted" (!(change (fun p => {p with arms := .back 999 31 :: p.arms.drop 1})).check src)
  check "an unbound join accepted" (!(change (fun p => {p with arms := .leave 999 31 :: p.arms.drop 1})).check src)
  let img := raw ++ Hex.hexToBytes "fe"
  let [⟨.control tree,rows⟩] := decompile fullTrace img | throw (IO.userError "missing whole program")
  let corrupt := rows.map fun x => if x.pc == 0 then {x with inputs := [.entry 0 255]} else x
  check "forged SSA bindings admitted into the layout" (source? tree corrupt).isNone
  let (src,l) ← prepareLayout (decompile fullTrace img)
  check "unprinted trailing code accepted" (!l.raw.isEmpty && !({l with raw := #[]}).check src)
  check "raw remainder overlaps a normal placement" (!({l with raw := l.raw.push (src.start,src.endPC)}).check src)
  let (src,_) ← prepareLayout (decompile fullTrace raw)
  let some label := (layout? src {perContext := 1, copies := 0, depth := 1}) |
    throw (IO.userError "small budget dropped the whole source")
  check "shared address has no independent label" (!label.val.anchors.isEmpty && !({label.val with anchors := #[]}).check src)
  let stats := listingCounts "goto L3\n0x01 => goto L8\nif x { goto L2 }\n/* Error(\"=> goto L4\") */\n_ => evm { jump(v7) }\n@1 JUMP v2"
  check "textual transfer statistics" (stats.printedGotos == 3 && stats.checkedOrResidualJumps == 1 && stats.rawJumpOpcodes == 1)
  let suffixProgram : Program := [⟨.control tree,rows⟩,⟨.stop,#[]⟩]
  check "inserted an implicit STOP in a composed program" (render suffixProgram == renderSourceOrder suffixProgram)
  let open_ := Exit.openJump 5 true 6 {}
  check "taken invalid operand aliased fallthrough" (open_.choose [9] true 6 == .source 6)
  check "untaken JUMPI inspected invalid operand" (open_.choose [9] false 666 == .arm 1)

end Regression.Reading
