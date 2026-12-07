import Decompiler.DSL
import Decompiler.Memory.Text
import Decompiler.Opcode
import Decompiler.Reading.Destinations

namespace Decompiler.Reading

open EvmSemantics IR

private def name (r : SSA.Ref) : String :=
  match r with
  | .word pc => s!"v{pc}"
  | .entry head index => s!"a{head}_{index}"

private def numeral (w : UInt256) : String :=
  if w.toNat < 10 then toString w.toNat else "0x" ++ (String.ofList (Nat.toDigits 16 w.toNat)).toLower

private def tag {α : Type} [Repr α] (op : α) := ((reprStr op).splitOn ".").getLast!.toLower

private def scalarName : Scalar → String
  | .unary f => tag f
  | .binary f => tag f
  | .ternary f => tag f
  | .power => "exp"

/-- Print a typed checkpoint with its SSA operands. Dropped or permuted
    values are resolved on the next use; the checkpoint still charges gas. -/
def statementText (pc : Nat) (i : Instruction) (args : List String) (padding := 0) : String :=
  let call (f : String) := f ++ "(" ++ String.intercalate ", " args ++ ")"
  let bind (value : String) := s!"v{pc} = {value}"
  let output (text : String) := if i.produced == 1 then bind text else text
  let effect (f : String) := output (call f)
  match i.action with
  | .constant value => bind (numeral (UInt256.ofNat (value.toNat <<< (8*padding))))
  | .expression op => bind (call (scalarName op))
  | .checkpoint _ => "checkpoint"
  | .context op => bind (call (tag op))
  | .environment op => effect (tag op)
  | .state op => effect (tag op.operation)
  | .hash => bind (call "keccak256")
  | .log n => call s!"log{n}"
  | .stop => "stop"
  | .invalid | .unavailable | .system .INVALID => "fault(InvalidInstruction)"
  | .system op => output ((namedCall op args).getD (call (tag op)))
  | .branch c =>
    let match_ := matchDestination (args[0]?.getD "absent")
    if c then "if " ++ args[1]?.getD "absent" ++ " != 0 { " ++ match_ ++ " }" else match_

private structure Pending where
  todo : List Nat := []
  seen : Std.HashSet Nat := {}
  heads : Std.HashSet Nat := {}
  includedLabels : Bool := false

private def Pending.add (s : Pending) (pc : Nat) (head : Bool) : Pending :=
  let seen := s.seen.contains pc
  let s := if head || seen then {s with heads := s.heads.insert pc} else s
  if seen then s else {s with todo := pc :: s.todo, seen := s.seen.insert pc}

/-- The normal continuation and shared label set suffice to visit the graph
    in linear work, including an implicit STOP outside the physical source. -/
private def discover (b : Body) : Pending := Id.run do
  let mut s := ({} : Pending).add 0 true
  for _ in [:2*b.statements.size + b.image.targets.pcs.length + 2] do
    let pc :: rest := s.todo | break
    s := {s with todo := rest}
    let address := UInt256.ofNat pc
    let i := b.atPC address
    match i.action with
    | .branch conditional =>
      if !s.includedLabels then
        s := {s with includedLabels := true}
        for label in b.image.targets.pcs do s := s.add label true
      if conditional then s := s.add (address+UInt256.ofNat i.span).toNat true
    | .stop | .invalid | .unavailable | .system .RETURN | .system .REVERT | .system .INVALID | .system .SELFDESTRUCT => pure ()
    | _ => s := s.add (address+UInt256.ofNat i.span).toNat false
  return s

private def nextNames (i : Instruction) (pc : Nat) (before : SSA.Stack) : SSA.Stack :=
  let supply := (List.range i.required).map before.peek
  let remaining := before.drop i.required
  match i.action with
  | .checkpoint _ =>
    let bound := (i.specialize supply).parallel.getD []
    {remaining with words := bound ++ remaining.words}
  | _ => if i.produced == 1 then remaining.push (.word pc) else remaining

/-- A compact listing of the executable templates. A block's named
    parameters are bound on each incoming edge. An absent operand retains
    the operation's own fault ordering. -/
def executableRows (b : Body) (mode : MemoryMode := .concrete) : String := Id.run do
  let writers := mode.writers
  let visited := discover b
  let mut out := #["entry @0()"]
  let mut names : SSA.Stack := ⟨0,0,[]⟩
  let mut expected := 0
  let mut head := 0
  let mut header := 0
  let mut needed := 0
  let mut started := false
  let mut storeValues : Std.HashMap Nat String := {}
  let mut inputNames : Std.HashMap Nat String := {}
  let closedEntry (at_ : Nat) := at_ == 0 && !b.image.targets.accepts 0
  let signature (at_ count : Nat) :=
    if closedEntry at_ then s!"block @{at_}()" else
      let params := (List.range count).map (fun d => name (.entry at_ d) ++ "?")
      let memory := (mode.ruleAt at_).parameters.map fun p => s!"mem{p}"
      s!"block @{at_}(" ++ String.intercalate ", " (params ++ [s!"...params{at_}"] ++ memory) ++ ")"
  let term (r : SSA.Ref) := match r with
    | .entry at_ _ => if closedEntry at_ then "absent" else name r
    | _ => name r
  let pack (args : SSA.Stack) (pc : Nat) :=
    let live := args.words.map term
    let suffix := if closedEntry args.block then [] else [s!"...params(@{args.block}, from={args.skipped})"]
    let memory := (mode.ruleAt pc).parameters.map fun p => s!"mem{p}"
    "(" ++ String.intercalate ", " (live++suffix++memory) ++ ")"
  let mut last := none
  for pc in visited.seen.toList.mergeSort do
    if visited.heads.contains pc || pc != expected then
      if started then
        out := out.set! header (signature head needed)
        if let some (fall,args) := last then out := out.push s!"    enter @{fall}{pack args fall}"
      inputNames := {}
      storeValues := {}
      head := pc
      needed := 0
      names := ⟨pc,0,[]⟩
      header := out.size
      out := out.push ""
      started := true
    let i := b.atPC (UInt256.ofNat pc)
    let refs := (List.range i.required).map names.peek
    for ref in refs do
      if let .entry _ d := ref then needed := max needed (d+1)
    let opc : UInt8 := match i.action with
      | .state .memoryStore => 0x52 | .state .memoryLoad => 0x51 | .hash => 0x20
      | .state .memoryByte => 0x53 | .state .memoryCopy => 0x5e
      | .environment .CODECOPY => 0x39 | .environment .CALLDATACOPY => 0x37
      | .environment .EXTCODECOPY => 0x3c | .environment .RETURNDATACOPY => 0x3e | .system .REVERT => 0xfd
      | .system .RETURN => 0xf3 | .system .CREATE => 0xf0 | .system .CALL => 0xf1 | .system .CALLCODE => 0xf2
      | .system .DELEGATECALL => 0xf4 | .system .CREATE2 => 0xf5 | .system .STATICCALL => 0xfa | .log n => UInt8.ofNat (0xa0+n) | _ => 0
    let args := refs.map term
    let rule := mode.ruleAt pc
    let memoryText := if i.action matches .expression _ then
      rule.word.map fun w => s!"v{pc} = {w.text}"
    else mode.accessText writers opc pc args s!"v{pc} = " fun idx w =>
      let site := if opc == 0x51 then rule.wordSource else rule.byteSources[idx]?.join
      if let some original := site.bind (storeValues[·]?) then original else match w with | .input p => inputNames.getD p w.text | _ => w.text
    if opc == 0x52 then storeValues := storeValues.insert pc (args[1]?.getD "absent")
    inputNames := rule.recordInput args inputNames
    let text := memoryText.getD <| statementText pc i args (b.image.padding[pc]?.getD 0)
    names := nextNames i pc names
    expected := ((UInt256.ofNat pc) + UInt256.ofNat i.span).toNat
    let statement := match i.action with
      | .branch cond =>
        let word := refs[0]?.map term |>.getD "absent"
        let choose := matchDestination word ++ " with " ++ pack names pc
        if cond then "if " ++ (refs[1]?.map term |>.getD "absent") ++ " != 0 { " ++ choose ++
            " } else { enter @" ++ toString expected ++ pack names expected ++ " }" else choose
      | .checkpoint _ => s!"{text} gas={i.fee} requires={i.required}"
      | _ => text
    let line := if i.action matches .checkpoint _ then statement
      else statement ++ s!"  // gas={i.fee} requires={i.required}"
    out := out.push s!"    @{pc} {line}"
    last := match i.action with
      | .branch _ | .stop | .invalid | .unavailable | .system .RETURN | .system .REVERT | .system .INVALID | .system .SELFDESTRUCT => none
      | _ => some (expected,names)
  if started then out := out.set! header (signature head needed)
  return String.intercalate "\n" out.toList

def executableText (b : Body) (mode : MemoryMode := .concrete) : String := withDestinations (executableRows b mode) b.image.targets

/-- The structured source layout is a presentation certificate for the
    straight translation. A changed executable is printed from its own
    operators until a new layout is recovered. -/
def sourceLayoutApplies (p : Program) : Bool := Id.run do
  let b := p.executable
  if b.statements.size != b.image.source.size then return false
  for i in [:b.statements.size] do
    let pc := UInt256.ofNat i
    if b.atPC pc != Instruction.lower b.fork (b.image.operationAt pc b.fork) then return false
  return true

end Decompiler.Reading
