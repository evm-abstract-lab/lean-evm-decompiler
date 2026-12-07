import Decompiler.IR.Memory
import Std.Data.HashSet

namespace Decompiler.IR

def Flow.Operand.text : Flow.Operand → String
  | .literal v => if v.toNat < 10 then toString v.toNat else "0x" ++ (String.ofList (Nat.toDigits 16 v.toNat)).toLower
  | .caller => "msg.sender"
  | .payment => "msg.value"
  | .input p => s!"calldata.word({p})"
  | .argument p => s!"mem{p}"

/-- A proved calldata word may already have an SSA name in this block.
    Using the original RHS avoids spelling a second load in the consumer. -/
def Flow.Rule.recordInput {α} (rule : Flow.Rule) (args : List α) (names : Std.HashMap Nat α) :=
  match rule.stored,args[1]? with
  | some (.input p),some source => names.insert p source
  | _,_ => names

def namedCall (op : EvmSemantics.Operation.SystemOps) (args : List String) (multiline := false) : Option String := do
  let i ← Flow.callInputIndex op
  let name := ((reprStr op).splitOn ".").getLast!.toLower
  let arg (k : Nat) := args[k]?.getD "?"
  let fields := ["gas=" ++ arg 0,"target=" ++ arg 1] ++ (if i == 3 then ["value=" ++ arg 2] else []) ++
    ["input_offset=" ++ arg i,"input_size=" ++ arg (i+1),"output_offset=" ++ arg (i+2),"output_size=" ++ arg (i+3)]
  let content := if multiline then "\n    " ++ String.intercalate ",\n    " fields ++ "\n"
    else String.intercalate ", " fields
  return "evm." ++ name ++ "(" ++ content ++ ")"

def MemoryMode.writers (mode : MemoryMode) : Std.HashSet Nat := Id.run do
  let uses := match mode with
    | .concrete => #[] | .words us | .regions us _ | .checked us _ _ => us
  let mut set := {}
  for (use,pc) in uses.toList.zipIdx do
    let proof := mode.ruleAt pc
    if proof.word.isSome || proof.bytes.isSome || proof.call.any (fun w => w.input.size == some 0) then continue
    for site in use.first ++ use.second ++ (use.pieces :: use.alternatives).flatMap (fun xs => xs.map (·.site)) do
      set := set.insert site
  return set

private def originText (sites : List Nat) :=
  let refs := sites.map fun pc => s!"word@{pc}"
  if let [x] := refs then x else "phi(" ++ String.intercalate ", " refs ++ ")"

private def pieceText (p : BytePiece) :=
  let src := if p.word then s!"be32(word@{p.site})" else s!"bytes@{p.site}"
  if p.word && p.offset == 0 && p.size == 32 then src else s!"slice({src}, {p.offset}, {p.size})"

/-- Source-site names refer to dynamic definitions carried by the current
    memory argument. 'otherwise' covers a missing, overlapping or stale origin. -/
def MemoryMode.accessText (mode : MemoryMode) (writers : Std.HashSet Nat) (opc : UInt8)
    (pc : Nat) (args : List String) (lhs : String) (showWord : Nat → Flow.Operand → String := fun _ => Flow.Operand.text)
    (multilineCalls := false) (explicitMemory := false) : Option String := Id.run do
  let p := args[0]?.getD "?"
  let v := args[1]?.getD "?"
  let regions := mode matches .regions .. | .checked ..
  let hint := mode.hintAt pc
  let use := mode.useAt pc
  let fmt (n : Nat) := if n < 10 then toString n else "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower
  let tag (xs : List Nat) := String.intercalate ", " (xs.map fmt)
  let system := if opc < 0xf0 then none else
    match EvmSemantics.EVM.Decode.opcodeOf opc with | some (.System op) => some op | _ => none
  let input := if opc == 0xf0 || opc == 0xf5 then some 1 else system.bind Flow.callInputIndex
  let arg (i : Nat) := args[i]?.getD "?"
  let start := input.map arg |>.getD p
  let count := input.map (fun i => arg (i+1)) |>.getD v
  let range := s!"memory[{start}, length={count}]"
  -- A residual access uses ordinary memory syntax. The reading planner
  -- separately keeps checked operands at other PCs and emits a capture plus
  -- mstore when a value also has to be materialized for later byte consumers.
  if explicitMemory then
    if let some op := system then
      if let some call := namedCall op args multilineCalls then return some (lhs ++ call)
    match opc.toNat with
    | 0x51 => return some (lhs ++ s!"mload({p})")
    | 0x52 => return some s!"mstore({p}, {v})"
    | 0x53 => return some s!"mstore8({p}, {v})"
    | 0x20 => return some (lhs ++ s!"keccak256(memory[{p}, length={v}])")
    | 0xf3 => return some s!"return_bytes(memory[{p}, length={v}])"
    | 0xfd => return some s!"revert_bytes(memory[{p}, length={v}])"
    | 0x37 => return some s!"calldatacopy({p}, {v}, {arg 2})"
    | 0x39 => return some s!"codecopy({p}, {v}, {arg 2})"
    | 0x3e => return some s!"returndatacopy({p}, {v}, {arg 2})"
    | 0x3c => return some s!"extcodecopy({p}, {v}, {arg 2}, {arg 3})"
    | 0x5e => return some s!"mcopy({p}, {v}, {arg 2})"
    | 0xf0 | 0xf5 =>
      let name := if opc == 0xf0 then "create" else "create2"
      return some (lhs ++ "evm." ++ name ++ "(" ++ String.intercalate ", " args ++ ")")
    | _ =>
      if 0xa0 ≤ opc && opc ≤ 0xa4 then
        return some ("log" ++ toString (opc.toNat-0xa0) ++ "(" ++
          String.intercalate ", " (s!"memory[{p}, length={v}]" :: args.drop 2) ++ ")")
  let projected := fun (xs : List BytePiece) => String.intercalate " ++ " (xs.map pieceText)
  let recipe := if use.alternatives.isEmpty then projected use.pieces else
    "choice(" ++ String.intercalate ", " ((use.pieces :: use.alternatives).map projected) ++ ")"
  let preimage := if !use.pieces.isEmpty then
    "preimage(" ++ recipe ++ ", otherwise = " ++ range ++ ")"
    else if use.first.isEmpty then range else
    let words := "be32(" ++ originText use.first ++ ")" ++
      (if use.second.isEmpty then "" else " ++ be32(" ++ originText use.second ++ ")")
    s!"preimage({words}, otherwise = {range})"
  let rule := mode.ruleAt pc
  if let some op := system then
    if let some call := namedCall op args multilineCalls then
      let mut notes := []
      if regions && !(rule.call.any fun w => w.input.size == some 0) && (!use.first.isEmpty || !use.pieces.isEmpty) then
        notes := ["input_data = " ++ preimage]
      if writers.contains pc then notes := notes ++ [s!"bytes@{pc} = returned prefix"]
      return some (lhs ++ call ++ (if notes.isEmpty then "" else "  // " ++ String.intercalate ", " notes))
  if opc == 0x51 then
    if let some ref := rule.word then return some (lhs ++ showWord 0 ref)
  if let some source := rule.bytes then
    let data := if source.isEmpty then "empty" else
      String.intercalate " ++ " (source.zipIdx.map fun (x,k) => "be32(" ++ showWord k x ++ ")")
    if opc == 0x20 then return some (lhs ++ "keccak256(" ++ data ++ ")")
    if opc == 0xf3 || opc == 0xfd then return some ((if opc == 0xf3 then "return_bytes(" else "revert_bytes(") ++ data ++ ")")
    if 0xa0 ≤ opc && opc ≤ 0xa4 then
      return some ("log" ++ toString (opc.toNat-0xa0) ++ "(" ++ String.intercalate ", " (data :: args.drop 2) ++ ")")
  if opc == 0x52 then
    if let some off := rule.offset then
      let rhs := match rule.stored with
        | some (.input _) | none => v
        | some op => op.text
      if (mode.ruleAt (pc+1)).parameters.contains off then
        let bind := if writers.contains pc then s!"word@{pc} = mem{off} = " else s!"mem{off} = "
        return some (bind ++ rhs ++ s!"  // memory[{p}, length=32]")
  if opc == 0x52 && (regions || writers.contains pc) then
    return some s!"word@{pc} = {v}  // memory[{p}, length=32]"
  if opc == 0x51 then
    if !use.pieces.isEmpty then
      let bytes := recipe
      return some (lhs ++ s!"decode32(preimage({bytes}, otherwise = memory[{p}, length=32]))")
    if !use.first.isEmpty then
      return some (lhs ++ s!"forward({originText use.first}, otherwise = memory.word({p}))")
    if regions then
      if hint.offsets.length == 1 && (p == fmt hint.offsets.head! || p == toString hint.offsets.head!) then
        return some (lhs ++ s!"cell[{p}]")
      let alternatives := if hint.offsets.isEmpty then "" else ", cells=[" ++ tag hint.offsets ++ "]"
      let values := if hint.values.isEmpty then "" else ", literals=[" ++ tag hint.values ++ "]"
      return some (lhs ++ s!"word_at({p}{alternatives}{values})")
  if opc == 0x20 && (!use.first.isEmpty || regions) then return some (lhs ++ s!"keccak256({preimage})")
  if regions then
    if input == some 1 && (!use.first.isEmpty || !use.pieces.isEmpty || writers.contains pc) then
      let name := if opc == 0xf0 then "create" else "create2"
      return some (lhs ++ name ++ "(" ++ String.intercalate ", " (args.take 1 ++ [preimage] ++ args.drop 3) ++ ")")
    if opc == 0x53 then return some s!"bytes@{pc} = low8({v})  // memory[{p}, length=1]"
    let len := args[2]?.getD "?"
    if opc == 0x3c then
      let count := args[3]?.getD "?"
      return some s!"bytes@{pc} = code_at({p})[{len}, length={count}]  // memory[{v}, length={count}]"
    let source := match opc with
      | 0x37 => some "calldata" | 0x39 => some "code" | 0x3e => some "returndata" | 0x5e => some "memory"
      | _ => none
    if let some name := source then
      return some s!"bytes@{pc} = {name}[{v}, length={len}]  // memory[{p}, length={len}]"
    if (!use.first.isEmpty || !use.pieces.isEmpty) && (opc == 0xf3 || opc == 0xfd) then
      return some ((if opc == 0xf3 then "return_bytes(" else "revert_bytes(") ++ preimage ++ ")")
    if (!use.first.isEmpty || !use.pieces.isEmpty) && 0xa0 ≤ opc && opc ≤ 0xa4 then
      return some ("log" ++ toString (opc.toNat-0xa0) ++ "(" ++ String.intercalate ", " (preimage :: args.drop 2) ++ ")")
  return none

end Decompiler.IR
