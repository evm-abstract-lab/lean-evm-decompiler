import Decompiler.IR.Memory
import Std.Data.HashSet

namespace Decompiler.IR

def MemoryMode.writers : MemoryMode → Std.HashSet Nat
  | .concrete => {}
  | .words uses | .regions uses _ => uses.foldl (fun set use =>
      (use.first ++ use.second ++ (use.pieces :: use.alternatives).flatMap (fun xs => xs.map (·.site))).foldl (fun set pc => set.insert pc) set) {}

private def originText (sites : List Nat) :=
  let refs := sites.map fun pc => s!"word@{pc}"
  if let [x] := refs then x else "phi(" ++ String.intercalate ", " refs ++ ")"

private def pieceText (p : BytePiece) :=
  let src := if p.word then s!"be32(word@{p.site})" else s!"bytes@{p.site}"
  if p.word && p.offset == 0 && p.size == 32 then src else s!"slice({src}, {p.offset}, {p.size})"

/-- Source-site names refer to dynamic definitions carried by the current
    memory argument. 'otherwise' covers a missing, overlapping or stale origin. -/
def MemoryMode.accessText (mode : MemoryMode) (writers : Std.HashSet Nat) (opc : UInt8)
    (pc : Nat) (args : List String) (lhs : String) : Option String := Id.run do
  let p := args[0]?.getD "?"
  let v := args[1]?.getD "?"
  let regions := mode matches .regions ..
  let hint := mode.hintAt pc
  let use := mode.useAt pc
  let fmt (n : Nat) := if n < 10 then toString n else "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower
  let tag (xs : List Nat) := String.intercalate ", " (xs.map fmt)
  let input := match opc with
    | 0xf1 | 0xf2 => some 3 | 0xf4 | 0xfa => some 2 | 0xf0 | 0xf5 => some 1 | _ => none
  let arg (i : Nat) := args[i]?.getD "?"
  let start := input.map arg |>.getD p
  let count := input.map (fun i => arg (i+1)) |>.getD v
  let range := s!"memory[{start}, length={count}]"
  let projected := fun (xs : List BytePiece) => String.intercalate " ++ " (xs.map pieceText)
  let recipe := if use.alternatives.isEmpty then projected use.pieces else
    "choice(" ++ String.intercalate ", " ((use.pieces :: use.alternatives).map projected) ++ ")"
  let preimage := if !use.pieces.isEmpty then
    "preimage(" ++ recipe ++ ", otherwise = " ++ range ++ ")"
    else if use.first.isEmpty then range else
    let words := "be32(" ++ originText use.first ++ ")" ++
      (if use.second.isEmpty then "" else " ++ be32(" ++ originText use.second ++ ")")
    s!"preimage({words}, otherwise = {range})"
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
    if let some i := input then
      if !use.first.isEmpty || !use.pieces.isEmpty || writers.contains pc then
        let name := match opc with
          | 0xf1 => "call" | 0xf2 => "callcode" | 0xf4 => "delegatecall" | 0xfa => "staticcall"
          | 0xf0 => "create" | _ => "create2"
        let tail := if i == 1 then args.drop 3 else [s!"out=memory[{arg (i+2)}, length={arg (i+3)}]"]
        return some (lhs ++ name ++ "(" ++ String.intercalate ", " (args.take i ++ [preimage] ++ tail) ++ ")" ++
          (if i != 1 && writers.contains pc then s!"  // bytes@{pc} = returned prefix" else ""))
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
