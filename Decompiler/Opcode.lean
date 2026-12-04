import Decompiler.SSA
import EvmSemantics.Data.Hex

namespace Decompiler

open EvmSemantics

def hex (bs : List UInt8) := "0x" ++ Hex.bytesToHex ⟨bs.toArray⟩

def instrName (i : Instr) : String :=
  let shortName (s : String) := (s.splitOn ".").getLast!
  match EVM.Decode.opcodeOf i.opcode with
  | none => "INVALID(" ++ hex [i.opcode] ++ ")"
  | some o => if !o.availableInFork .Osaka then "INVALID(" ++ hex [i.opcode] ++ ")" else
    match o with
    | .StopArith a => shortName (reprStr a)
    | .CompBit a => shortName (reprStr a)
    | .Keccak _ => "KECCAK256"
    | .Env a => shortName (reprStr a)
    | .Block a => shortName (reprStr a)
    | .StackMemFlow a => shortName (reprStr a)
    | .System a => shortName (reprStr a)
    | .Push p => s!"PUSH{p.width.val}" ++
        (if p.width.val == 0 then "" else if i.immediate.length < p.width.val then
          " " ++ hex (i.immediate ++ List.replicate (p.width.val-i.immediate.length) 0) ++
            " /* physical immediate " ++ hex i.immediate ++ " */"
         else " " ++ hex i.immediate)
    | .Dup d => s!"DUP{d.idx.val + 1}"
    | .Swap d => s!"SWAP{d.idx.val + 1}"
    | .Log l => s!"LOG{l.topics.val}"
    | .DupN _ | .SwapN _ | .Exchange _ => "INVALID(" ++ hex [i.opcode] ++ ")"

def SSA.Ref.sourceName : SSA.Ref → String
  | .word pc => s!"v{pc}"
  | .entry block depth => s!"in@{block}[{depth}]"

def SSA.Line.sourceTextWith (line : SSA.Line) (name : SSA.Ref → String) : String :=
  let lhs := line.output.map (fun r => name r ++ " = ") |>.getD ""
  let rhs := String.intercalate ", " (line.inputs.map name)
  s!"@{line.pc} {lhs}{instrName line.instruction}" ++ (if rhs.isEmpty then "" else " " ++ rhs)

def SSA.Line.sourceText (line : SSA.Line) : String := line.sourceTextWith SSA.Ref.sourceName

end Decompiler
