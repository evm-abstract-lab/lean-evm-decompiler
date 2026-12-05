import Decompiler.Region

namespace Decompiler

/-- Test the word on top of the stack (at this position in the source). -/
inductive Predicate where
  | nonzero | zero
  deriving BEq, DecidableEq, Repr

def Predicate.testCode : Predicate → List Instr
  | .nonzero => []
  | .zero => [op 0x15]

/-- The distinct empty encodings retain their actual gas and stack behavior. -/
inductive FailureData where
  | emptyPushes | emptyDup | emptyLegacyDup | byte (value : UInt8)
  deriving DecidableEq, Repr

def FailureData.code : FailureData → List Instr
  | .emptyPushes => [op 0x5f, op 0x5f, op 0xfd]
  | .emptyDup => [op 0x5f, op 0x80, op 0xfd]
  | .emptyLegacyDup => [⟨0x60, [0]⟩, op 0x80, op 0xfd]
  | .byte b => [⟨0x60, [b]⟩, op 0x5f, op 0x53, ⟨0x60, [1]⟩, op 0x5f, op 0xfd]

/-- Word-producing loop tests evaluated anew at the loop header. -/
inductive LoopTest where
  | top | callvalue | calldataSize
  deriving DecidableEq, Repr

def LoopTest.code : LoopTest → Instr
  | .top => op 0x80
  | .callvalue => op 0x34
  | .calldataSize => op 0x36

/-- Function-free DSL. The graph pipeline emits a recursive control region.
    The compact straight-line constructors remain available for authored programs. -/
inductive Form where
  | verbatim (code : List Instr)
  | control (region : Region)
  | evm (instruction : Instr)
  | halt (instruction : HaltOp)
  | transfer (conditional : Bool) (candidates : List Nat)
  | require_ (test : Predicate) (width : Nat) (failure : FailureData)
  | ifElse (trueWidth endWidth : Nat) (onTrue onFalse : List Instr)
  | forWhile (test : LoopTest) (exitWidth backWidth : Nat) (body : List Instr)
  deriving DecidableEq, Repr

@[match_pattern] abbrev Form.stop : Form := .halt .stop
@[match_pattern] abbrev Form.return_ : Form := .halt .return_
@[match_pattern] abbrev Form.revert_ : Form := .halt .revert_

/-- Reject an unrepresentable address rather than truncating its high bits. -/
private def address (width target : Nat) : Option Instr := do
  guard (0 < width && width ≤ 32 && target < 256 ^ width)
  return pushAddress width target

/-- Denote each statement by an executable sequence at its original byte offset.
    Structured nodes include their landing JUMPDEST, with its gas and source PC.
    Re-entry at a legal label uses that label's original machine state. -/
def Form.lower (pc : Nat) : Form → Option (List Instr)
  | .verbatim ops => some ops
  | .control r => r.lower pc
  | .evm i => some [i]
  | .transfer cond _ => some [op (if cond then 0x57 else 0x56)]
  | .halt h => some [op h.opcode]
  | .require_ test width failure => do
    let before := test.testCode
    let dest := pc + codeSize before + width + 2 + codeSize failure.code
    let push ← address width dest
    return before ++ [push, op 0x57] ++ failure.code ++ [op 0x5b]
  | .ifElse tw ew yes no => do
    guard (yes.all SSA.straight && no.all SSA.straight)
    let yesPC := pc + tw + 2 + codeSize no + ew + 2
    let endPC := yesPC + 1 + codeSize yes
    let toTrue ← address tw yesPC
    let toEnd ← address ew endPC
    return [toTrue, op 0x57] ++ no ++ [toEnd, op 0x56, op 0x5b] ++ yes ++ [op 0x5b]
  | .forWhile test ew bw body => do
    guard (body.all SSA.straight)
    let endPC := pc + 3 + ew + 2 + codeSize body + bw + 2
    let toExit ← address ew endPC
    let toHead ← address bw pc
    return [op 0x5b, test.code, op 0x15, toExit, op 0x57] ++ body ++
      [toHead, op 0x56, op 0x5b]

/-- Explicit SSA uses and definitions are part of the DSL. Lowering checks
    them against the primitive operand order and original block-entry stack. -/
structure Stmt where
  form : Form
  bindings : Array SSA.Line
  deriving Repr

abbrev Program := List Stmt

def lowerFrom (pc : Nat) (s : SSA.Stack) : Program → Option (List Instr)
  | [] => some []
  | stmt :: tail => do
    let ops ← stmt.form.lower pc
    let f := SSA.fragment pc s ops
    guard (stmt.bindings = f.lines)
    return ops ++ (← lowerFrom f.nextPC f.stack tail)

def assemble (program : Program) : Option ByteArray := do
  let ops ← lowerFrom 0 ⟨0, 0, []⟩ program
  let raw := ops.flatMap Instr.encode
  guard (decode raw = ops)
  return ⟨raw.toArray⟩

end Decompiler
