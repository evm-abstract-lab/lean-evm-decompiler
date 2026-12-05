import Decompiler.Reading.Source

namespace Decompiler.Reading

/-- Stack facts only select which guarded dynamic continuation to expand.
    Admission of the layout never relies on their completeness or precision. -/
abbrev KnownStack := List Graph.Words

namespace KnownStack

private def trim (s : KnownStack) : KnownStack := ((s.take 1024).reverse.dropWhile (· == Graph.Words.any)).reverse

def peek (s : KnownStack) (d : Nat) := s[d]?.getD Graph.Words.any

def merge (a b : KnownStack) : KnownStack :=
  trim (List.zipWith (fun x y => if x == y then x else x.join y) a b)

private def step (s : KnownStack) (i : Instr) (pc : Nat) : KnownStack := Id.run do
  let op := i.opcode
  if 0x5f ≤ op && op ≤ 0x7f then return (Graph.Words.one i.pushedValue :: s).take 1024
  if 0x80 ≤ op && op ≤ 0x8f then return (s.peek (op.toNat-0x80) :: s).take 1024
  if 0x90 ≤ op && op ≤ 0x9f then
    let n := op.toNat-0x8f
    return trim (s.peek n :: ((List.range (n-1)).map (fun d => s.peek (d+1))) ++ s.peek 0 :: s.drop (n+1))
  let some dec := EvmSemantics.EVM.Decode.opcodeOf op | return []
  let rest := s.drop dec.popArity
  if dec.pushArity == 0 then return rest
  if dec.pushArity != 1 then return []
  let args := (List.range dec.popArity).map (s.peek ·)
  let result := if op == 0x58 then Graph.Words.one pc else
    (Graph.Words.finiteTransfer op args).getD .any
  return (result :: rest).take 1024

private def sequence (s : KnownStack) (pc : Nat) (xs : Array Instr) : KnownStack := Id.run do
  let mut p := pc
  let mut stack := s
  for i in xs do
    stack := step stack i p
    p := p+i.size
  return trim stack

private def afterBranch (s : KnownStack) (k : BranchOperand) : KnownStack :=
  s.drop (if k == .stack then 2 else 1)

private def union : Option KnownStack → Option KnownStack → Option KnownStack
  | none,b => b
  | a,none => a
  | some a,some b => some (merge a b)

/-- Missing normal exit (e.g. INVALID/REVERT) differs from a normal exit with
    unknown stack. A failing arm must not destroy its sibling's return address. -/
private def summarize (loops : Nat) (s : KnownStack) (pc : Nat) : Region → Option KnownStack
  | .payloadCases _ b => summarize loops s pc b
  | .ops xs =>
    if xs.any (fun i => SSA.boundaryAfter i && i.opcode != 0x56 && i.opcode != 0x57) then none
    else some (sequence s pc xs)
  | .seq a b => (summarize loops s pc a).bind (fun next => summarize loops next (pc+a.size) b)
  | .switchWord .. => some s
  | .sharedGuard .. => some (s.drop 1)
  | .require_ k _ | .failPath k _ => some (afterBranch s k)
  | .single k body =>
    let next := afterBranch s k
    union (some next) (summarize loops next (pc+k.bytes+1) body)
  | .diamond k w no yes =>
    let next := afterBranch s k
    let start := pc+k.bytes+1
    union (summarize loops next start no) (summarize loops next (start+no.size+w+3) yes)
  | .jump c .. | .computedJump c .. | .cloneJump c .. => some (s.drop c.toNat)
  | .indirect c _ => some (s.drop (1+c.toNat))
  | .preLoop test k _ body => Id.run do
    if loops == 0 || s.isEmpty then return some []
    let mut head := s
    for round in [:4] do
      let exit := afterBranch (sequence head (pc+1) test) k
      let some back := summarize (loops-1) exit (pc+1+instrBytes test+k.bytes+1) body | return some exit
      let merged := merge head back
      if head == merged then return some exit
      head := if round == 2 then trim (List.zipWith Graph.Words.widen head merged) else merged
    return some []
  | .postLoop k body => Id.run do
    if loops == 0 || s.isEmpty then return some []
    let mut head := s
    for round in [:4] do
      let some back := summarize (loops-1) head (pc+1) body | return none
      let exit := afterBranch back k
      let merged := merge head exit
      if head == merged then return some exit
      head := if round == 2 then trim (List.zipWith Graph.Words.widen head merged) else merged
    return some []
  | .dispatcher .. | .splitCycle .. => some []

def after (s : KnownStack) (pc : Nat) (r : Region) := (summarize 2 s pc r).getD []

end KnownStack
end Decompiler.Reading
