import Decompiler.Graph
import Decompiler.Expression
import Decompiler.Region
import Decompiler.Memory.RangeFlow

namespace Decompiler.MemoryByteLoops

open EvmSemantics SSA

/-- A successful summary describes a whole family of iterations. It does not
    assert that modular addresses are disjoint or that the loop terminates.
    The byte-content client must discharge those obligations before using it. -/
inductive SourceKind where
  | memory | storage
  deriving Repr, DecidableEq, Inhabited

structure Summary where
  header : Nat
  entryPC : Nat
  backPC : Nat
  exitPC : Nat
  readPC : Nat
  writePC : Nat
  bodyPCs : List Nat
  sourceKind : SourceKind
  source : Expr
  destination : Expr
  /-- The unsigned induction limit: bytes for step 32, words for step 1. -/
  length : Expr
  indexDepth : Nat
  indexStep : Nat
  /-- Number of 32-byte words. The consumer checks arithmetic non-wrapping. -/
  count : Expr
  /-- Parameters refer to the actual stack at `header`. Unused artificial
      trailing entries must be truncated to that stack's actual height. -/
  exitStack : List Expr
  deriving Repr, Inhabited

private structure Event where
  pc : Nat
  opcode : UInt8
  args : List Expr

private structure Sim where
  stack : List Expr
  events : List Event := []

-- These limits bound the unfolded expression tree, not just the number of
-- shared Lean objects. Repeated DUP/ADD can share a small DAG while equality
-- and substitution would still traverse an exponentially large tree.
private def maxExprNodes : Nat := 128
private def maxExprDepth : Nat := 24

private structure Term where
  expr : Expr
  nodes : Nat
  depth : Nat

private structure RunState where
  stack : List Term
  events : List Event := []

private def scalarArity (op : UInt8) : Option Nat :=
  if (Word.unary op).isSome then some 1 else
  if (Word.binary op).isSome then some 2 else
  if op == 8 || op == 9 then some 3 else none

private def scalar (op : UInt8) (args : List Expr) : Option Expr :=
  match args with
  | [a] => if (Word.unary op).isSome then some (Expr.foldUnary op a) else none
  | [a,b] => if (Word.binary op).isSome then some (Expr.foldBinary op a b) else none
  | [a,b,c] => if op == 8 || op == 9 then some (Expr.foldTernary op a b c) else none
  | _ => none

private def scalarTerm (op : UInt8) (args : List Term) : Option Term := do
  let arity ← scalarArity op
  guard (args.length == arity)
  let nodes := 1 + args.foldl (fun n a => n+a.nodes) 0
  let depth := 1 + args.foldl (fun n a => max n a.depth) 0
  guard (nodes ≤ maxExprNodes && depth ≤ maxExprDepth)
  let expr ← scalar op (args.map (·.expr))
  -- Constant folding leaves one atom; retain the conservative additive bound
  -- for every other shape, before any later structural comparison can run.
  match expr with
  | .lit _ => return ⟨expr,1,1⟩
  | _ => return ⟨expr,nodes,depth⟩

private def step (s : RunState) (line : Line) : Option RunState := do
  let op := line.instruction.opcode
  if op == 0x5b then return s
  if 0x5f ≤ op && op ≤ 0x7f then
    guard (s.stack.length < 1024)
    return {s with stack := ⟨.lit (UInt256.ofNat line.instruction.pushedValue),1,1⟩ :: s.stack}
  if 0x80 ≤ op && op ≤ 0x8f then
    guard (s.stack.length < 1024)
    return {s with stack := (← s.stack[op.toNat-0x80]?) :: s.stack}
  if 0x90 ≤ op && op ≤ 0x9f then
    let d := op.toNat-0x8f
    let a ← s.stack[0]?
    let b ← s.stack[d]?
    return {s with stack := (s.stack.set 0 b).set d a}
  if op == 0x50 then return {s with stack := (← s.stack.tail?)}
  let decoded ← EVM.Decode.opcodeOf op
  guard (decoded.availableInFork .Osaka && decoded.popArity ≤ s.stack.length)
  let args := s.stack.take decoded.popArity
  let rest := s.stack.drop decoded.popArity
  if (scalarArity op).isSome then
    return {s with stack := (← scalarTerm op args) :: rest}
  -- A supported header has one event and a supported body exactly three.
  -- Refuse extra effects immediately rather than accumulating a long list.
  guard (s.events.length < 3)
  if op == 0x51 || op == 0x54 then
    return ⟨⟨.ref (.word line.pc),1,1⟩ :: rest,s.events ++ [⟨line.pc,op,args.map (·.expr)⟩]⟩
  if op == 0x52 || op == 0x56 || op == 0x57 then
    return ⟨rest,s.events ++ [⟨line.pc,op,args.map (·.expr)⟩]⟩
  none

private def run (lines : Array Line) (stack : List Expr) : Option Sim := do
  -- The header starts with distinct parameters; its restored stack is also
  -- the body's input. Refusing non-atomic seeds makes the size accounting
  -- independent of any caller-supplied expression tree.
  guard (stack.length ≤ 1024)
  let seed ← stack.mapM fun expr => match expr with
    | .ref _ | .lit _ => some (⟨expr,1,1⟩ : Term)
    | _ => none
  let result ← lines.foldlM step ⟨seed,[]⟩
  return ⟨result.stack.map (·.expr),result.events⟩

private def otherAdd (value index : Expr) : Option Expr :=
  if value == index then some (.lit 0) else
    match value with
    | .binary 1 a b => if a == index then some b else if b == index then some a else none
    | _ => none

private def addStep (value index : Expr) (stride : Nat) : Bool :=
  value == .binary 1 index (.lit (UInt256.ofNat stride)) ||
    value == .binary 1 (.lit (UInt256.ofNat stride)) index

private def invariant (header : Nat) (index : Expr) : Expr → Bool
  | e@(.ref (.entry pc _)) => pc == header && e != index
  | .lit _ => true
  | .unary _ a => invariant header index a
  | .binary _ a b => invariant header index a && invariant header index b
  | .ternary _ a b c => invariant header index a && invariant header index b && invariant header index c
  | _ => false

/-- Only initialization to zero is needed. Evaluate scalar constants directly,
    threading one shared work budget across all children; a depth cutoff alone
    would still permit exponential DUP/ternary expansion. Unsupported opcodes
    are rejected before following any input references. -/
private def constantAt (rows : Std.HashMap Nat Line) :
    Nat → Nat → Ref → Option (UInt256 × Nat)
  | 0,_,_ => none
  | _+1,0,_ => none
  | n+1,budget+1,.word pc => do
    let line ← rows[pc]?
    let op := line.instruction.opcode
    if 0x5f ≤ op && op ≤ 0x7f then
      return (UInt256.ofNat line.instruction.pushedValue,budget)
    let arity ← scalarArity op
    guard (line.inputs.length == arity)
    let (args,left) ← line.inputs.foldlM (fun (args,left) r => do
      let (value,left) ← constantAt rows n left r
      return (args ++ [value],left)) (([] : List UInt256),budget)
    let value ← Word.eval op args
    return (value,left)
  | _+1,_+1,_ => none

private structure Loop where
  pc : Nat
  testPC : Nat
  bodyPC : Nat
  backPC : Nat
  endPC : Nat

private def collect (pc : Nat) : Region → List Loop
  | .payloadCases _ r => collect pc r
  | .seq a b => collect pc a ++ collect (pc+a.size) b
  | .single k a => collect (pc+k.bytes+1) a
  | .diamond k w a b => collect (pc+k.bytes+1) a ++ collect (pc+k.bytes+1+a.size+w+3) b
  | .preLoop test k w body =>
    let branch := pc+1+instrBytes test+k.bytes
    let back := branch+1+body.size+w+1
    ⟨pc,branch,branch+1,back,back+1⟩ :: collect (branch+1) body
  | .postLoop _ body => collect (pc+1) body
  | _ => []

private def singleParent (parents : Array (List Nat)) (pc pred : Nat) : Bool :=
  (parents[pc]?.getD []) == [pred]

private def between (lines : Array Line) (first last : Nat) : Array Line :=
  lines.filter fun l => first ≤ l.pc && l.pc ≤ last

/-- Normalize the two common induction units, byte offsets and word indices.
    This is arithmetic shape recovery, not a contract/compiler identifier. -/
private def memoryBase (address index : Expr) (stride : Nat) : Option Expr :=
  if stride == 32 then otherAdd address index else
    otherAdd address (.binary 2 index (.lit 32)) <|>
    otherAdd address (.binary 2 (.lit 32) index) <|>
    otherAdd address (.binary 0x1b (.lit 5) index)

private def storageBase (address index : Expr) (stride : Nat) : Option Expr :=
  if stride == 1 then otherAdd address index else
    otherAdd address (.binary 4 index (.lit 32)) <|>
    otherAdd address (.binary 0x1c (.lit 5) index)

private def discover (lines : Array Line) (img : Graph.Image) (parents : Array (List Nat))
    (rows : Std.HashMap Nat Line) (loop : Loop) : Option Summary := do
  let entries := parents[loop.pc]?.getD []
  guard (entries.length == 2 && entries.contains loop.backPC)
  let [outside] := entries.filter (· != loop.backPC) | none
  let predecessor ← img.blocks.find? fun b => b.nextPC == loop.pc && b.lines.back?.any (·.pc == outside)
  let before ← rows[outside]?
  guard (outside+before.instruction.size == loop.pc && !SSA.boundaryAfter before.instruction)
  -- Entry positions are separate parameters even when their initial values
  -- happen to coincide. A fixed base zero must not become the changing index
  -- merely because that index is also initialized to zero. Actual DUP/SWAP
  -- aliases inside the iteration are preserved by symbolic execution.
  let stack := (List.range 32).map fun d => Expr.ref (.entry loop.pc d)
  let condition ← run (between lines loop.pc loop.testPC) stack
  let [test] := condition.events | none
  let [.lit dest,.unary 0x15 (.binary 0x10 index len)] := test.args | none
  guard (test.pc == loop.testPC && test.opcode == 0x57 && dest.toNat == loop.endPC)
  -- Rendering a collapsed loop only changes the induction parameter. A test
  -- that permutes other live values may be restored by the body on the back
  -- edge yet expose a different stack at exit; refuse that distinct shape.
  guard (condition.stack == stack)
  let .ref (.entry head depth) := index | none
  guard (head == loop.pc && depth < 32 && invariant loop.pc index len)
  let (initial,_) ← constantAt rows maxExprDepth maxExprNodes (predecessor.exitStack.peek depth)
  guard (initial == 0)
  let body := between lines loop.bodyPC loop.backPC
  let copied ← run body condition.stack
  let [read,write,back] := copied.events | none
  guard ((read.opcode == 0x51 || read.opcode == 0x54) && write.opcode == 0x52 && back.opcode == 0x56)
  let [src] := read.args | none
  let [dst,value] := write.args | none
  guard (value == .ref (.word read.pc) && back.args == [.lit (UInt256.ofNat loop.pc)])
  let nextIndex ← copied.stack[depth]?
  let stride ← if addStep nextIndex index 32 then some 32 else
    if addStep nextIndex index 1 then some 1 else none
  let sourceKind := if read.opcode == 0x51 then SourceKind.memory else .storage
  let source ← if sourceKind == .memory then memoryBase src index stride else storageBase src index stride
  let destination ← memoryBase dst index stride
  guard (invariant loop.pc index source && invariant loop.pc index destination)
  guard (copied.stack.length == stack.length && (stack.zip copied.stack).all (fun (old,new) =>
    if old == index then addStep new index stride else new == old))
  let all := between lines loop.pc loop.backPC
  for (prev,next) in all.toList.zip (all.toList.drop 1) do
    guard (prev.pc+prev.instruction.size == next.pc && singleParent parents next.pc prev.pc)
  guard (singleParent parents loop.endPC loop.testPC)
  let count := if stride == 1 then len else Expr.foldBinary 4 (Expr.foldBinary 1 len (.lit 31)) (.lit 32)
  let exitedIndex := Expr.foldBinary 2 count (.lit (UInt256.ofNat stride))
  let exitStack := condition.stack.map (fun e => e.substitute fun r =>
    if Expr.ref r == index then some exitedIndex else none)
  return {
    header := loop.pc
    entryPC := outside
    backPC := loop.backPC
    exitPC := loop.endPC
    readPC := read.pc
    writePC := write.pc
    bodyPCs := body.toList.map (·.pc)
    sourceKind := sourceKind
    source := source
    destination := destination
    length := len
    indexDepth := depth
    indexStep := stride
    count := count
    exitStack := exitStack }

/-- Source matching and CFG coverage are prerequisites, never caller promises.
    The returned shape is only a proposal; content transfer additionally checks
    the arithmetic and aliasing obligations documented on `Summary`. -/
def analyze (tree : Region) (source : ByteArray) (lines : Array Line)
    (ranges : Option MemoryRangeFlow.Plan := none) : Array Summary := Id.run do
  let loops := collect 0 tree
  if loops.isEmpty then return #[]
  let some rangePlan := ranges | return #[]
  let body := IR.Body.compile (IR.Code.compile source) rangePlan.fork
  if !rangePlan.matchesBody body || lines.isEmpty || lines[0]?.any (·.pc != 0) then return #[]
  let encoded : ByteArray := ⟨(lines.toList.flatMap (·.instruction.encode)).toArray⟩
  if encoded != source then return #[]
  let some layout := tree.encode 0 | return #[]
  if layout.ops != lines.map (·.instruction) then return #[]
  let img := Graph.index source (lines.map (·.instruction)).toList
  if img.blocks.flatMap (·.lines) != lines then return #[]
  let mut parents := Array.replicate source.size ([] : List Nat)
  for (next,pc) in rangePlan.edges.toList.zipIdx do
    for target in next do
      if target < parents.size then
        -- RangeFlow normally deduplicates successor targets. If a caller ever
        -- supplies a duplicate edge, exact parent checks conservatively refuse
        -- the candidate instead of paying a growing predecessor-list scan.
        parents := parents.modify target (pc :: ·)
  let rows := Std.HashMap.ofList (lines.toList.map fun l => (l.pc,l))
  return (loops.filterMap (discover lines img parents rows)).toArray

/-! The following recurrence model is a semantic obligation of the summary,
not a replacement EVM. A frontend still has to connect its checked instruction
shape and non-wrapping addresses to these byte updates. In particular, the
copy theorem below requires disjoint ranges; it does not silently give an
ordinary forward loop the snapshot semantics of MCOPY. -/

abbrev ByteMemory := Nat → UInt8

def putWord (memory : ByteMemory) (destination : Nat) (word : Nat → UInt8) : ByteMemory :=
  fun p => if destination ≤ p ∧ p < destination+32 then word (p-destination) else memory p

/-- A sequence of independent, frozen word values; suitable for both a storage
    snapshot and a proved immutable source window. No byte array is allocated. -/
def generatedWords (memory : ByteMemory) (destination : Nat)
    (wordAt : Nat → Nat → UInt8) : Nat → ByteMemory
  | 0 => memory
  | n+1 => putWord (generatedWords memory destination wordAt n) (destination+32*n) (wordAt n)

theorem generatedWords_outside (memory : ByteMemory) (destination : Nat)
    (wordAt : Nat → Nat → UInt8) (count p : Nat)
    (outside : p < destination ∨ destination+32*count ≤ p) :
    generatedWords memory destination wordAt count p = memory p := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have old : p < destination ∨ destination+32*n ≤ p := by omega
    have miss : ¬(destination+32*n ≤ p ∧ p < destination+32*n+32) := by omega
    simp only [generatedWords,putWord,if_neg miss]
    exact ih old

theorem generatedWords_at (memory : ByteMemory) (destination : Nat)
    (wordAt : Nat → Nat → UInt8) (count k byte : Nat)
    (inside : k < count) (inWord : byte < 32) :
    generatedWords memory destination wordAt count (destination+32*k+byte) = wordAt k byte := by
  induction count with
  | zero => omega
  | succ n ih =>
    by_cases last : k = n
    · subst k
      have hit : destination+32*n ≤ destination+32*n+byte ∧
          destination+32*n+byte < destination+32*n+32 := by omega
      have delta : destination+32*n+byte-(destination+32*n) = byte := by omega
      simp only [generatedWords,putWord,if_pos hit,delta]
    · have prior : k < n := by omega
      have miss : ¬(destination+32*n ≤ destination+32*k+byte ∧
          destination+32*k+byte < destination+32*n+32) := by omega
      simp only [generatedWords,putWord,if_neg miss]
      exact ih prior

/-- Each iteration reads the current memory. Overlapping forward copies can
    therefore differ from reading every word from the initial snapshot. -/
def copyWords (memory : ByteMemory) (source destination : Nat) : Nat → ByteMemory
  | 0 => memory
  | n+1 =>
    let before := copyWords memory source destination n
    putWord before (destination+32*n) (fun byte => before (source+32*n+byte))

theorem copyWords_outside (memory : ByteMemory) (source destination count p : Nat)
    (outside : p < destination ∨ destination+32*count ≤ p) :
    copyWords memory source destination count p = memory p := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have old : p < destination ∨ destination+32*n ≤ p := by omega
    have miss : ¬(destination+32*n ≤ p ∧ p < destination+32*n+32) := by omega
    simp only [copyWords,putWord,if_neg miss]
    exact ih old

/-- The explicit non-clobber condition permits replacing an arbitrary number
    of actual sequential word copies by a frozen byte-content generator. -/
theorem copyWords_disjoint (memory : ByteMemory) (source destination count : Nat)
    (disjoint : source+32*count ≤ destination ∨ destination+32*count ≤ source) :
    copyWords memory source destination count =
      generatedWords memory destination (fun k byte => memory (source+32*k+byte)) count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have prior : source+32*n ≤ destination ∨ destination+32*n ≤ source := by omega
    have previous := ih prior
    funext p
    dsimp only [copyWords,generatedWords,putWord]
    split
    · rename_i hit
      have inWord : p-(destination+32*n) < 32 := by omega
      have outside : source+32*n+(p-(destination+32*n)) < destination ∨
          destination+32*n ≤ source+32*n+(p-(destination+32*n)) := by omega
      exact copyWords_outside memory source destination n _ outside
    · exact congrFun previous p

theorem copyWords_self (memory : ByteMemory) (source count : Nat) :
    copyWords memory source source count = memory := by
  induction count with
  | zero => rfl
  | succ n ih =>
    funext p
    simp only [copyWords,ih,putWord]
    split
    · rename_i hit
      congr 1
      omega
    · rfl

theorem roundedWords_cover (length : Nat) :
    length ≤ 32*((length+31)/32) ∧ 32*((length+31)/32) < length+32 := by omega

end Decompiler.MemoryByteLoops
