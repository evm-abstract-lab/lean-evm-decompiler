import Decompiler.Bytecode

namespace Decompiler.SSA

/-- Names are static definitions. Each new visit to a block binds its parameters
    anew; an incoming physical stack is never assumed to have a particular height. -/
inductive Ref where
  | entry (block depth : Nat)
  | word (pc : Nat)
  deriving DecidableEq, Repr, Hashable, Inhabited

structure Stack where
  block : Nat
  skipped : Nat := 0
  words : List Ref := []
  deriving Repr

def Stack.push (s : Stack) (v : Ref) : Stack := { s with words := v :: s.words }

def Stack.pop (s : Stack) : Ref × Stack :=
  match s.words with
  | [] => (.entry s.block s.skipped, { s with skipped := s.skipped + 1 })
  | x :: xs => (x, { s with words := xs })

def Stack.peek (s : Stack) : Nat → Ref
  | 0 => s.pop.1
  | n+1 => s.pop.2.peek n

def Stack.drop (s : Stack) : Nat → Stack
  | 0 => s
  | n+1 => s.pop.2.drop n

theorem peek_drop (s : Stack) (n i : Nat) : (s.drop n).peek i = s.peek (n+i) := by
  induction n generalizing s with
  | zero => simp [Stack.drop]
  | succ n ih => simpa [Stack.drop, Nat.succ_add, Stack.peek] using ih s.pop.2

@[simp] theorem peek_push (s : Stack) (r : Ref) : (s.push r).peek 0 = r := by rfl

@[simp] theorem peek_push_succ (s : Stack) (r : Ref) (n : Nat) :
    (s.push r).peek (n+1) = s.peek n := by cases s; rfl

/-- A checked source operation and its word bindings on normal continuation.
    Gas, underflow and world effects always belong to the source operation. -/
structure Line where
  pc : Nat
  instruction : Instr
  inputs : List Ref
  output : Option Ref := none
  deriving DecidableEq, BEq, Repr

/-- DUP/SWAP move aliases; they never create a second producer for a CALL result. -/
def bind (pc : Nat) (s : Stack) (i : Instr) : Line × Stack := Id.run do
  let some decoded := EvmSemantics.EVM.Decode.opcodeOf i.opcode | return (⟨pc,i,[],none⟩, s)
  if !decoded.availableInFork .Osaka then return (⟨pc,i,[],none⟩, s)
  match decoded with
  | .Dup d =>
    let r := s.peek d.idx.val
    return (⟨pc,i,[r],none⟩, s.push r)
  | .Swap d =>
    let n := d.idx.val + 1
    let a := s.peek 0
    let b := s.peek n
    let middle := (List.range d.idx.val).map (fun j => s.peek (j+1))
    let tail := s.drop (n+1)
    return (⟨pc,i,[a,b],none⟩, { tail with words := b :: middle ++ a :: tail.words })
  | _ =>
    let inputs := (List.range decoded.popArity).map (s.peek ·)
    let tail := s.drop decoded.popArity
    if decoded.pushArity == 1 then
      return (⟨pc,i,inputs,some (.word pc)⟩, tail.push (.word pc))
    return (⟨pc,i,inputs,none⟩, tail)

/-- Block entry names cover the actual incoming stack; killed paths never
    manufacture a definition for a fallthrough after a terminal. -/
def boundaryAfter (i : Instr) : Bool :=
  match EvmSemantics.EVM.Decode.opcodeOf i.opcode with
  | none => true
  | some o => !o.availableInFork .Osaka ||
    [0x00, 0x56, 0x57, 0xf3, 0xfd, 0xfe, 0xff].contains i.opcode

def straight (i : Instr) : Bool := i.opcode != 0x5b && !boundaryAfter i

def bindAt (pc : Nat) (s : Stack) (i : Instr) : Line × Stack :=
  let (line, next) := bind pc (if i.opcode == 0x5b then ⟨pc,0,[]⟩ else s) i
  (line, if boundaryAfter i then ⟨pc+i.size,0,[]⟩ else next)

structure Fragment where
  lines : Array Line := #[]
  nextPC : Nat
  stack : Stack

/-- Assign names and transfer the incoming stack in one instruction walk. -/
def fragment (pc : Nat) (s : Stack) (ops : List Instr) : Fragment :=
  ops.foldl (fun f i =>
    let (line, next) := bindAt f.nextPC f.stack i
    ⟨f.lines.push line, f.nextPC + i.size, next⟩) ⟨#[], pc, s⟩

end Decompiler.SSA
