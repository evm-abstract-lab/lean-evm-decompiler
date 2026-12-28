import Decompiler.SSA

/-!
The physical stack operation and basic-block boundary depend only on
the opcode. The original instruction, immediate, PC and live stack are
still used to form the exact SSA row. The two laws below include invalid
or unavailable instructions, incomplete PUSH data and underflow.
-/
namespace Decompiler.IndexedSSA
open EvmSemantics EVM SSA

private inductive Action where
  | skip
  | dup (index : Nat)
  | swap (index : Nat)
  | general (inputs : Nat) (writes : Bool)

private def classify : Option Operation → Action
  | none => .skip
  | some o => if !o.availableInFork .Osaka then .skip else
    match o with
    | .Dup d => .dup d.idx.val
    | .Swap d => .swap d.idx.val
    | _ => .general o.popArity (o.pushArity == 1)

private def actions := Array.ofFn fun i : Fin 256 => classify (Decode.opcodeOf (UInt8.ofNat i))
private def boundaries := Array.ofFn fun i : Fin 256 => SSA.boundaryAfter (op (UInt8.ofNat i))

@[inline] def boundaryAfter (i : Instr) : Bool :=
  boundaries[i.opcode.toNat]'(by simpa [boundaries] using i.opcode.toNat_lt)

theorem boundaryAfter_eq (i : Instr) : boundaryAfter i = SSA.boundaryAfter i := by
  simp [boundaryAfter,boundaries,op,SSA.boundaryAfter]

private def action (b : UInt8) : Action := actions[b.toNat]'(by simpa [actions] using b.toNat_lt)

private theorem action_eq (b : UInt8) : action b = classify (Decode.opcodeOf b) := by
  simp [action,actions]

private def operands (s : Stack) : Nat → List Ref
  | 0 => []
  | 1 => [s.peek 0]
  | 2 => [s.peek 0,s.peek 1]
  | 3 => [s.peek 0,s.peek 1,s.peek 2]
  | n => (List.range n).map s.peek

private theorem operands_eq (s : Stack) (n : Nat) : operands s n = (List.range n).map s.peek := by
  match n with
  | 0 | 1 | 2 | 3 | _+4 => rfl

def bind (pc : Nat) (s : Stack) (i : Instr) : Line × Stack :=
  match action i.opcode with
  | .skip => (⟨pc,i,[],none⟩,s)
  | .dup index =>
    let r := s.peek index
    (⟨pc,i,[r],none⟩,s.push r)
  | .swap index =>
    let n := index+1
    let a := s.peek 0
    let b := s.peek n
    let middle := (List.range index).map (fun j => s.peek (j+1))
    let tail := s.drop (n+1)
    (⟨pc,i,[a,b],none⟩,{tail with words := b::middle ++ a::tail.words})
  | .general count writes =>
    let inputs := operands s count
    let tail := s.drop count
    if writes then (⟨pc,i,inputs,some (.word pc)⟩,tail.push (.word pc))
    else (⟨pc,i,inputs,none⟩,tail)

theorem bind_eq (pc : Nat) (s : Stack) (i : Instr) : bind pc s i = SSA.bind pc s i := by
  unfold bind SSA.bind
  rw [action_eq]
  cases op : Decode.opcodeOf i.opcode with
  | none => rfl
  | some o =>
    cases avail : o.availableInFork .Osaka
    · simp [classify,avail]
    · cases o <;> simp [classify,avail,operands_eq] <;> split <;> rfl

end Decompiler.IndexedSSA
