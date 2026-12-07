import Decompiler.IR.MemoryExecute
import Decompiler.IR.ValueCommand
import Decompiler.Proof.ValueCells

namespace Decompiler.IR.Flow
open EvmSemantics EVM

structure WordAt (b : ByteArray) (p : Nat) where
  val : BoundWord
  property : val.raw = MachineState.readWord b p

structure WordsAt (b : ByteArray) (p n : Nat) where
  val : List BoundWord
  property : pack val = MachineState.readPadded b p n

/-- Instantiate a block argument or a literal from its *static type*. An
    opaque word equal to 96 cannot instantiate the literal operand 96. -/
def Operand.bind (op : Operand) (offset : Nat) (w : BoundWord) : Option {x : BoundWord // x.raw = w.raw} :=
  match op,w with
  | .literal k,.lit n => if h : k = n then some ⟨.lit k,h⟩ else none
  | .caller,.caller a => some ⟨.caller a,rfl⟩
  | .payment,.payment v => some ⟨.payment v,rfl⟩
  | .input k,.input p v => if k = p then some ⟨.input k v,rfl⟩ else none
  | .argument p,w => if p = offset then some ⟨w,rfl⟩ else none
  | _,_ => none

def directWord (b : ByteArray) (cs : Cells UInt256 AccountAddress) (ok : Proof.ValueCells.Holds cs b)
    (address : BoundWord) (rule : Rule) : Option (WordAt b address.raw.toNat) :=
  match address with
  | .lit p => do
    let operand ← rule.word
    match h : Cells.find cs p.toNat with
    | none => none
    | some w =>
      let x ← operand.bind p.toNat w
      return ⟨x.val,by
        change x.val.raw = MachineState.readWord b p.toNat
        rw [x.property,MachineState.readWord,Proof.ValueCells.found ok h,Proof.Memory.decode_be32]⟩
  | _ => none

def bindWords (p : Nat) : (xs : List BoundWord) → List Operand →
    Option {ys : List BoundWord // pack ys = pack xs}
  | [],[] => some ⟨[],rfl⟩
  | x::xs, op::ops => do
    let y ← op.bind p x
    let tail ← bindWords (p+32) xs ops
    return ⟨y.val::tail.val,by simp only [pack,y.property,tail.property]⟩
  | _,_ => none

def directBytes (b : ByteArray) (cs : Cells UInt256 AccountAddress) (ok : Proof.ValueCells.Holds cs b)
    (p n : BoundWord) (rule : Rule) : Option (WordsAt b p.raw.toNat n.raw.toNat) := do
  let formals ← rule.bytes
  match h : Cells.words cs p n with
  | none => none
  | some words =>
    let xs ← bindWords (← p.number).toNat words formals
    return ⟨xs.val,xs.property.trans (Proof.ValueCells.words ok h)⟩

private def arg (xs : List BoundWord) (i : Nat) := xs[i]?.getD (.param 0)

/-- These are operands of the *next* instruction, bound on the incoming edge.
    Executing a bound variant does not consult addresses, provenance or bytes. -/
structure Prepared (stack : List BoundWord) (bytes : ByteArray) where
  word : Option (WordAt bytes (arg stack 0).raw.toNat) := none
  words : Option (WordsAt bytes (arg stack 0).raw.toNat (arg stack 1).raw.toNat) := none

structure Evidence (stack : List UInt256) (bytes : ByteArray) where
  frame : Bindings
  stack_ok : frame.stack.map Word.raw = stack
  cells_ok : Proof.ValueCells.Holds frame.cells bytes
  next : Prepared frame.stack bytes := {}

def Evidence.blank (stack : List UInt256) (bytes : ByteArray) : Evidence stack bytes :=
  ⟨⟨stack.map Word.param,[]⟩,by simp [List.map_map,Function.comp_def,Word.raw],Proof.ValueCells.empty _,{}⟩

def Evidence.edge {stack bytes} (e : Evidence stack bytes) (labels : Targets) (src dst : Nat) :
    Evidence stack bytes :=
  ⟨e.frame.edge labels src dst id,(Proof.ValueCells.edge_stack ..).trans e.stack_ok,
    Proof.ValueCells.edge_cells _ _ _ _ e.cells_ok,{}⟩

def Evidence.link {stack bytes} (e : Evidence stack bytes) (i : Instruction) (rule : Rule) : Evidence stack bytes :=
  let xs := e.frame.stack
  match i.action with
  | .state .memoryLoad =>
    let local_ := if rule.word.isSome then rule else e.frame.rule i
    {e with next := {word := directWord bytes e.frame.cells e.cells_ok (arg xs 0) local_}}
  | .hash | .log _ | .system .RETURN | .system .REVERT =>
    let local_ := if rule.bytes.isSome then rule else e.frame.rule i
    {e with next := {words := directBytes bytes e.frame.cells e.cells_ok (arg xs 0) (arg xs 1) local_}}
  | _ => {e with next := {}}

def Event.Operands (b : ByteArray) : Event → Type
  | .load p => Option (WordAt b p.raw.toNat)
  | .hash p n | .log p n _ | .finish _ p n => Option (WordsAt b p.raw.toNat n.raw.toNat)
  | _ => Unit

def Event.uses (xs : List BoundWord) : Event → Prop
  | .load p => xs[0]? = some p
  | .hash p n | .log p n _ | .finish _ p n => xs[0]? = some p ∧ xs[1]? = some n
  | _ => True

def Prepared.operands {xs b} (r : Prepared xs b) (e : Event) (uses : e.uses xs) : e.Operands b := by
  cases e <;> try exact ()
  case load p => exact (show arg xs 0 = p by simp [arg,show xs[0]? = some p from uses]) ▸ r.word
  all_goals obtain ⟨first,second⟩ := uses
  all_goals simpa only [Event.Operands,arg,first,second,Option.getD_some] using r.words

inductive Motion where
  | advance (world : World) (value : Option BoundWord)
  | parallel (world : World)
  | enter (world : World) (pc : UInt256)
  | halt (world : World) (kind : HaltKind) (keep : Bool)
  | invoke (world : World) (request : CallRequest)

def Motion.ofUpdate : Update → Motion
  | .advance w v => .advance w (v.map Word.param)
  | .parallel w => .parallel w
  | .enter w pc => .enter w pc
  | .halt w k b => .halt w k b
  | .invoke w q => .invoke w q

def Motion.toUpdate : Motion → Update
  | .advance w v => .advance w (v.map Word.raw)
  | .parallel w => .parallel w
  | .enter w pc => .enter w pc
  | .halt w k b => .halt w k b
  | .invoke w q => .invoke w q

def nextStack (mv : Motion) (i : Instruction) (xs : List BoundWord) : List BoundWord :=
  let plan := i.specialize xs
  match mv with
  | .advance _ (some v) => v :: plan.remaining
  | .advance _ none | .enter .. => plan.remaining
  | .parallel _ => plan.parallel.getD []
  | .halt _ _ keep => if keep then xs else plan.remaining
  | .invoke .. => []

@[simp] theorem Motion.roundtrip (u : Update) : (Motion.ofUpdate u).toUpdate = u := by
  cases u <;> try rfl
  rename_i w v
  cases v <;> rfl

structure Outcome where
  motion : Motion
  memory : MemoryRegisters
  cells : Cells UInt256 AccountAddress
  valid : Proof.ValueCells.Holds cells memory.bytes

def writesBytes : MemoryCommand → Bool
  | .store .. | .assign .. | .external .. | .copy .. => true
  | _ => false

private theorem unchanged (c : MemoryCommand) (s : Meter) (w : World) (m : MemoryRegisters)
    (pc : Nat) (use : MemoryUse) (hint : MemoryHint) (pure_ : writesBytes c = false) :
    (c.virtual s w m pc use hint).2.bytes = m.bytes := by
  cases c <;> first | rfl | contradiction | simp [MemoryCommand.virtual,MemoryRegisters.bytes,MemoryRegisters.remember_heap]

def ordinary (c : MemoryCommand) (s : Meter) (w : World) (m : MemoryRegisters) (pc : Nat)
    (use : MemoryUse) (hint : MemoryHint) (cs : Cells UInt256 AccountAddress) (valid : Proof.ValueCells.Holds cs m.bytes) : Outcome :=
  let step := c.virtual s w m pc use hint
  if h : writesBytes c = false then ⟨.ofUpdate step.1,step.2,cs,by
    change Proof.ValueCells.Holds cs (c.virtual s w m pc use hint).2.bytes
    rw [unchanged c s w m pc use hint h]; exact valid⟩
  else ⟨.ofUpdate step.1,step.2,[],Proof.ValueCells.empty _⟩

def Event.run (e : Event) (s : Meter) (w : World) (m : MemoryRegisters) (pc : Nat)
    (use : MemoryUse) (hint : MemoryHint) (cs : Cells UInt256 AccountAddress)
    (valid : Proof.ValueCells.Holds cs m.bytes) (operands : e.Operands m.bytes) : Outcome :=
  let paid := s.install w .empty
  let fallback := fun (c : MemoryCommand) => ordinary c s w m pc use hint cs valid
  match e,operands with
  | .native c,_ => fallback c
  | .bind v,_ => ⟨.advance paid (some v),m,cs,valid⟩
  | .store p v,_ =>
    ⟨.advance paid none,m.store p.raw.toNat v.raw pc,Cells.store cs p v,Proof.ValueCells.store m valid p v pc⟩
  | .load p,bound =>
    match bound with
    | some binding =>
      let known : Resolution m.heap p.raw.toNat := ⟨binding.val.raw,.writer,binding.property⟩
      let next := m.remember p.raw.toNat known hint
      ⟨.advance paid (some binding.val),next,cs,by simpa [next,MemoryRegisters.bytes] using valid⟩
    | none => fallback (.load p.raw.toNat)
  | .hash p n,bound =>
    match bound with
    | some data => ⟨.advance paid (some (.param (keccak256 (pack data.val)))),m,cs,valid⟩
    | none => fallback (.hash p.raw.toNat n.raw.toNat)
  | .log p n fields,bound =>
    match bound with
    | some data =>
      let entry : LogEntry := ⟨w.executionEnv.address,fields,pack data.val⟩
      ⟨.advance {paid with substate := paid.substate.appendLog entry} none,m,cs,valid⟩
    | none => fallback (.log p.raw.toNat n.raw.toNat fields)
  | .finish kind p n,bound =>
    match bound with
    | some data => ⟨.halt {paid with hReturn := pack data.val} kind false,m,cs,valid⟩
    | none => fallback (.finish kind p.raw.toNat n.raw.toNat)

end Decompiler.IR.Flow
