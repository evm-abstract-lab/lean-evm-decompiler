import Decompiler.Memory.ObjectScan

namespace Decompiler.MemoryObjects.WordMoves

open EvmSemantics SSA MemoryBytes MemoryPresentation

/-- A source MLOAD in the same effect-free interval has one pre-store image.
    Keeping the actual operator order makes the equivalence structural. -/
inductive Term where
  | read (a : Ref) | scalar (r : Ref) | literal (w : UInt256)
  | and_ (a b : Term) | or_ (a b : Term) | inv (a : Term)
  deriving DecidableEq, Inhabited

def Term.eval (env : Ref → UInt256) (read : UInt256 → UInt256) : Term → UInt256
  | .read a => read (env a)
  | .scalar r => env r
  | .literal w => w
  | .and_ l r => UInt256.land (l.eval env read) (r.eval env read)
  | .or_ l r => UInt256.lor (l.eval env read) (r.eval env read)
  | .inv a => UInt256.lnot (a.eval env read)

inductive Move where
  | copy (src dst : Ref)
  | masked (src dst mask : Ref)
  | selector (dst : Ref) (w : UInt256)
  | clearBits (dst mask : Ref)
  deriving Inhabited

def low28 := UInt256.ofNat (2^224-1)

def Move.term : Move → Term
  | .copy src _ => .read src
  | .masked src dst m => .or_ (.and_ (.read src) (.inv (.scalar m))) (.and_ (.read dst) (.scalar m))
  | .selector dst w => .or_ (.literal w) (.and_ (.literal low28) (.read dst))
  | .clearBits dst m => .and_ (.inv (.scalar m)) (.read dst)

def Move.dst : Move → Ref
  | .copy _ d | .masked _ d _ | .selector d _ | .clearBits d _ => d

def Move.refs : Move → List Ref
  | .copy s d => [s,d]
  | .masked s d m => [s,d,m]
  | .selector d _ => [d]
  | .clearBits d m => [d,m]

def recognize (dst : Ref) (source : Term) : Option {m : Move // m.dst = dst ∧ m.term = source} := do
  let m ← match source with
    | .read s => some (.copy s dst)
    | .or_ (.and_ (.read s) (.inv (.scalar mask))) (.and_ (.read _) (.scalar _)) => some (.masked s dst mask)
    | .or_ (.literal w) (.and_ (.literal _) (.read _)) =>
      if UInt256.land w low28 == 0 then some (.selector dst w) else none
    | .and_ (.inv (.scalar mask)) (.read _) => some (.clearBits dst mask)
    | _ => none
  if h : m.dst = dst ∧ m.term = source then return ⟨m,h⟩ else none

def Move.apply (m : Move) (env : Ref → UInt256) (image : Sequence) :=
  let w := m.term.eval env (fun p => PackedHash.wordAt image p.toNat)
  (w,putWord image (env m.dst) w)

/-- Applies to overlapping reads and writes, reads beyond the allocated
    extent, and a partial final word. A forward loop repeats this update on
    each new image, including the result of previous iterations. -/
theorem apply_source (dst : Ref) (parsed : Term) (move : {m : Move // m.dst = dst ∧ m.term = parsed})
    (env : Ref → UInt256) {v : Sequence} {b : ByteArray} (h : PackedHash.Matches v b) :
    let word := parsed.eval env (fun p => MachineState.readWord b p.toNat)
    (move.val.apply env v).1 = word ∧ PackedHash.Matches (move.val.apply env v).2
      (MachineState.writeBytes b (IR.be32 word) (env dst).toNat) := by
  have reads : (fun p : UInt256 => PackedHash.wordAt v p.toNat) = (fun p => MachineState.readWord b p.toNat) :=
    funext (fun p => PackedHash.read_matches h p.toNat)
  simp only [Move.apply,move.property.1,move.property.2,reads,true_and]
  exact putWord_matches h _ _

private structure Parsed where
  term : Term
  used : List Nat
  reads : List Nat

private def parse (rows : Std.HashMap Ref Line) (vals : Values) (r : Ref) : Nat → Parsed
  | 0 => ⟨.scalar r,[],[]⟩
  | n+1 => Id.run do
    if let some w := (lookup vals r).literal then return ⟨.literal w,[],[]⟩
    let some l := rows[r]? | return ⟨.scalar r,[],[]⟩
    let a := fun (s : Ref) => parse rows vals s n
    match l.instruction.opcode,l.inputs with
    | 0x51,[ptr] => return ⟨.read ptr,[l.pc],[l.pc]⟩
    | 0x19,[x] => let t := a x; return ⟨.inv t.term,l.pc::t.used,t.reads⟩
    | 0x16,[x,y] | 0x17,[x,y] =>
      let left := a x
      let right := a y
      return ⟨if l.instruction.opcode == 0x16 then .and_ left.term right.term else .or_ left.term right.term,
        l.pc::left.used ++ right.used,left.reads ++ right.reads⟩
    | _,_ => return ⟨.scalar r,[],[]⟩

structure Plan where
  moves : Std.HashMap Nat Move := {}
  internal : Std.HashSet Nat := {}
  deriving Inhabited

def analyze (img : Graph.Image) (wanted : Nat → Bool) (available : Nat → Bool) : Plan := Id.run do
  let mut p : Plan := {}
  for b in img.blocks do
    if !b.lines.any (fun l => l.instruction.opcode == 0x52 && available l.pc) then continue
    let vals := symbols b.lines
    let defs := Std.HashMap.ofList (b.lines.toList.filterMap fun l => l.output.map (·,l))
    for store in b.lines do
      if store.instruction.opcode != 0x52 || !available store.pc then continue
      let [dst,data] := store.inputs | continue
      let term := parse defs vals data 4
      let some move := recognize dst term.term | continue
      if term.reads.isEmpty || !term.reads.all wanted then continue
      let start := term.reads.foldl min store.pc
      let internal := fun r => match r with | Ref.word pc => term.used.contains pc | _ => false
      if b.exitStack.words.any internal then continue
      let escapes :=  b.lines.any fun row =>
        let op := row.instruction.opcode
        (start ≤ row.pc && row.pc < store.pc && !stackArithmetic op && !term.reads.contains row.pc) ||
        (row.pc != store.pc && !term.used.contains row.pc && !(0x80 ≤ op && op ≤ 0x9f || op == 0x50) &&
          row.inputs.any internal)
      if escapes || move.val.refs.any internal then continue
      p := {moves := p.moves.insert store.pc move.val,internal := term.used.foldl (·.insert ·) p.internal}
  return p

end Decompiler.MemoryObjects.WordMoves
