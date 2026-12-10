import Decompiler.Graph
import Decompiler.Memory.RangeFlow
import Decompiler.Simplify
import Decompiler.Memory.ByteValue
import Decompiler.Opcode

namespace Decompiler.Reading.CallData

open EvmSemantics SSA IR

/-- A source-derived static ABI candidate. A raw input still has to match
    the selector and exact size; a partial frame never overrides its bytes. -/
structure Field where
  site : Nat
  operand : Ref
  literal : Option UInt256
  deriving Inhabited, BEq

structure Shape where
  selectorWord : UInt256
  selectorStore : Nat
  fields : List Field
  absoluteStart : Option Nat
  deriving Inhabited, BEq

def Shape.selector (s : Shape) := (IR.be32 s.selectorWord).extract 0 4

def Shape.argumentStores (s : Shape) := s.fields.map (·.site)

def singleton? (r : MemoryRange.Range) : Option UInt256 :=
  if r.lo = r.hi then some (UInt256.ofNat r.lo) else none

theorem singleton_sound {r : MemoryRange.Range} {actual selected : UInt256}
    (valid : r.holds actual) (found : singleton? r = some selected) : selected = actual := by
  unfold singleton? at found
  split at found
  · rename_i point
    have value : r.lo = actual.toNat := Nat.le_antisymm valid.1 (point ▸ valid.2)
    rw [← Option.some.inj found,value]
    apply congrArg UInt256.mk
    apply Fin.ext
    exact Nat.mod_eq_of_lt actual.val.isLt
  · contradiction

def Field.bytes (f : Field) : MemoryBytes.Value :=
  match f.literal with
  | some w => .word (.lit w)
  | none => .saved f.site (.lit 32)

def Shape.prefixBytes (s : Shape) : MemoryBytes.Value :=
  .slice (.word (.lit s.selectorWord)) (.lit 0) (.lit 4)

def Shape.packet (s : Shape) : MemoryBytes.Value :=
  s.fields.foldl (fun prefix_ field => .concat prefix_ field.bytes) s.prefixBytes

def Shape.width (s : Shape) : Nat := 4 + 32 * s.argumentStores.length

def Shape.matches (s : Shape) (input : ByteArray) : Bool :=
  s.selector.size == 4 && input.size == s.width && decide (input.extract 0 4 = s.selector)

/-- Callers can inspect the selector and ordered words, and serialize the
    exact original input, including the nonmatching branch. -/
def Shape.words (s : Shape) (input : ByteArray) : List ByteArray :=
  (List.range s.argumentStores.length).map fun i => input.extract (4+32*i) (4+32*(i+1))

private theorem append_words (input : ByteArray) (n : Nat) :
    ((List.range n).map fun i => input.extract (4+32*i) (4+32*(i+1))).foldl (· ++ ·)
      (input.extract 0 4) = input.extract 0 (4+32*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih]
    exact (ByteArray.extract_eq_extract_append_extract (4+32*n) (by omega) (by omega)).symm

/-- Every matching input round trips exactly as its selector and ordered
    static ABI words. A prefix alone cannot disclose a missing argument. -/
theorem Shape.roundTrip (s : Shape) (input : ByteArray) (matched : s.matches input = true) :
    (s.words input).foldl (· ++ ·) s.selector = input := by
  simp only [Shape.matches, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at matched
  rw [← matched.2]
  unfold Shape.words
  rw [append_words]
  change input.extract 0 s.width = input
  rw [← matched.1.2, ByteArray.extract_zero_size]

structure Write where
  pc : Nat
  address : Expr
  data : Expr
  operand : Ref
  deriving Inhabited

private structure Stack where
  head : Array Expr := #[]
  parent : Nat
  skipped : Nat := 0
  deriving Inhabited

private def Stack.get (s : Stack) (i : Nat) : Expr :=
  s.head[i]?.getD (.ref (.entry s.parent (s.skipped + (i-s.head.size))))

private structure State where
  stack : Stack
  writes : List Write := []
  deriving Inhabited

private def constant : Expr → Option Nat
  | .lit w => some w.toNat
  | _ => none

/-- Constants are residues here. Widths and offsets used to propose a frame
    are bounded separately; the matcher still checks the actual input. -/
private def address (e : Expr) : Expr × Nat :=
  match e with
  | .lit w => (.lit (UInt256.ofNat 0),w.toNat)
  | .binary 1 (.lit n) b | .binary 1 b (.lit n) =>
    let (base,delta) := address b
    (base,(delta+n.toNat)%UInt256.size)
  | _ => (e,0)

private def relative? (base point : Expr) : Option Nat := do
  let (a,x) := address base
  let (b,y) := address point
  guard (a == b)
  return (UInt256.size+y-x)%UInt256.size

private def byteLength? (base start size : Expr) : Option Nat :=
  match size with
  | .lit n => if base == start then some n.toNat else none
  | .binary 3 finish from_ => if from_ == start then relative? base finish else none
  | _ => none

private def propose (start size : Expr) (writes : List Write) : Option Shape := do
  -- Walk newest to oldest. Only the suffix after this selector store can
  -- form its argument words. Reject imprecise, partial and reordered slots.
  let rec scan (later : List Write) : List Write → Option Shape
    | [] => none
    | w :: earlier =>
      let candidate := do
        let .lit selectorWord := w.data | none
        let width ← byteLength? w.address start size
        guard (width % 32 == 4 && width ≤ 4+32*32)
        let slots := (width-4)/32
        let mut args : Array (Option Field) := Array.replicate slots none
        for store in later do
          let offset ← relative? w.address store.address
          guard (4 ≤ offset && (offset-4)%32 == 0 && offset < width)
          args := args.setIfInBounds ((offset-4)/32) (some ⟨store.pc,store.operand,(constant store.data).map UInt256.ofNat⟩)
        let fields ← args.toList.mapM id
        let selector := (IR.be32 selectorWord).extract 0 4
        guard (selector.data.any (· != 0))
        -- A concrete start plus canonical consecutive writes covers every
        -- input byte. Verify the natural endpoints before using the frame
        -- without a runtime match. The first word contributes four bytes.
        let absolute := do
          let base ← constant w.address
          guard (constant start == some base && constant size == some width && base+width+32 ≤ UInt256.size)
          guard (later.length == slots && later.zipIdx.all (fun (store,i) =>
            constant store.address == some (base+4+32*i)))
          return base
        return ⟨selectorWord,w.pc,fields,absolute⟩
      candidate <|> scan (w::later) earlier
  scan [] writes

private def nodes : Expr → Nat
  | .unary _ a | .sampledUnary _ _ a => 1 + nodes a
  | .binary _ a b => 1 + nodes a + nodes b
  | .ternary _ a b c => 1 + nodes a + nodes b + nodes c
  | _ => 1

private def bounded (line : Line) (e : Expr) : Expr :=
  if nodes e ≤ 32 then e else .ref (.word line.pc)

private def result (line : Line) (args : List Expr) : Expr :=
  let op := line.instruction.opcode
  if 0x5f ≤ op && op ≤ 0x7f then .lit (UInt256.ofNat line.instruction.pushedValue)
  else match args with
    | [a,b] => if (Word.binary op).isSome then bounded line (Expr.foldBinary op a b)
      else .ref (.word line.pc)
    | [a] => if (Word.unary op).isSome then bounded line (Expr.foldUnary op a)
      else .ref (.word line.pc)
    | _ => .ref (.word line.pc)

private def runBlock (block : Graph.Block) (before : State)
    (bounds : Std.HashMap Nat MemoryRange.Range) (plans : Std.HashMap Nat Shape) : Option State × Std.HashMap Nat Shape := Id.run do
  let mut plans := plans
  let mut defs : Std.HashMap Ref Expr := {}
  let mut writes := before.writes
  let lookup := fun (defs : Std.HashMap Ref Expr) (ref : Ref) => match ref with
    | .entry pc depth => if pc == block.pc then before.stack.get depth else .ref ref
    | _ => defs.getD ref (.ref ref)
  for line in block.lines do
    let op := line.instruction.opcode
    let args := line.inputs.map (lookup defs)
    if let some out := line.output then
      let v := match bounds[line.pc]?.bind singleton? with
        | some w => Expr.lit w
        | none => result line args
      defs := defs.insert out v
    if op == 0x52 then
      if let p::v::_ := args then
        if let some raw := line.inputs[1]? then writes := ⟨line.pc,p,v,raw⟩ :: writes.take 32
    else if let some i := Graph.callOutputIndex? op then
      if let some shape := (do propose (← args[i-2]?) (← args[i-1]?) writes) then
        plans := plans.insert line.pc shape
      if (args[i+1]?.bind constant) != some 0 then writes := []
    else if op == 0x53 || [0x37,0x39,0x3c,0x3e,0x5e].contains op then writes := []
  let exit_ := block.exitStack
  let own := (exit_.words.map (lookup defs)).toArray
  let previous := before.stack
  -- A missing predecessor operand gets its actual entry identity. Cap
  -- expression forwarding; an omitted value becomes a fresh block input.
  let known := own ++ previous.head.extract exit_.skipped previous.head.size
  if known.size > 1024 then return (none,plans)
  let stack : Stack := ⟨known,previous.parent,previous.skipped + (exit_.skipped - previous.head.size)⟩
  return (some ⟨stack,writes⟩,plans)

/-- Continue a construction over a branch only when the source-matching,
    closed range graph gives the destination a single earlier predecessor.
    Joins and back edges start a fresh observation; input matching remains
    necessary even when a source-relative address difference was inferred. -/
def analyze (img : Graph.Image) (ranges : Option MemoryRangeFlow.Plan)
    (bounds : Std.HashMap Nat MemoryRange.Range) : Std.HashMap Nat Shape := Id.run do
  let mut parents : Std.HashMap Nat (Option Nat) := {}
  if let some range := ranges then
    if range.source == img.code then
      for block in img.blocks do
        let some tail := block.lines.back? | continue
        for target in range.edges[tail.pc]?.getD [] do
          let p := match parents[target]? with
            | none => some block.pc
            | some old => old.filter (· == block.pc)
          parents := parents.insert target p
  let mut ends : Std.HashMap Nat State := {}
  let mut plans := {}
  for block in img.blocks do
    let parent := (parents[block.pc]?.join).filter (· < block.pc)
    let before := (parent.bind (ends[·]?)).getD ⟨{parent := block.pc},[]⟩
    let (after,found) := runBlock block before bounds plans
    plans := found
    if let some state := after then ends := ends.insert block.pc state
  return plans

end Decompiler.Reading.CallData
