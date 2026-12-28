import Std.Data.TreeMap.Basic
import Decompiler.High.Pure
import DecompilerBase.Formal.Derive

/-!
Reconstruct computations in the language's sole expression tree. No printed
source is parsed as an intermediate representation. Every candidate is checked
against the exact value, independently derived charges and terminal action.
-/
namespace Decompiler.High.Recovery
open DecompilerBase.Formal
open EvmLang.High

/-- Charge for the *expanded* syntax tree, including both uses after DUP.
    The bound is enforced before printing or evaluating a term. A failed
    reconstruction propagates through value uses but leaves unrelated stack
    entries and the concrete evaluation intact. -/
private structure Term where
  expr : Expr
  weight : Nat

private def literal (v : EvmSemantics.UInt256) : Term := ⟨.literal (.uint v), 1⟩

private def call (op : String) (args : List Term) (fields : List EvmLang.Field := []) : Option Term := do
  let weight := 8 + (args.map (·.weight + 2)).sum
  guard (weight ≤ 384)
  return ⟨.apply op fields (args.map (·.expr)),weight⟩

/-- The expression language distinguishes booleans from numeric values.
    Comparisons used as EVM operands must explicitly reconstruct 0 or 1. -/
private def comparison (op : String) (args : List Term) : Option Term := do
  let test ← call op args
  guard (test.weight + 10 ≤ 384)
  return ⟨.branch test.expr (literal 1).expr (literal 0).expr,test.weight + 10⟩

private def calculate (op : Op) (operands : List (Option Term)) : Option Term := do
  let args ← operands.mapM id
  match op with
  | .arith .ADD => call "+" args
  | .arith .MUL => call "*" args
  | .arith .SUB => call "-" args
  | .arith .DIV => call "/" args
  | .arith .SDIV => call "evm.sdiv" args
  | .arith .MOD => call "%" args
  | .arith .SMOD => call "evm.smod" args
  | .arith .ADDMOD => call "evm.addmod" args
  | .arith .MULMOD => call "evm.mulmod" args
  | .arith .EXP => call "evm.exp" args
  | .arith .SIGNEXTEND => call "evm.signextend" args
  | .bits .LT => comparison "<" args
  | .bits .GT => comparison ">" args
  | .bits .SLT => call "evm.slt" args
  | .bits .SGT => call "evm.sgt" args
  | .bits .EQ => comparison "==" args
  | .bits .ISZERO => comparison "==" (args ++ [literal 0])
  | .bits .AND => call "&" args
  | .bits .OR => call "|" args
  | .bits .XOR => call "^" args
  | .bits .NOT => call "evm.not" args
  | .bits .BYTE => call "evm.byte" args
  -- Infix shifts put the value first. Named EVM primitives retain the
  -- original top-of-stack argument order, including evm.sar(count, value).
  | .bits .SHL => call "<<" args.reverse
  | .bits .SHR => call ">>" args.reverse
  | .bits .SAR => call "evm.sar" args
  | .bits .CLZ => call "evm.clz" args
  | _ => none

/-- Keep a single source operation legible. A longer constant chain
    can use the short result already computed by the checked execution.
    Do not absorb an opaque load, a digest or a packed byte expression. -/
private def wordArithmetic : Expr → Bool
  | .literal (.uint _) => true
  | .apply _ [] [a] => wordArithmetic a
  | .apply _ [] [a,b] => wordArithmetic a && wordArithmetic b
  | .apply _ [] [a,b,c] => wordArithmetic a && wordArithmetic b && wordArithmetic c
  | _ => false
termination_by structural e => e

private def shortResult (t : Term) (n : EvmSemantics.UInt256) : Term :=
  if t.weight ≥ 24 && n.toNat < 65536 && wordArithmetic t.expr then literal n else t

private theorem shortResult_ok (t : Term) (n : EvmSemantics.UInt256)
    (prior : evalPure t.expr = some (.uint n)) :
    evalPure (shortResult t n).expr = some (.uint n) := by
  unfold shortResult
  split
  · rfl
  · exact prior

/-- Position in the original 32-byte, big-endian numeric value. MSTORE8
    writes position 31. Copies retain this identity even across overlap. -/
private structure Cell where
  writer : Nat
  index : Nat
  value : Option Term

-- TreeMap comparisons reduce in the kernel during offline proof replay.
private abbrev Memory := Std.TreeMap Nat Cell

private def consecutive (first next : Option Cell) (count : Nat) : Bool :=
  match first, next with
  | some a, some b => a.writer == b.writer && a.index + count == b.index
  | none, none => true
  | _, _ => false

/-- Adjacent positions of one writer form one field. A suffix can be packed
    directly at its actual width. A non-suffix needs an explicit strict slice.
    Absent cells denote zero bytes, including unwritten memory past its end. -/
private def field (first : Option Cell) (count : Nat) : Option (EvmLang.Field × Term) := do
  let some cell := first
    | return (.fixed count, ⟨.literal (.bytes (List.replicate count 0)),count + 1⟩)
  let v ← cell.value
  guard (cell.index + count ≤ 32)
  if cell.index + count == 32 then return (.uint (8 * count),v)
  if let .literal scalar := v.expr then
    let bytes ← EvmLang.Layout.packField (.uint 256) scalar
    let part ← EvmLang.Octets.strict bytes cell.index count
    return (.fixed count,⟨.literal (.bytes part),count + 1⟩)
  let bytes ← call "pack_bytes" [v] [.uint 256]
  let part ← call "slice" [bytes,literal (.ofNat cell.index),literal (.ofNat count)]
  return (.fixed count,part)

private def readFields (memory : Memory) (start size : Nat) : Option (List (EvmLang.Field × Term)) := do
  guard (0 < size && size ≤ 4096)
  let mut parts := []
  let mut first := memory[start]?
  let mut count := 1
  for i in [1:size] do
    let cell := memory[start+i]?
    if consecutive first cell count then
      count := count + 1
    else
      parts := (← field first count) :: parts
      -- Even one simple field needs a type, argument and separator.
      guard (parts.length < 64)
      first := cell
      count := 1
  return ((← field first count) :: parts).reverse

private def pack (fields : List (EvmLang.Field × Term)) : Option Term := do
  if let [(.fixed _,v)] := fields then return v
  -- A full MSTORE of an immediately consumed hash is the original
  -- digest. Avoid an artificial encode/decode boundary in the reading.
  if let [(.uint 256,v)] := fields then
    if let .apply "unpack_bytes" [.uint 256] [hash] := v.expr then
      return ⟨hash,v.weight⟩
  call "pack_bytes" (fields.map Prod.snd) (fields.map Prod.fst)

private def load (memory : Memory) (start : Nat) (actual : EvmSemantics.UInt256) : Option Term := do
  let fields ← readFields memory start 32
  -- Preserve a complete stored value without an encode/decode round trip.
  if let [(.uint 256,v)] := fields then return v
  -- A read from unwritten bytes or a patchwork of literal bytes already
  -- has a simpler spelling in the concrete state computed by the checker.
  if fields.all (fun (_,v) => match v.expr with | .literal _ => true | _ => false) then
    return literal actual
  call "unpack_bytes" [← pack fields] [.uint 256]

private structure Shadow where
  stack : List (Option Term) := []
  memory : Memory := {}

private def advance (s : Shadow) (op : Op) (before after : Local) : Option Shadow := do
  let arity := op.operation.popArity
  let mut stack := s.stack.drop arity
  let mut memory := s.memory
  match op with
  | .push _ | .pc | .msize =>
    stack := some (literal (← after.stack.head?)) :: stack
  | .dup d => stack := (← s.stack[d.idx.val]?) :: s.stack
  | .swap d => stack ← s.stack.exchange 0 (d.idx.val + 1)
  | .arith _ | .bits _ =>
    let n ← after.stack.head?
    stack := (calculate op (s.stack.take arity)).map (shortResult · n) :: stack
  | .pop | .dest => pure ()
  | .hash =>
    let start::len::_ := before.stack | none
    let size := len.toNat
    guard (size ≤ 4096)
    -- Unwritten memory is zero. Address arithmetic here uses mathematical
    -- indices after evaluating the original 256-bit operands.
    let input ← if (List.range size).all (fun i => !memory.contains (start.toNat + i)) then
        call "bytes.zeros" [literal len]
      else do pack (← readFields memory start.toNat size)
    let hash ← call "evm.keccak256" [input]
    stack := (call "unpack_bytes" [hash] [.uint 256]) :: stack
  | .load => stack := load memory (← before.stack.head?).toNat (← after.stack.head?) :: stack
  | .store | .store8 =>
    let addr ← before.stack.head?
    let v ← s.stack[1]?
    let n := match op with | .store => 32 | _ => 1
    for i in [:n] do
      memory := memory.insert (addr.toNat+i) ⟨before.pc.toNat,32-n+i,v⟩
  | .copy =>
    let dst::src::n::_ := before.stack | none
    guard (n.toNat ≤ 4096)
    -- Every source cell comes from the previous version, including when a
    -- destination byte would otherwise overwrite a later source byte.
    for i in [:n.toNat] do
      let target := dst.toNat+i
      match s.memory[src.toNat+i]? with
      | none => memory := memory.erase target
      | some cell => memory := memory.insert target cell
  | .ret | .rev => none
  guard (stack.length == after.stack.length)
  return ⟨stack,memory⟩

/-- Reuse the certified fragment's concrete transitions for addresses, lengths,
    costs and fallback bytes. No expression introduces a new checkpoint. -/
def candidate (src : ByteArray) (rows : List Row) : Option Expr := do
  let mut state : Local := {}
  let mut shadow : Shadow := {}
  let steps := rows.length
  guard (steps ≤ 4096)
  for row in rows do
    let site ← site? src state
    let effect ← effect? state site.imm site.op
    guard (decide (row = site.row effect.cost))
    match effect.change with
    | .more after =>
      shadow ← advance shadow site.op state after
      state := after
    | .exit _ .stop => none
    | .exit _ (.returned bytes) | .exit _ (.reverted bytes) =>
      guard (row.pc + row.width == src.size)
      let start::size::_ := state.stack | none
      let term := (readFields shadow.memory start.toNat size.toNat).bind pack
      return (term.map (·.expr)).getD (.literal (.bytes bytes))
  none

end Decompiler.High.Recovery
