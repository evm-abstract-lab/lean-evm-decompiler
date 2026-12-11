import Decompiler.Formal.Provenance
import EvmLang.ExpressionText

/-!
Recover closed expressions for the pure-language candidate. The base checker
owns the semantic decision. This pass may discard a reconstruction at any
point without losing a gas checkpoint or changing the attached v1 document.
-/

namespace Decompiler.Formal
open DecompilerBase.Formal
open EvmLang (Field)
open EvmLang.Pure (Document)

namespace Recovery

/-- Charge for the *expanded* syntax tree, including both uses after DUP.
    The bound is enforced before printing or evaluating a term. A failed
    reconstruction propagates through value uses but leaves unrelated stack
    entries and the concrete evaluation intact. -/
private structure Term where
  expr : EvmLang.Pure.Expr
  weight : Nat

private def literal (v : EvmSemantics.UInt256) : Term := ⟨.literal (.uint v), 1⟩

private def call (op : EvmLang.Pure.Op) (args : List Term) : Option Term := do
  let weight := 8 + (args.map (·.weight + 2)).sum
  guard (weight ≤ 384)
  return ⟨.call op (args.map (·.expr)),weight⟩

/-- The expression language distinguishes booleans from numeric values.
    Comparisons used as EVM operands must explicitly reconstruct 0 or 1. -/
private def comparison (op : EvmLang.Pure.Op) (args : List Term) : Option Term := do
  let test ← call op args
  guard (test.weight + 10 ≤ 384)
  return ⟨.branch test.expr (literal 1).expr (literal 0).expr,test.weight + 10⟩

private def calculate (op : Op) (operands : List (Option Term)) : Option Term := do
  let args ← operands.mapM id
  match op with
  | .arith .ADD => call .add args
  | .arith .MUL => call .mul args
  | .arith .SUB => call .sub args
  | .arith .DIV => call .div args
  | .arith .SDIV => call .sdiv args
  | .arith .MOD => call .mod args
  | .arith .SMOD => call .smod args
  | .arith .ADDMOD => call .addmod args
  | .arith .MULMOD => call .mulmod args
  | .arith .EXP => call .exp args
  | .arith .SIGNEXTEND => call .signextend args
  | .bits .LT => comparison .lt args
  | .bits .GT => comparison .gt args
  | .bits .SLT => call .slt args
  | .bits .SGT => call .sgt args
  | .bits .EQ => comparison .equal args
  | .bits .ISZERO => comparison .equal (args ++ [literal 0])
  | .bits .AND => call .bitAnd args
  | .bits .OR => call .bitOr args
  | .bits .XOR => call .bitXor args
  | .bits .NOT => call .bitNot args
  | .bits .BYTE => call .byteAt args
  -- Infix shifts put the value first. Named EVM primitives retain the
  -- original top-of-stack argument order, including evm.sar(count, value).
  | .bits .SHL => call .shl args.reverse
  | .bits .SHR => call .shr args.reverse
  | .bits .SAR => call .sar args
  | .bits .CLZ => call .clz args
  | _ => none

/-- Position in the original 32-byte, big-endian numeric value. MSTORE8
    writes position 31. Copies retain this identity even across overlap. -/
private structure Cell where
  writer : Nat
  index : Nat
  value : Option Term

private abbrev Memory := Std.HashMap Nat Cell

private def consecutive (first next : Option Cell) (count : Nat) : Bool :=
  match first, next with
  | some a, some b => a.writer == b.writer && a.index + count == b.index
  | none, none => true
  | _, _ => false

/-- Adjacent positions of one writer form one field. A suffix can be packed
    directly at its actual width. A non-suffix needs an explicit strict slice.
    Absent cells denote zero bytes, including unwritten memory past its end. -/
private def field (first : Option Cell) (count : Nat) : Option (Field × Term) := do
  let some cell := first
    | return (.fixed count, ⟨.literal (.bytes (List.replicate count 0)),count + 1⟩)
  let v ← cell.value
  guard (cell.index + count ≤ 32)
  if cell.index + count == 32 then return (.uint (8 * count),v)
  if let .literal scalar := v.expr then
    let bytes ← EvmLang.Layout.packField (.uint 256) scalar
    let part ← EvmLang.Octets.strict bytes cell.index count
    return (.fixed count,⟨.literal (.bytes part),count + 1⟩)
  let bytes ← call (.packBytes [.uint 256]) [v]
  let part ← call .slice [bytes,literal (.ofNat cell.index),literal (.ofNat count)]
  return (.fixed count,part)

private def readFields (memory : Memory) (start size : Nat) : Option (List (Field × Term)) := do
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

private def pack (fields : List (Field × Term)) : Option Term := do
  if let [(.fixed _,v)] := fields then return v
  call (.packBytes (fields.map Prod.fst)) (fields.map Prod.snd)

private def load (memory : Memory) (start : Nat) (actual : EvmSemantics.UInt256) : Option Term := do
  let fields ← readFields memory start 32
  -- Preserve a complete stored value without an encode/decode round trip.
  if let [(.uint 256,v)] := fields then return v
  -- A read from unwritten bytes or a patchwork of literal bytes already
  -- has a simpler spelling in the concrete state computed by the checker.
  if fields.all (fun (_,v) => match v.expr with | .literal _ => true | _ => false) then
    return literal actual
  call (.unpackBytes [.uint 256]) [← pack fields]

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
  | .arith _ | .bits _ => stack := calculate op (s.stack.take arity) :: stack
  | .pop | .dest => pure ()
  | .hash => stack := none :: stack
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
def candidate (src : ByteArray) (rows : List Row) : Option Document := do
  let mut state : Local := {}
  let mut shadow : Shadow := {}
  let mut costs := []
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
      costs := effect.cost :: costs
    | .exit _ .stop => none
    | .exit _ (.returned bytes) | .exit _ (.reverted bytes) =>
      guard (costs.length + 1 == steps && row.pc + row.width == src.size)
      let start::size::_ := state.stack | none
      let term := (readFields shadow.memory start.toNat size.toNat).bind pack
      let result := (term.map (·.expr)).getD (.literal (.bytes bytes.eval))
      return ⟨costs.reverse,effect.cost,row.opcode == 0xfd,result⟩
  none

end Recovery

/-- Untrusted candidate only. A consumer must use the base expression checker
    against the exact input and full printed document before publishing it. -/
def recoverExpression (src : ByteArray) (out : DecompilerBase.Formal.Output) : Option String := do
  guard (out.certificate.source == src)
  return (← Recovery.candidate src out.certificate.rows).pretty

end Decompiler.Formal
