import Decompiler.Graph.Flow
import Decompiler.High.Flow.Arithmetic

namespace Decompiler.High.Flow.Context
open EvmSemantics EVM

/-- Assumed bytecode targets and incoming stack layouts propose syntax only.
    Every accepted edge and value is checked again by the region producer. -/
abbrev Key := Nat × List Nat
abbrev Words := List (Option UInt256)

structure Cursor where
  pc : Nat
  stack : Words
  deriving Inhabited

def words (slots : List Arg) : Words :=
  slots.map fun a => match a with | .literal v => some v | .local _ => none

def operands (stack : Words) : List Arg :=
  stack.map (fun a => a.elim (.local 0) Arg.literal)

def key (targets : IR.Targets) (c : Cursor) : Key :=
  (c.pc,c.stack.map (fun v => (v.filter (fun w => targets.accepts w.toNat)).elim 0 (fun w => w.toNat+1)))

/-- Evaluate one instruction in the analysis domain. PUSH, DUP, SWAP and
    arithmetic propagate constants. All world-dependent results are unknown. -/
def next (src : ByteArray) (targets : IR.Targets) (c : Cursor) (op : Operation)
    (imm : DecompilerBase.Formal.Imm) : List Cursor := Id.run do
  let stk := c.stack
  if op.popArity > stk.length then return []
  let pc := c.pc+1+pushWidth (src[c.pc]?.getD 0)
  let remaining := stk.drop op.popArity
  match op with
  | .Push p =>
    let value := if p.width.val = 0 then some 0 else imm.map Prod.fst
    return [⟨pc,value::stk⟩]
  | .Dup k =>
    let some value := stk[k.idx.val]? | return []
    return [⟨pc,value::stk⟩]
  | .Swap k =>
    let some swapped := stk.exchange 0 (k.idx.val+1) | return []
    return [⟨pc,swapped⟩]
  | .StackMemFlow .JUMP | .StackMemFlow .JUMPI =>
    let cond := if op == .JUMP then some (1 : UInt256) else (stk[1]?).join
    let mut edges := []
    if cond != some 0 then
      if let some dst := stk.head?.join then
        if targets.accepts dst.toNat then edges := [⟨dst.toNat,remaining⟩]
    if op == .JUMPI && (cond.isNone || cond == some 0) then
      edges := ⟨pc,remaining⟩::edges
    return edges
  | .STOP | .RETURN | .REVERT | .INVALID | .SELFDESTRUCT => return []
  | _ =>
    let result := if op == .PC then some (UInt256.ofNat c.pc)
      else if op == .CODESIZE then some (UInt256.ofNat src.size)
      else do
        let algebra ← operator? op
        let values ← (stk.take op.popArity).mapM id
        return algebra.value values
    return [⟨pc,if op.pushArity == 0 then remaining else result::remaining⟩]

private structure Edges where
  next : List Cursor
  branch : Option Key := none
  failure : Bool := false
  deriving Inhabited

private def block (src : ByteArray) (targets : IR.Targets) (start : Cursor) : Edges := Id.run do
  let mut c := start
  for _ in [:512] do
    if c.pc ≥ src.size then return ⟨[],none,false⟩
    if c.pc != start.pc && src[c.pc]? == some 0x5b then return ⟨[c],none,false⟩
    let some (op,imm) := DecompilerBase.Formal.decode src c.pc | return ⟨[],none,true⟩
    let branches := next src targets c op imm
    if op == .JUMPI then return ⟨branches,some (key targets c),false⟩
    if op == .JUMP then return ⟨branches,none,false⟩
    let [after] := branches | return ⟨[],none,op == .REVERT || op == .INVALID⟩
    c := after
  return ⟨[c],none,false⟩

abbrev Plans := Std.HashMap Key Cursor

/-- Build a context-sensitive block graph first. In particular, the same
    Solidity helper called from two return addresses has two successors.
    Compute ordinary and normal immediate postdominators on this graph. -/
def joins (src : ByteArray) (targets : IR.Targets) : Plans := Id.run do
  let entry : Cursor := ⟨0,[]⟩
  let mut ids : Std.HashMap Key Nat := ({} : Std.HashMap Key Nat).insert (key targets entry) 0
  let mut states := #[entry]
  let mut edges : Array Edges := #[]
  let limit := min 16384 (max 128 (4*src.size))
  for i in [:limit] do
    let some start := states[i]? | break
    let facts := block src targets start
    for after in facts.next do
      let k := key targets after
      if !ids.contains k then
        if states.size ≥ limit then return {}
        ids := ids.insert k states.size
        states := states.push after
    edges := edges.push facts
  let sink := states.size
  let mut succ := Array.replicate (sink+1) []
  let mut pred := succ
  let mut normal := succ
  let mut normalBack := succ
  for facts in edges, i in [:edges.size] do
    let xs := facts.next.map (fun c => ids.getD (key targets c) sink)
    let out := if xs.isEmpty then [sink] else xs
    succ := succ.set! i out
    for j in out do pred := pred.modify j (i :: ·)
    unless facts.failure do
      normal := normal.set! i out
      for j in out do normalBack := normalBack.modify j (i :: ·)
  let post := Graph.immediateDominators pred succ sink
  let normalPost := Graph.immediateDominators normalBack normal sink
  let mut plans := {}
  for facts in edges, i in [:edges.size] do
    let some site := facts.branch | continue
    if facts.next.length < 2 then continue
    let ordinary := post[i]?.bind (states[·]?)
    let successful := normalPost[i]?.bind (states[·]?)
    if let some target := ordinary <|> successful then
      if target.pc != site.1 then plans := plans.insert site target
  return plans

end Decompiler.High.Flow.Context
