import Decompiler.Memory.ObjectModel
import Decompiler.Memory.ByteFlow

namespace Decompiler.MemoryObjects
open EvmSemantics SSA

/-- Addresses are sums in the EVM word ring. Keeping terms separate lets
    the checker handle reassociation without identifying distinct SSA words. -/
inductive Atom where
  | value (r : Ref) | scaled (r : Ref) | retSize (epoch : Option Nat) | roundedRet (epoch : Option Nat) | inputEnd
  deriving DecidableEq, BEq, Inhabited

structure Sum where
  k : UInt256 := 0
  terms : List Atom := []
  deriving Inhabited

def Sum.val (n : UInt256) : Sum := ⟨n,[]⟩
def Sum.atom (a : Atom) : Sum := ⟨0,[a]⟩
def Sum.add (a b : Sum) : Sum := ⟨UInt256.add a.k b.k,a.terms ++ b.terms⟩
def Sum.same (a b : Sum) : Bool := decide (a.k = b.k ∧ a.terms.Perm b.terms)
def Sum.literal (s : Sum) : Option UInt256 := if s.terms.isEmpty then some s.k else none

private def addTerms (env : Atom → UInt256) (xs : List Atom) (k : UInt256) :=
  xs.foldr (fun a old => UInt256.add (env a) old) k

def Sum.eval (s : Sum) (env : Atom → UInt256) := addTerms env s.terms s.k

private theorem permutes (env : Atom → UInt256) {xs ys : List Atom} (same : xs.Perm ys) (k : UInt256) :
    addTerms env xs k = addTerms env ys k := by
  induction same with
  | nil => rfl
  | cons x _ ih => exact congrArg (UInt256.add (env x)) ih
  | swap x y _ => exact Reading.WordLayout.add_left_comm ..
  | trans _ _ h1 h2 => exact h1.trans h2

theorem Sum.same_eval {a b : Sum} (same : a.same b = true) (env : Atom → UInt256) :
    a.eval env = b.eval env := by
  obtain ⟨hk,h⟩ := of_decide_eq_true same
  exact (congrArg (addTerms env a.terms) hk).trans (permutes env h _)

private theorem addTerms_append (env : Atom → UInt256) (xs ys : List Atom) (a b : UInt256) :
    addTerms env (xs++ys) (UInt256.add a b) = UInt256.add (addTerms env xs a) (addTerms env ys b) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => exact (congrArg (UInt256.add (env y)) ih).trans (Reading.WordLayout.add_left_comm ..)
  | cons x xs ih => exact (congrArg (UInt256.add (env x)) ih).trans (Reading.WordLayout.add_assoc ..).symm

theorem Sum.add_eval (a b : Sum) (env : Atom → UInt256) :
    (a.add b).eval env = UInt256.add (a.eval env) (b.eval env) := addTerms_append ..

abbrev Values := Std.HashMap Ref Sum
def lookup (m : Values) (r : Ref) : Sum := m.getD r (.atom (.value r))

private def scaled? (a b : Sum) : Option Sum := do
  guard (a.literal == some 32 && b.k == 0)
  let [.value r] := b.terms | none
  return .atom (.scaled r)

private def rounded (a b : Sum) : Option Sum := do
  guard (a.literal == some (UInt256.lnot 31) && b.k == 63)
  let [.retSize epoch] := b.terms | none
  return .atom (.roundedRet epoch)

def symbols (rows : Array Line) : Values := Id.run do
  let mut vals := {}
  let mut epoch := none
  for row in rows do
    let op := row.instruction.opcode
    if (Graph.callOutputIndex? op).isSome || op == 0xf0 || op == 0xf5 then epoch := some row.pc
    let some r := row.output | continue
    let args := row.inputs.map (lookup vals)
    let unknown := Sum.atom (.value r)
    let v := if 0x5f ≤ op && op ≤ 0x7f then Sum.val (UInt256.ofNat row.instruction.pushedValue)
      else if op == 0x36 then .atom .inputEnd
      else if op == 0x3d then .atom (.retSize epoch)
      else match args with
        | [a,b] =>
          if op == 1 && a.terms.length+b.terms.length ≤ 8 then a.add b
          else if op == 2 then
            let product := do return Sum.val (UInt256.mul (← a.literal) (← b.literal))
            let stride := fun (w : Sum) (i : Nat) => do
              guard (w.literal == some 32)
              return Sum.atom (.scaled (← row.inputs[i]?))
            (product <|> scaled? a b <|> scaled? b a <|> stride a 1 <|> stride b 0).getD unknown
          else if op == 0x16 then ((rounded a b <|> rounded b a) <|> do return .val (UInt256.land (← a.literal) (← b.literal))).getD unknown
          else if op == 0x0a && !(b.literal.any (fun n => n.toNat ≤ 32)) then unknown
          else ((args.mapM Sum.literal).bind (Word.eval op) |>.map Sum.val).getD unknown
        | _ => ((args.mapM Sum.literal).bind (Word.eval op) |>.map Sum.val).getD unknown
    vals := vals.insert r v
  return vals

def stackArithmetic (op : UInt8) : Bool :=
  (0x5f ≤ op && op ≤ 0x9f) || op == 0x50 || op == 0x5b || (Word.unary op).isSome ||
    (Word.binary op).isSome || op == 8 || op == 9

inductive CopyRole where | cursor | header | payload | tail
  deriving BEq, Inhabited

structure CopyPlan where
  objects : Std.HashMap Nat Copy := {}
  roles : Std.HashMap Nat (Nat × CopyRole) := {}
  zeroFills : Std.HashSet Nat := {}
  deriving Inhabited

def CopyPlan.roleAt (p : CopyPlan) (pc : Nat) : Option (Copy × CopyRole) := do
  let (site,role) ← p.roles[pc]?
  return (← p.objects[site]?,role)

private def allocation (block : Graph.Block) (values : Values) (event : Array Line) (i : Nat) : Option Copy := do
  guard (3 ≤ i)
  let copy ← event[i]?
  let header ← event[i-1]?
  let cursor ← event[i-2]?
  let anchor ← event[i-3]?
  guard (header.instruction.opcode == 0x52 && cursor.instruction.opcode == 0x52 && anchor.instruction.opcode == 0x51)
  let base ← anchor.output
  let slot ← (lookup values (← anchor.inputs[0]?)).literal
  let arg := fun (l : Line) (k : Nat) => (l.inputs[k]?).map (lookup values)
  guard ((← arg cursor 0).literal == some slot && header.inputs[0]? == some base)
  let count ← header.inputs[1]?
  let offset ← copy.inputs[1]?
  let head := lookup values base
  let dest := head.add (.val 32)
  guard ((← arg copy 0).same dest)
  if copy.instruction.opcode == 0x37 then
    let width := Sum.atom (.scaled count)
    guard ((← arg copy 2).same width && (← arg cursor 1).same (dest.add width))
    let tail ← event[i+1]?
    guard (tail.instruction.opcode == 0x52 && (← arg tail 0).same (dest.add width) && (← arg tail 1).literal == some 0)
    return ⟨block.pc,base,count,offset,slot,cursor.pc,header.pc,copy.pc,some tail.pc,.calldataWords⟩
  let [.retSize epoch] := (lookup values count).terms | none
  guard (copy.instruction.opcode == 0x3e && (lookup values count).k == 0 &&
    (← arg copy 2).same (.atom (.retSize epoch)) && (lookup values offset).literal == some 0 &&
    (← arg cursor 1).same (head.add (.atom (.roundedRet epoch))))
  return ⟨block.pc,base,count,offset,slot,cursor.pc,header.pc,copy.pc,none,.returnBytes⟩

def copyPlan (image : Graph.Image) : CopyPlan := Id.run do
  let mut p : CopyPlan := {}
  for block in image.blocks do
    if !block.lines.any (fun l => l.instruction.opcode == 0x37 || l.instruction.opcode == 0x3e) then continue
    let values := symbols block.lines
    let events := block.lines.filter fun l =>
      !(stackArithmetic l.instruction.opcode || l.instruction.opcode == 0x3d || l.instruction.opcode == 0x36)
    for (row,i) in events.toList.zipIdx do
      let op := row.instruction.opcode
      if op != 0x37 && op != 0x3e then continue
      if op == 0x37 && row.inputs[1]?.any (fun r => (lookup values r).same (.atom .inputEnd)) then
        p := {p with zeroFills := p.zeroFills.insert row.pc}
      if let some obj := allocation block values events i then
        let mut roles := p.roles.insert obj.cursorStore (obj.copy,.cursor)
        roles := (roles.insert obj.headerStore (obj.copy,.header)).insert obj.copy (obj.copy,.payload)
        if let some tail := obj.tailStore then roles := roles.insert tail (obj.copy,.tail)
        p := {objects := p.objects.insert obj.copy obj, roles,zeroFills := p.zeroFills}
  return p

end Decompiler.MemoryObjects
