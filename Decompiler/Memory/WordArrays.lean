import Decompiler.Memory.ObjectFrames

namespace Decompiler.MemoryObjects.WordArrays

open EvmSemantics SSA MemoryBytes MemoryPresentation

structure Reserve where
  header : Nat
  cursor : Nat
  base : Ref
  count : Ref
  slot : UInt256
  deriving Inhabited

def Reserve.next (p n : UInt256) := UInt256.add p (UInt256.add 32 (UInt256.mul 32 n))

/-- Unlike the calldata constructor, these constructors store the array
    header first. If it overlaps the cursor word the later cursor wins. -/
def Reserve.apply (f : Reserve) (p n : UInt256) (before : Sequence) :=
  putWord (putWord before p n) f.slot (Reserve.next p n)

theorem Reserve.apply_source (f : Reserve) (p n : UInt256) {before : Sequence} {m : ByteArray}
    (h : PackedHash.Matches before m) :
    PackedHash.Matches (f.apply p n before) (MachineState.writeBytes
      (MachineState.writeBytes m (IR.be32 n) p.toNat) (IR.be32 (Reserve.next p n)) f.slot.toNat) :=
  putWord_matches (putWord_matches h p n) f.slot _

structure Plan where
  reserves : Std.HashMap Nat Reserve := {}
  headers : Std.HashMap Nat Nat := {}
  lengths : Std.HashSet Nat := {}
  elements : Std.HashMap Nat (Ref × Ref) := {}
  deriving Inhabited

private def reserve? (syms : Values) (load first last : Line) : Option Reserve := do
  guard (load.instruction.opcode == 0x51 && first.instruction.opcode == 0x52 && last.instruction.opcode == 0x52)
  let base ← load.output
  let slot ← (lookup syms (← load.inputs[0]?)).literal
  guard (first.inputs[0]? == some base && (lookup syms (← last.inputs[0]?)).literal == some slot)
  let count ← first.inputs[1]?
  let width := ((lookup syms count).literal.map (fun n => Sum.val (UInt256.mul 32 n))).getD (.atom (.scaled count))
  let next := (lookup syms base).add ((Sum.val 32).add width)
  guard ((lookup syms (← last.inputs[1]?)).same next)
  return ⟨first.pc,last.pc,base,count,slot⟩

/-- Evidence for a length field is a bound tested against this header and
    a word-stride address from that very base and index, in a single
    source corridor. The access still observes the current memory version. -/
private def lengthSites (rows : Array Line) (owner endPC : Nat) (wanted : Std.HashSet Nat) : List Nat := Id.run do
  let syms := symbols rows
  let mut reads : Std.HashMap Ref Sum := {}
  let mut samples : List (Nat × Sum) := []
  let mut comparisons : Std.HashMap Ref (List Nat × Sum) := {}
  let mut bounds : List (List Nat × Sum) := []
  let mut found := []
  for row in rows do
    let op := row.instruction.opcode
    if mayWrite op then samples := []
    if op == 0x51 || op == 0x52 then
      if let some a := row.inputs[0]? then
        let addr := lookup syms a
        if owner ≤ row.pc && row.pc < endPC then
          for (sites,element) in bounds do
            if addr.same element then found := sites ++ found
        if op == 0x51 then
          reads := reads.insert (.word row.pc) addr
          if wanted.contains row.pc then samples := (row.pc,addr)::samples
    else if op == 0x10 || op == 0x11 then
      let some [a,b] := some row.inputs | continue
      let (ix,size) := if op == 0x10 then (a,b) else (b,a)
      let .word pc := size | continue
      let some base := reads[size]? | continue
      let stride := ((lookup syms ix).literal.map (fun n => Sum.val (UInt256.mul 32 n))).getD (.atom (.scaled ix))
      let sites := (if wanted.contains pc then [pc] else []) ++
        (samples.filterMap fun (k,a) => if a.same base then some k else none)
      comparisons := comparisons.insert (.word row.pc) (sites.eraseDups,base.add ((Sum.val 32).add stride))
    else if op == 0x15 then
      if let some bound := row.inputs[0]?.bind (comparisons[·]?) then comparisons := comparisons.insert (.word row.pc) bound
    else if op == 0x57 then
      if let some bound := row.inputs[1]?.bind (comparisons[·]?) then bounds := bound :: bounds
  return found

private def element? (a : Sum) : Option { pair : Ref × Ref //
    a.same ⟨32,[.value pair.1,.scaled pair.2]⟩ = true } := do
  let pair ← match a.terms with
    | [.value base,.scaled idx] | [.scaled idx,.value base] => some (base,idx)
    | _ => none
  if h : a.same ⟨32,[.value pair.1,.scaled pair.2]⟩ = true then return ⟨pair,h⟩ else none

def analyze (img : Graph.Image) (all_ : Std.HashMap Nat (List Nat)) (pred : Std.HashMap Nat (Option Nat)) (wanted : Std.HashSet Nat)
    (visible : Nat → Bool) : Plan := Id.run do
  let mut p : Plan := {}
  for b in img.blocks do
    if !b.lines.any (fun l => l.instruction.opcode == 0x51 || l.instruction.opcode == 0x52) then continue
    let events := b.lines.filter (fun l => !stackArithmetic l.instruction.opcode)
    let forms := symbols b.lines
    for row in events do
      if row.instruction.opcode != 0x51 && row.instruction.opcode != 0x52 then continue
      let some r := row.inputs[0]? | continue
      if let some pair := element? (lookup forms r) then
        p := {p with elements := p.elements.insert row.pc pair.val}
    for i in [2:events.size] do
      let some a := events[i-2]? | continue
      let some h := events[i-1]? | continue
      let some c := events[i]? | continue
      if let some r := reserve? forms a h c then
        if visible r.header || visible r.cursor then
          p := {p with reserves := p.reserves.insert r.cursor r,headers := p.headers.insert r.header r.cursor}
    let rows := corridorRows (corridor img pred b 3)
    if rows.any (fun l => wanted.contains l.pc) then
      for site in lengthSites rows b.pc b.nextPC wanted do p := {p with lengths := p.lengths.insert site}
    let ps := all_.getD b.pc []
    if 1 < ps.length && ps.length ≤ 6 && b.lines.any (fun r => p.elements.contains r.pc) then
      for parent in ps do
        let some src := img.blockIndex[parent]?.bind (img.blocks[·]?) | continue
        let path := corridor img pred src 3
        if path.any (·.pc == b.pc) then continue
        let branch := corridorRows (path.push b)
        if branch.any (fun l => wanted.contains l.pc) then
          for site in lengthSites branch b.pc b.nextPC wanted do p := {p with lengths := p.lengths.insert site}
  return p

end Decompiler.MemoryObjects.WordArrays
