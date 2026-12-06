import Decompiler.DSL

namespace Decompiler

structure RegionCounts where
  admittedGraph : Bool := false
  single : Nat := 0
  diamond : Nat := 0
  preLoop : Nat := 0
  postLoop : Nat := 0
  guards : Nat := 0
  conditionalGotos : Nat := 0
  indirect : Nat := 0
  switches : Nat := 0
  switchArms : Nat := 0
  splitCycles : Nat := 0
  dispatchers : Nat := 0
  copies : Nat := 0
  checkedProducers : Nat := 0
  payloadSites : Nat := 0
  deriving Repr, Inhabited

private def operandCount (n : RegionCounts) : BranchOperand → RegionCounts
  | .computed _ => {n with checkedProducers := n.checkedProducers+1}
  | _ => n

private def Region.countInto (n : RegionCounts) : Region → RegionCounts
  | .payloadCases sites b => b.countInto {n with payloadSites := n.payloadSites+sites.length}
  | .ops _ => n
  | .seq a b => b.countInto (a.countInto n)
  | .single k b => b.countInto (operandCount {n with single := n.single+1} k)
  | .diamond k _ a b => b.countInto (a.countInto (operandCount {n with diamond := n.diamond+1} k))
  | .preLoop _ k _ b => b.countInto (operandCount {n with preLoop := n.preLoop+1} k)
  | .postLoop k b => b.countInto (operandCount {n with postLoop := n.postLoop+1} k)
  | .failPath k b => b.countInto (operandCount {n with guards := n.guards+1} k)
  | .require_ k _ => operandCount {n with guards := n.guards+1} k
  | .sharedGuard .. => {n with guards := n.guards+1}
  | .computedJump cond .. => {n with checkedProducers := n.checkedProducers+1, conditionalGotos := n.conditionalGotos+cond.toNat}
  | .jump cond .. => {n with conditionalGotos := n.conditionalGotos+cond.toNat}
  | .indirect .. => {n with indirect := n.indirect+1}
  | .switchWord _ arms => {n with switches := n.switches+1, switchArms := n.switchArms+arms.size}
  | .splitCycle .. => {n with splitCycles := n.splitCycles+1}
  | .dispatcher .. => {n with dispatchers := n.dispatchers+1}
  | .cloneJump cond .. => {n with copies := n.copies+1, conditionalGotos := n.conditionalGotos+cond.toNat}

def counts (p : Program) : RegionCounts :=
  p.layout.countInto {admittedGraph := p.layoutRecovered}

/-- Static source sites, counted once regardless of layout cloning or execution frequency. -/
structure MemoryCounts where
  loads : Nat := 0
  stores : Nat := 0
  hashes : Nat := 0
  directLoadSites : Nat := 0
  directByteSites : Nat := 0
  forwardedLoadSites : Nat := 0
  preimageSites : Nat := 0
  joinedUses : Nat := 0
  indexedLoadSites : Nat := 0
  literalLoadSites : Nat := 0
  outputPreimages : Nat := 0
  byteStoreSites : Nat := 0
  copySites : Nat := 0
  packedLoadSites : Nat := 0
  packedHashSites : Nat := 0
  messagePreimages : Nat := 0
  deriving Repr

def memoryCounts (p : Program) : MemoryCounts := Id.run do
  let mut totals : MemoryCounts := {}
  for row in p.sourceSSA do
    let use := p.memoryMode.useAt row.pc
    let opcode := row.instruction.opcode
    let rule := p.memoryMode.ruleAt row.pc
    if rule.bytes.isSome then totals := {totals with directByteSites := totals.directByteSites+1}
    let hint := p.memoryMode.hintAt row.pc
    if [0xf0,0xf1,0xf2,0xf4,0xf5,0xfa].contains opcode && (!use.first.isEmpty || !use.pieces.isEmpty) then
      totals := {totals with messagePreimages := totals.messagePreimages+1}
    if opcode == 0x53 then totals := {totals with byteStoreSites := totals.byteStoreSites+1}
    if [0x37,0x39,0x3c,0x3e,0x5e].contains opcode then totals := {totals with copySites := totals.copySites+1}
    if (opcode == 0xf3 || opcode == 0xfd || (0xa0 ≤ opcode && opcode ≤ 0xa4)) && (!use.first.isEmpty || !use.pieces.isEmpty) then
      totals := {totals with outputPreimages := totals.outputPreimages+1}
    if opcode == 0x51 then
      totals := {totals with
        loads := totals.loads+1, directLoadSites := totals.directLoadSites+rule.word.isSome.toNat
        packedLoadSites := totals.packedLoadSites+(!use.pieces.isEmpty).toNat
        indexedLoadSites := totals.indexedLoadSites+(!hint.offsets.isEmpty).toNat
        literalLoadSites := totals.literalLoadSites+(!hint.values.isEmpty).toNat
        forwardedLoadSites := totals.forwardedLoadSites+(!use.first.isEmpty).toNat}
    if opcode == 0x52 then totals := {totals with stores := totals.stores+1}
    if opcode == 0x20 then
      totals := {totals with
        hashes := totals.hashes+1
        packedHashSites := totals.packedHashSites+(!use.pieces.isEmpty).toNat
        preimageSites := totals.preimageSites+(!use.first.isEmpty).toNat}
    if use.first.length > 1 || use.second.length > 1 then totals := {totals with joinedUses := totals.joinedUses+1}
  return totals

end Decompiler
