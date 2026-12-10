import Decompiler.Memory.ByteRegionPatchFacts
import Decompiler.Memory.ByteObservedWordFacts
import Decompiler.Graph

namespace Decompiler.Reading.SampledWords

open EvmSemantics MemoryBytes SSA

/-- A successful ordinary store is a linear byte update even when the word
    address is near 2^256. All operands refer to the same straight-line visit. -/
structure Store where
  address : Expr
  operand : Expr
  byte : Bool
  deriving Inhabited

def Store.data (s : Store) : Value :=
  if s.byte then .byte s.operand else .word s.operand

def Store.apply (s : Store) (previous : Segment) : Segment :=
  ByteRegionPatch.segment previous s.address s.data

structure Read where
  address : Expr
  previous : Expr
  producer : Nat
  stores : List Store
  deriving Inhabited

def Read.initial (r : Read) : Segment :=
  ⟨r.address,numeral 32,.word r.previous⟩

def Read.segment (r : Read) : Segment :=
  r.stores.foldl (fun old store => store.apply old) r.initial

/-- The actual writes between the sampled load and this consumer, in EVM
    execution order. Unknown memory effects terminate the local search. -/
inductive Writes (env : Environment) : List Store → ByteArray → ByteArray → Prop where
  | nil (m : ByteArray) : Writes env [] m m
  | cons (s : Store) {ss m final addr data}
      (point : s.address.eval env.words = some addr)
      (bytes : s.data.eval env = some data)
      (tail : Writes env ss (MachineState.writeBytes m data.toBytes addr.toNat) final) :
      Writes env (s :: ss) m final

theorem Writes.preserves {env : Environment} {ss : List Store} {before after : ByteArray}
    (written : Writes env ss before after) (previous : Segment) (holds : previous.Holds env before) :
    (ss.foldl (fun old store => store.apply old) previous).Holds env after := by
  induction written generalizing previous with
  | nil => exact holds
  | cons s point data _ ih =>
    exact ih (s.apply previous) (ByteRegionPatch.segment_sound holds point data rfl)

theorem Read.sound (r : Read) {env : Environment} {before after : ByteArray}
    (sampled : r.initial.Holds env before) (written : Writes env r.stores before after) :
    r.segment.Holds env after := written.preserves _ sampled

theorem Read.sound_fromWord (r : Read) {env : Environment} {before after : ByteArray}
    {address : UInt256} (point : r.address.eval env.words = some address)
    (sampled : r.previous.eval env.words = some (MachineState.readWord before address.toNat))
    (writes : Writes env r.stores before after) : r.segment.Holds env after :=
  r.sound ⟨address,32,point,rfl,ByteObservedWord.word_resolves sampled⟩ writes

def Read.expressions (r : Read) : List Expr :=
  r.previous :: r.address :: r.stores.flatMap fun s => [s.address,s.operand]

def Read.text (r : Read) (scalar : Expr → String) : String :=
  let previous := scalar r.previous
  if r.stores.isEmpty then previous else
    let updates := r.stores.map fun s =>
      (if s.byte then "byte" else "word") ++ "(at=" ++ scalar s.address ++ ", value=" ++ scalar s.operand ++ ")"
    "word_after_stores(" ++ previous ++ ", slot=" ++ scalar r.address ++
      ", writes=[" ++ String.intercalate ", " updates ++ "])"

private inductive Address where
  | absolute (word : UInt256)
  | sampled (operand : Ref)
  deriving BEq, Hashable

private def Address.expr : Address → Expr
  | .absolute word => .lit word
  | .sampled operand => .ref operand

private def collect (block : Graph.Block) (table : Std.HashMap Nat Read) : Std.HashMap Nat Read := Id.run do
  let mut table := table
  let mut constants : Std.HashMap Ref UInt256 := {}
  let mut anchors : Std.HashMap Address (Nat × Expr × Nat) := {}
  let mut stores : Array Store := #[]
  for line in block.lines do
    let op := line.instruction.opcode
    if 0x5f ≤ op && op ≤ 0x7f then
      if let some r := line.output then
        constants := constants.insert r (UInt256.ofNat line.instruction.pushedValue)
    let key := fun r => (constants[r]?.map Address.absolute).getD (.sampled r)
    if op == 0x51 then
      let some r := line.inputs[0]? | continue
      if line.output != some (.word line.pc) then continue
      let location := key r
      if let some (site,old,first) := anchors[location]? then
        if stores.size-first ≤ 8 then
          table := table.insert line.pc ⟨location.expr,old,site,(stores.extract first stores.size).toList⟩
      anchors := anchors.insert location (line.pc,.ref (.word line.pc),stores.size)
    else if op == 0x52 || op == 0x53 then
      let a::b::_ := line.inputs | return table
      let location := key a
      let operand := (key b).expr
      stores := stores.push ⟨location.expr,operand,op == 0x53⟩
      if op == 0x52 then anchors := anchors.insert location (line.pc,operand,stores.size)
    else if [0x37,0x39,0x3c,0x3e,0x5e,0xf1,0xf2,0xf4,0xfa].contains op then
      stores := #[]
      anchors := {}
  return table

def analyze (img : Graph.Image) : Std.HashMap Nat Read :=
  img.blocks.foldl (fun table b => collect b table) {}

end Decompiler.Reading.SampledWords
