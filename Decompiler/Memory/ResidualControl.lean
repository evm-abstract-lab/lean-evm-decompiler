import Decompiler.Memory.RangeFlow

namespace Decompiler.MemoryPresentation.ResidualControl

open EvmSemantics MemoryRangeFlow

/-- Instruction contexts retain the checked continuation key while the
    residual solver still reports source PCs. All contexts of one physical
    reader must be seeded together; selecting a single caller is unsound. -/
structure Data where
  keys : Array Key
  indices : Std.HashMap Key Nat
  parents : Array (List Nat)
  processed : Nat

def covers (data : Data) (key : Key) : Bool :=
  (data.indices[key]?).any fun index => decide (data.keys[index]? = some key)

def transition (data : Data) (origin target : Key) : Bool :=
  match data.indices[origin]?,data.indices[target]? with
  | some before,some after =>
    decide (data.keys[before]? = some origin) &&
    decide (data.keys[after]? = some target) &&
    (data.parents[after]?.getD []).contains before
  | _,_ => false

def localValid (body : IR.Body) (data : Data) (item : Key × State) : Bool :=
  covers data item.1 && decide (key body (item.1.1,item.2) = item.1) &&
    (outgoing body (item.1.1,item.2)).all fun destination =>
      transition data item.1 (key body destination)

/-- The adapter checks every certificate state and every actual outgoing
    transition, including all contexts of shared helper instructions. An
    incomplete index cannot silently turn a residual read into an empty seed.
    Source identity is supplied by the caller's existing matchesBody gate. -/
def validates (ranges : MemoryRangeFlow.Plan) (data : Data) : Bool :=
  let body := ranges.body
  data.parents.size == data.keys.size &&
    covers data (key body (0,{})) &&
    data.keys.toList.all (fun k => ranges.states.contains k) &&
    ranges.states.toList.all (localValid body data)

structure Plan (ranges : MemoryRangeFlow.Plan) extends Data where
  checked : validates ranges toData = true

/-- This graph is built directly from the closed instruction certificate;
    no physical-PC successor is expanded into guessed call contexts. A
    failed budget or local check leaves the old physical graph available. -/
def build (ranges : MemoryRangeFlow.Plan) (budget : Nat := 1000000) :
    Option (Plan ranges) := Id.run do
  let body := ranges.body
  let entries := ranges.states.toList
  let keys := (entries.map Prod.fst).toArray
  let mut processed := keys.size
  if processed > budget then return none
  let mut indices : Std.HashMap Key Nat := {}
  for (k,index) in keys.toList.zipIdx do indices := indices.insert k index
  let mut parents := Array.replicate keys.size ([] : List Nat)
  for ((k,state),index) in entries.zipIdx do
    for destination in outgoing body (k.1,state) do
      processed := processed+2
      if processed > budget then return none
      let some target := indices[key body destination]? | return none
      if !(parents[target]?.getD []).contains index then
        parents := parents.modify target (index :: ·)
  let data : Data := ⟨keys,indices,parents,processed+keys.size⟩
  if data.processed > budget then return none
  if checked : validates ranges data then return some ⟨data,checked⟩
  else return none

end Decompiler.MemoryPresentation.ResidualControl
