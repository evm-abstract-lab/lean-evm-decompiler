import Decompiler.IR.ValueTransfer

namespace Decompiler.IR.Flow
open EvmSemantics

structure StoreUses where
  word : Option Nat := none
  bytes : List (Option Nat) := []
  deriving Inhabited

/-- Within a physical SSA block every instruction has one entry. A certified
    fixed store supplies its RHS directly until a possible overlapping write.
    Keep genuine cross-edge parameters in the general memory SSA. -/
def storeUses (b : Body) (ruleAt : Nat → Rule) : Array StoreUses := Id.run do
  let mut table := Array.replicate b.statements.size ({} : StoreUses)
  let mut active : List (Nat × Nat) := []
  let mut pc := 0
  for op in decode b.image.source.toList do
    if pc ≥ table.size then break
    if op.opcode == 0x5b then active := []
    let rule := ruleAt pc
    let source := fun operand (address : Option Nat) => match operand with
      | Operand.argument offset => active.lookup offset
      | .input _ => address.bind (fun off => active.lookup off)
      | _ => none
    let word := rule.word.bind (source · rule.offset)
    let bytes := (rule.bytes.getD []).zipIdx.map fun (op,k) => source op (rule.offset.map (·+32*k))
    if word.isSome || bytes.any Option.isSome then
      table := table.set! pc ⟨word,if bytes.any Option.isSome then bytes else []⟩
    match (b.atPC (UInt256.ofNat pc)).action with
    | .state .memoryStore =>
      if let some p := rule.offset then
        active := ((p,pc) :: active.filter (fun (q,_) => q+32 ≤ p || p+32 ≤ q)).take 32
      else active := []
    | .state .memoryByte | .state .memoryCopy | .environment .CALLDATACOPY | .environment .CODECOPY
    | .environment .EXTCODECOPY | .environment .RETURNDATACOPY => active := []
    | .system _ => active := (rule.call.map fun w => active.filter (fun (p,_) => w.output.disjoint p 32)).getD []
    | _ => pure ()
    if SSA.boundaryAfter op then active := []
    pc := pc+op.size
  return table

/-- Check the source identity as well as availability of the word. A local
    operand may always be omitted in favor of an ordinary block parameter. -/
def validStoreUses (b : Body) (rows : Array Rule) : Bool :=
  let sources := storeUses b (fun pc => rows[pc]?.getD {})
  rows.toList.zipIdx.all fun (r,pc) =>
    let found := sources[pc]?.getD {}
    (r.wordSource.isNone || r.wordSource == found.word) &&
      (r.byteSources.isEmpty || r.byteSources == found.bytes)

end Decompiler.IR.Flow
