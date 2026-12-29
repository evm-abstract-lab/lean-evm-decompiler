import DecompilerBase.Osaka
import EvmSemantics.Data.Hex
import EthLib.Execution.Evm.Call.MessageCall
import EthLib.Execution.Evm.Interpreter

/-!
Generate the local demonstration data. Both charged memories have one word.
The caller starts with 40 gas and two retained stack words. This driver checks
the transfer of the computed observations to a CSV file for the viewer.
The general correspondence is proved separately in EthLibExit.lean.
-/
namespace Examples
open EvmSemantics EvmSemantics.EVM
open EthLib.Execution.Evm
open EthLib.Base (U256)

def top (depth p n : Nat) : Stack :=
  let a := BitVec.ofNat 256 p
  let b := BitVec.ofNat 256 n
  if depth == 0 then .empty
  else if depth == 1 then ⟨[a], show 1 ≤ STACK_LIMIT by decide⟩
  else ⟨[a,b], show 2 ≤ STACK_LIMIT by decide⟩

private def bytes (m : ByteArray) : String := Hex.bytesToHex m

def row (undo : Bool) (p n size depth g : Nat) : IO Unit := do
  let args := top depth p n
  let offset := if size == 0 then 2 ^ 256 - 1 else 2
  let code : ByteArray := ⟨#[if undo then 0xfd else 0xf3]⟩
  let inside := ByteArray.mk (Array.replicate 28 0 ++ #[0xf1,0x12,0x34,0xab])
  let outside := ByteArray.mk (#[0xaa,0xbb,0xcc,0xdd,0xee,0xff,0x99,0x88] ++ Array.replicate 24 0)
  let f : Frame := { (default : Frame) with
    pc := 1, gasAvailable := 40, stack := [17,33], activeWords := 1, memory := outside,
    createAddr := none, retOffset := offset, retSize := size }
  let s : State := { (default : State) with
    executionEnv := { (default : ExecutionEnv) with
      address := 90, codeAddr := 90, code, depth := 1, fork := .Osaka, precompileConfig := {} }
    gasAvailable := g, halt := .Running, pc := 0, activeWords := 1, memory := inside,
    stack := args.val.map (fun x => UInt256.ofNat x.toNat), callStack := [f] }
  let a := EthLib.Base.Address.ofNat 90
  let msg : Message .fusaka := {
    blockEnv := {
      chainId := 1, coinbase := default, number := 0, gasLimit := 30000000,
      timestamp := 0, difficulty := 0, blockHashes := [], baseFeePerGas := fun _ => 0,
      prevRandao := fun _ => default, excessBlobGas := fun _ => 0,
      parentBeaconBlockRoot := fun _ => default, slotNumber := fun _ => 0 }
    txEnv := { origin := default, gasPrice := 0, blobVersionedHashes := fun _ => [] }
    caller := default, target := some a, currentTarget := a, value := 0, calldata := .empty,
    codeAddress := some a, code, depth := 1, gas := g,
    shouldTransferValue := false, isStatic := false, disablePrecompiles := false }
  let snapshot : EthLib.Execution.State.TransactionState :=
    .ofBlock ⟨⟨∅, ∅, ∅⟩, ∅, ∅, ∅, ∅⟩
  let base := startFrame {msg with depth := 0, gas := 40} snapshot .empty (40 : Nat)
  let caller := {base with stack := ⟨[17,33],by decide⟩, memory := outside}
  let start := startFrame msg caller.state caller.substate.child g
  let e := {start with stack := args, memory := inside}
  let runner : MessageRunner .fusaka Nat g := fun c m _ =>
    processMessage .fusaka m c.state c.substate.child m.gas (Nat.le_refl _)
  let .ok child := runFrame (step .fusaka) (step_decreases .fusaka) g runner e (Nat.le_refl g)
    | throw (IO.userError "Unexpected nested frame error")
  let .ok b := resumeCall .fusaka caller 0 (BitVec.ofNat 256 offset) (BitVec.ofNat 256 size)
      (rollbackOnError caller.state child) | throw (IO.userError "Could not resume EthLib parent")
  let c := Decompiler.Osaka.next s
  let a := Decompiler.Osaka.next c
  let outcome ← match c.halt, child.error with
    | .Returned, none => pure "return"
    | .Reverted, some .revert => pure "revert"
    | .Exception .StackUnderflow, some .stackUnderflow => pure "short"
    | .Exception .OutOfGas, some .outOfGas => pure "oog"
    | _, _ => throw (IO.userError "Mismatched child outcomes")
  unless a.stack.map UInt256.toNat == b.stack.val.map (·.toNat) &&
      a.gasAvailable == b.gas && a.pc.toNat == b.pc && a.returnData == b.returnData &&
      a.activeWords.toNat * 32 == b.memory.size && a.memory == b.memory do
    throw (IO.userError "Mismatched parents")
  let opcode := if undo then "fd" else "f3"
  let inner := if p > 1000 then "max" else toString p
  let flag := (a.stack.headD 2).toNat
  let flagEth := (b.stack.val.headD 2).toNat
  IO.println <| String.intercalate "," [
    opcode, inner, toString n, toString size, toString depth, toString g, outcome,
    toString c.gasAvailable, toString child.gas, toString a.gasAvailable, toString b.gas,
    toString flag, toString flagEth, bytes a.returnData, bytes b.returnData,
    bytes (a.memory.extract 0 8), bytes (b.memory.extract 0 8), toString a.pc.toNat,
    toString b.pc, toString a.activeWords.toNat, toString b.memory.size]

end Examples

def main : IO Unit := do
  IO.println "op,p,n,size,depth,gas,outcome,childA,childB,parentA,parentB,flagA,flagB,outputA,outputB,memoryA,memoryB,pcA,pcB,wordsA,lengthB"
  for undo in [false,true] do
    for (p,n) in [(31,3),(29,3),(64,4),(2^256-1,0)] do
      for size in [0,1,2,3,5] do
        for depth in [0:3] do
          for g in [0:11] do
            Examples.row undo p n size depth g
