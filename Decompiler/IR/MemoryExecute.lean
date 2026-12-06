import Decompiler.IR.MemoryRegisters
import Decompiler.IR.MemoryOp

namespace Decompiler.IR
open EvmSemantics EVM

def MemoryCommand.virtual (cmd : MemoryCommand) (meter : Meter) (w : World) (m : MemoryRegisters) (pc : Nat) (use : MemoryUse) (hint : MemoryHint) :
    Update × MemoryRegisters :=
  let paid := meter.install w .empty
  match cmd with
  | .bind v => (.advance paid (some v),m)
  | .shuffle => (.parallel paid,m)
  | .enter pc => (.enter paid (UInt256.ofNat pc),m)
  | .load p =>
    let binding := m.resolve p use hint
    (.advance paid (some binding.value),m.remember p binding hint)
  | .store p v => (.advance paid none,m.store p v pc)
  | .hash p n => (.advance paid (some (keccak256 (m.heap.slice p n use))),m)
  | .world value result => (.advance value result,m)
  | .external a p f => (.advance {paid with substate := w.substate.addAccessedAccount a} none,m.define p f pc)
  | .assign p f => (.advance paid none,m.define p f pc)
  | .copy dst src n => (.advance paid none,m.define dst (.buffer (m.heap.range src n)) pc)
  | .finish kind p n => (.halt {paid with hReturn := m.heap.slice p n use} kind false,m)
  | .stop => (.halt {paid with hReturn := .empty} .Success true,m)
  | .log p n fields =>
    let entry : LogEntry := ⟨w.executionEnv.address,fields,m.heap.slice p n use⟩
    (.advance {paid with substate := w.substate.appendLog entry} none,m)

end Decompiler.IR
