import Regression.MemorySSA
import Decompiler.Memory.BufferFlow
import Decompiler.Memory.BufferFacts

namespace Regression.MemoryBuffers
open Decompiler EvmSemantics EVM

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private inductive Item where
  | op (byte : UInt8)
  | push (value : Nat)
  | target (name : String)
  | label (name : String)
  | site (name : String) (byte : UInt8)

private structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

private def assemble (items : List Item) : Fixture := Id.run do
  let mut sites : Std.HashMap String Nat := {}
  let mut pc := 0
  for item in items do
    match item with
    | .label name | .site name _ => sites := sites.insert name pc
    | _ => pure ()
    pc := pc + match item with | .push _ | .target _ => 3 | _ => 1
  let push (n : Nat) : List UInt8 := [0x61,UInt8.ofNat (n/256),UInt8.ofNat n]
  let bytes := items.flatMap fun item => match item with
    | .op byte | .site _ byte => [byte]
    | .push n => push n
    | .target name => push (sites.getD name 0)
    | .label _ => [0x5b]
  return ⟨⟨bytes.toArray⟩,sites⟩

private structure Config where
  padding : Nat := 0
  source : Nat := 128
  destination : Nat := 512
  initial : Nat := 0
  stride : Nat := 32
  mask : Nat := 31
  externalEntry : Bool := false
  bodyEntry : Bool := false
  interveningWrite : Bool := false
  changingBase : Bool := false
  changingLength : Bool := false
  wrongGuard : Bool := false
  reversedGuard : Bool := false

/-- A relocatable, calldata-length word-copy fixture. It has no selector or
    storage layout in common with WETH. The source words differ so accidentally
    using the first iteration instead of the last is observable. -/
private def copying (c : Config := {}) : Fixture := assemble <|
  (List.replicate c.padding [.push 0,.op 0x50]).flatten ++
  (if c.externalEntry || c.bodyEntry then
    [.op 0x34,.target (if c.bodyEntry then "copyEntry" else "exit"),.op 0x57] else []) ++
  [.push 42,.push c.source,.op 0x52,
   .push 43,.push (c.source+32),.op 0x52,
   .push 44,.push (c.source+64),.op 0x52,
   .push 0,.op 0x35,.push c.destination,.push c.source,.push c.initial,
   .label "loop",.op 0x83,.op 0x81,.op 0x10,.op 0x15,.target "exit",.op 0x57] ++
  (if c.bodyEntry then [.label "copyEntry"] else []) ++
  [.op 0x80,.op 0x82,.op 0x01,.site "copyRead" 0x51] ++
  (if c.changingBase then [.op 0x81,.op 0x80,.push 2,.op 0x02,.op 0x01]
   else [.op 0x81,.op 0x84,.op 0x01]) ++
  [.site "copyWrite" 0x52,
   .push c.stride,.op 0x81,.op 0x01,.op 0x90,.op 0x50] ++
  (if c.changingLength then [.op 0x92,.push 1,.op 0x01,.op 0x92] else []) ++
  [.target "loop",.op 0x56,
   .label "exit"] ++
  -- For changingBase the tail repeats the SAME syntax 2*i, but i now has
  -- its exit value. Syntactic equality alone would forward the wrong word.
  (if c.changingBase then [.op 0x90,.op 0x50,.op 0x90,.op 0x50,.push 2,.op 0x02]
   else [.op 0x50,.op 0x50]) ++
  [.op 0x90,.op 0x80,.op 0x82,.op 0x01,.op 0x90] ++
  (if c.interveningWrite then [.push 9,.push 0,.op 0x52] else []) ++
  [.push c.mask,.op 0x16,.op (if c.wrongGuard then 0x82 else 0x80)] ++
  (if c.reversedGuard then [] else [.op 0x15]) ++
  [.target "end",.op 0x57,
   .op 0x80,.op 0x82,.op 0x03,.op 0x80,.site "tailRead" 0x51,
   .label "end",.op 0x00]

private def buffers (p : Program) : MemoryBuffer.Plan :=
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  MemoryBuffer.analyze p.layout p.source p.sourceSSA ranges

private def genericCopies (entry : Invocation) : IO Unit := do
  for config in [({} : Config),{padding := 7,source := 192,destination := 544},
      {destination := 160}] do
    let f := copying config
    let p := decompile fullTrace f.code
    let plan := buffers p
    let loop := f.sites.getD "loop" 0
    let write := f.sites.getD "copyWrite" 0
    let load := f.sites.getD "tailRead" 0
    check (plan.captures[write]? == some loop && plan.loads[load]? == some loop)
      "generic/relocated/overlapping word copy did not recover the last word"
    for length in [0,1,4,31,32,33,65,96] do
      let input := {entry with environment := {entry.environment with calldata := IR.be32 (UInt256.ofNat length)}}
      let captured ← IO.mkRef (none : Option UInt256)
      let visited ← IO.mkRef false
      let _ ← Regression.MemorySSA.execute p input 2048 fun activation => do
        let state := activation.observe
        if state.pc.toNat == write then captured.set state.stack[1]?
        if state.pc.toNat == load then
          visited.set true
          let some value ← captured.get | throw (IO.userError "tail used an uninitialized capture")
          let some address := state.stack[0]? | throw (IO.userError "missing tail address")
          check (MachineState.readWord state.memory address.toNat == value)
            "last-word capture disagrees with the actual EVM memory bytes"
      check ((← visited.get) == (length%32 != 0))
        "zero/aligned copy unexpectedly executed the guarded tail load"

private def refuseChangedShapes (entry : Invocation) : IO Unit := do
  for config in [({initial := 1} : Config),{stride := 16},{mask := 15},
      {externalEntry := true},{bodyEntry := true},{interveningWrite := true},
      {changingBase := true},{changingLength := true},{wrongGuard := true},{reversedGuard := true}] do
    let f := copying config
    let plan := buffers (decompile fullTrace f.code)
    check (plan.loads.isEmpty && plan.captures.isEmpty)
      "an invalid initializer, stride, guard, entry, write, length or base acquired a capture"
  -- This rejected shape is a concrete counterexample to treating an address
  -- expression containing the induction variable as an invariant buffer base.
  let changing := copying {changingBase := true}
  let changed := decompile fullTrace changing.code
  let input := {entry with environment := {entry.environment with calldata := IR.be32 65}}
  let last ← IO.mkRef (none : Option UInt256)
  let differs ← IO.mkRef false
  let _ ← Regression.MemorySSA.execute changed input 2048 fun activation => do
    let state := activation.observe
    if state.pc.toNat == changing.sites.getD "copyWrite" 0 then last.set state.stack[1]?
    if state.pc.toNat == changing.sites.getD "tailRead" 0 then
      if let some word ← last.get then
        if let some address := state.stack[0]? then
          differs.set (MachineState.readWord state.memory address.toNat != word)
  check (← differs.get) "changing-base counterexample no longer distinguishes the exit address"
  let f := copying
  let p := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  let altered := f.code.set! 1 1
  check ((MemoryBuffer.analyze p.layout altered p.sourceSSA ranges).loads.isEmpty)
    "a stale source range certificate acquired a buffer rewrite"
  check ((MemoryBuffer.analyze (.ops #[]) p.source p.sourceSSA ranges).loads.isEmpty)
    "an unrelated source layout acquired a buffer rewrite"
  let forged := p.sourceSSA.modify 0 fun line => {line with inputs := [.word 999]}
  check ((MemoryBuffer.analyze p.layout p.source forged ranges).loads.isEmpty)
    "a forged SSA input was trusted merely because its byte encoding matched"
  check ((MemoryBuffer.analyze p.layout p.source p.sourceSSA none).loads.isEmpty)
    "buffer recovery accepted missing CFG coverage"

private def wethCopies : IO Unit := do
  let p := decompile fullTrace (Hex.hexToBytes
    (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString)
  let plan := buffers p
  check (plan.loads[292]? == some 241 && plan.loads[845]? == some 794 &&
      plan.captures[257]? == some 241 && plan.captures[810]? == some 794)
    "WETH name/symbol tail words were not linked to their copy loops"
  check (plan.loads.size == 2 && plan.captures.size == 2)
    "WETH recovery made an unexpected additional buffer claim"

def run (entry : Invocation) : IO Unit := do
  genericCopies entry
  refuseChangedShapes entry
  wethCopies

end Regression.MemoryBuffers
