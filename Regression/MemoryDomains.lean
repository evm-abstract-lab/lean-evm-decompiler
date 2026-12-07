import Regression.MemorySSA

namespace Regression.MemoryDomains
open Decompiler EvmSemantics EVM IR

private def check (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

structure Profile where
  boundWords : Nat := 0
  fixed : Nat := 0
  local_ : Nat := 0
  zero : Nat := 0
  writer : Nat := 0
  pieces : Nat := 0
  inputWords : Nat := 0
  lanes : Nat := 0
  literal : Nat := 0
  slice : Nat := 0
  slicePCs : List Nat := []
  hashes : List Nat := []
  restored : Nat := 0
  messages : List Nat := []
  deriving Repr

private def tally (p : Profile) : WordSource → Profile
  | .fixed => {p with fixed := p.fixed+1}
  | .local => {p with local_ := p.local_+1}
  | .zero => {p with zero := p.zero+1}
  | .writer => {p with writer := p.writer+1}
  | .pieces => {p with pieces := p.pieces+1}
  | .input => {p with inputWords := p.inputWords+1}
  | .lanes => {p with lanes := p.lanes+1}
  | .literal => {p with literal := p.literal+1}
  | .slice => {p with slice := p.slice+1}

/-- Count the resolver chosen at successfully executed root-frame checkpoints.
    The differential check also follows the callee and the exceptional paths. -/
private def profile (p : Program) (input : Invocation) (fuel := 5000) : IO (Activation × Profile) := do
  let some machine := prepare p | throw (IO.userError "profile program rejected")
  let mut a := machine.start input
  let mut ref := input.start p.source
  let mut counts : Profile := {}
  for _ in [:fuel] do
    let observed := a.observe
    check (observed.pc == ref.pc && observed.halt == ref.halt && observed.stack == ref.stack &&
      observed.gasAvailable == ref.gasAvailable && observed.memory == ref.memory &&
      observed.activeWords == ref.activeWords && observed.hReturn == ref.hReturn &&
      observed.returnData == ref.returnData && observed.callStack.length == ref.callStack.length)
      s!"divergent memory checkpoint {a.pc}"
    if a.done then return (a,counts)
    let next := a.step
    if a.resume?.isSome then counts := {counts with restored := counts.restored+1}
    if a.halt == .Running && next.halt == .Running && a.callers.isEmpty then
      let op := a.active.atPC a.pc
      let args := a.values.read (op.specialize a.values.names).inputs
      let use := a.mode.useAt a.pc.toNat
      match op.action,args with
      | .state .memoryLoad,p :: _ =>
        if a.evidence.any (·.next.word.isSome) then
          counts := {counts with boundWords := counts.boundWords+1}
        else
          let resolved := a.memory.resolve p.toNat use (a.mode.hintAt a.pc.toNat)
          counts := tally counts resolved.source
          if resolved.source == .slice then
            counts := {counts with slicePCs := a.pc.toNat :: counts.slicePCs}
      | .hash,off :: n :: _ =>
        let assembled := !use.pieces.isEmpty && (a.memory.heap.firstRecipe off.toNat n.toNat (use.pieces :: use.alternatives)).isSome
        let word (p : Nat) (sites : List Nat) := (Memory.findWord p sites a.memory.heap.writes).isSome
        if a.evidence.any (·.next.words.isSome) || assembled || (!use.first.isEmpty && word off.toNat use.first &&
            (n == 32 || (n == 64 && word (off.toNat+32) use.second))) then
          counts := {counts with hashes := a.pc.toNat :: counts.hashes}
      | .system op,_ =>
        let input := match op with
          | .CALL | .CALLCODE => some 3 | .DELEGATECALL | .STATICCALL => some 2
          | .CREATE | .CREATE2 => some 1 | _ => none
        if let some i := input then
          if let some off := args[i]? then
            if let some size := args[i+1]? then
              if !next.callers.isEmpty && !use.pieces.isEmpty &&
                  (a.memory.heap.firstRecipe off.toNat size.toNat (use.pieces :: use.alternatives)).isSome then
                counts := {counts with messages := a.pc.toNat :: counts.messages}
      | _,_ => pure ()
    a := next
    ref := Osaka.next ref
  throw (IO.userError "memory profile exhausted the fixture fuel")

private def bytes := Hex.hexToBytes
private def compile (hex : String) := decompile fullTrace (bytes hex)

private def direct (entry : Invocation) : IO Unit := do
  let base : MemoryRegisters := ⟨{},[],#[]⟩
  let a := base.store 0 42 1
  let b := a.store 0 42 2
  check (b.heap.writes.length == 1 && (b.heap.writes.head?.map (·.site)) == some 1) "redundant store persisted"
  let z := base.store 1024 0 1
  check (z.bytes.size == 1056 && (z.resolve 32 {} {}).source == .zero) "lost physical extent or zero hole"
  let packed := a.define 31 (.byte 0xaa) 2
  let mixed := packed.resolve 0 {} {}
  check (mixed.source == .lanes && mixed.value == 0xaa) "partial overlap did not reconstruct a scalar word"
  let pieces : List BytePiece := [⟨1,0,31,true⟩,⟨2,0,1,false⟩]
  check (packed.heap.assembleParts 0 32 pieces == some (be32 0xaa) &&
    (packed.heap.assembleParts 0 32 [⟨1,0,32,true⟩]).isNone &&
    packed.heap.firstRecipe 0 32 [[⟨1,0,32,true⟩],pieces] == some (be32 0xaa)) "a stale packed recipe skipped a byte overwrite"
  let d := packed.store 0 7 3
  check (d.heap.writes.length == 1 && (d.resolve 0 {} {}).value == 7) "fully shadowed fragments survived"
  let hints : MemoryHint := ⟨[0],[],[17]⟩
  let cached := packed.remember 0 (packed.resolve 0 {} hints) hints
  check ((cached.resolve 0 {} hints).source == .fixed && (cached.resolve 512 {} ⟨[512],[],[]⟩).value == 0)
    "an indexed-register collision reused the wrong value"
  let badCode := compile "602a5f5260aa601f535f5100"
  let readPC := 10
  let offers := (Array.replicate badCode.source.size ({} : MemoryUse)).set! readPC
    {first := [3],pieces := [⟨3,0,32,true⟩],alternatives := [[⟨8,0,32,false⟩]]}
  let wrong := (Array.replicate badCode.source.size ({} : MemoryHint)).set! readPC ⟨[512],[0],[7]⟩
  let checked ← Regression.MemorySSA.execute {badCode with memoryMode := .regions offers wrong} entry
  check (checked.values.observe == [170]) "false numeric, extent and byte-origin candidates changed a word"
  let mut spill := base
  let mut reference := ByteArray.empty
  for i in [:70] do
    let v := UInt256.ofNat (i+3)
    spill := spill.store (32*i+1) v i
    reference := MachineState.writeBytes reference (be32 v) (32*i+1)
  check (spill.bytes == reference && spill.heap.writes.length ≤ 32) "memory version compaction lost bytes"
  for (hex,expected) in [("63010203045f526003601c601d5e6004601cf3","01010203"),
      ("63010203045f526003601d601c5e6004601cf3","02030404"),
      ("5f357fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5f5e595f5260205ff3",
        String.ofList (List.replicate 64 '0'))] do
    let fin ← Regression.MemorySSA.execute (compile hex) entry
    check (fin.halt == .Returned && fin.world.hReturn == bytes expected) "overlapping or zero-length MCOPY"
  let target : AccountAddress := 0x4321
  let account := {Account.empty with code := bytes "01ab"}
  let input := {entry with accounts := entry.accounts.set target account}
  let out ← Regression.MemorySSA.execute (compile "60035f5f6143213c60035ff3") input
  check (out.halt == .Returned && out.world.hReturn == bytes "01ab00") "EXTCODECOPY padding or address"
  let bad ← Regression.MemorySSA.execute (compile "5f60015f3e00") entry
  check (bad.halt == .Exception .InvalidMemoryAccess) "zero-sized RETURNDATACOPY ignored its invalid source"

private def creation (entry : Invocation) : IO Unit := do
  for (salt,opcode) in [("","f0"),("6042","f5")] do
    let p := compile ("6760005f5360015ff35f52" ++ salt ++ "600860185f" ++ opcode ++ "00")
    let (a,stats) ← profile p entry
    let addr := a.values.observe.head?.getD 0
    check (addr != 0 && (a.world.accountMap (AccountAddress.ofUInt256 addr)).code == bytes "00" &&
      stats.restored == 1 && !stats.messages.isEmpty) "CREATE initcode, address, deposit or memory continuation"

private def shortReturn (entry : Invocation) : IO Unit := do
  let parent := compile "61aaaa5f5261bbbb6020525f5150602051506004601f5f5f5f61432161fffff1506020515f5100"
  for stop in ["f3","fd"] do
    let child := {Account.empty with code := bytes ("607f5f5360015f" ++ stop)}
    let (fin,stats) ← profile parent {entry with accounts := entry.accounts.set 0x4321 child}
    check (fin.values.observe == [0xaa7f,0xbbbb] && stats.restored == 1 && stats.boundWords == 3)
      "short call output crossed its actual write prefix or lost the disjoint register"

def run (entry : Invocation) : IO Unit := do
  direct entry
  shortReturn entry
  creation entry
  let fixture (name : String) : IO Program := do
    return compile (← IO.FS.readFile ("Tests/Fixtures/" ++ name ++ ".hex")).trimAscii.toString
  let weth ← fixture "weth9"
  let approve := bytes "095ea7b3" ++ be32 0x81 ++ be32 7
  let (w,wp) ← profile weth {entry with environment := {entry.environment with calldata := approve}}
  check (w.halt == .Returned && w.world.hReturn == be32 1 && wp.hashes.contains 1469) "WETH9 approve preimage"
  IO.println s!"WETH9 approve memory: {repr wp}"
  let router ← fixture "router02"
  let stats := memoryCounts router
  check (router.memoryReport.any (fun r => r.status == .complete && r.summaryHits > 0) &&
    stats.directLoadSites == 64 && stats.directByteSites == 130) "Router02 memory coverage or precision regressed"
  let first := (router.memoryMode.useAt 16682).pieces.map (·.size)
  let second := (router.memoryMode.useAt 16808).pieces.map (·.size)
  check (first == [20,20] && second == [1,20,32,32]) "Router02 packed CREATE2 preimages"
  let factory := bytes "5c69bee701ef814a2b6a3edd4b1652cb9cc5aa6f"
  let initHash := bytes "96e8ac4277198ff8b6f785478aa9a39f403cb768dd02cbee326c3e7da348845f"
  let salt := keccak256 ((be32 0x1001).extract 12 32 ++ (be32 0x1002).extract 12 32)
  let pair := AccountAddress.ofUInt256 (keccak256 (bytes "ff" ++ factory ++ be32 salt ++ initHash))
  let reserves := {Account.empty with code := bytes "60645f5260c86020525f60405260605ff3"}
  let data := bytes "d06ca61f" ++ be32 10 ++ be32 64 ++ be32 2 ++ be32 0x1001 ++ be32 0x1002
  let (r,rp) ← profile router {entry with
    accounts := entry.accounts.set pair reserves
    environment := {entry.environment with calldata := data}}
  check (r.halt == .Returned && r.world.hReturn == be32 32 ++ be32 2 ++ be32 10 ++ be32 18 &&
    rp.hashes.contains 16682 && rp.hashes.contains 16808 && rp.messages.contains 21331 && rp.slice == 0) s!"Router02 amounts or preimage: {repr r.halt} {repr rp}"
  IO.println s!"Router02 getAmountsOut memory: {repr rp}"

end Regression.MemoryDomains
