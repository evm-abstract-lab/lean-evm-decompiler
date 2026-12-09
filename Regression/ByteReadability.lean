import Regression.ByteLoops
import Decompiler.Memory.ByteQuery
import Decompiler.Memory.ByteQueryFacts
import Decompiler.Memory.ByteWordQueryFacts
import Decompiler.Memory.ByteScalarFacts
import Decompiler.Reading.ByteText

namespace Regression.ByteReadability

open Decompiler EvmSemantics EVM MemoryBytes

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def sample (seed size : Nat) : ByteArray :=
  ⟨(List.range size).map (fun i => UInt8.ofNat (seed+17*i)) |>.toArray⟩

private def environment (x y : Nat := 0) : MemoryBytes.Environment := {
  words := fun ref => match ref with
    | .word 1 => UInt256.ofNat x
    | .word 2 => UInt256.ofNat y
    | _ => 0
  sources := fun _ _ => .empty
  saved := fun site => sample (11*site) 96
  storage := fun _ _ => 0 }

private structure Write where
  start : Nat
  data : ByteArray
  words : Bool := false

/-- Independent, finite last-write oracle. Only word starts wrap; a word's
    following bytes use ordinary natural addresses, including above 2^256.
    Queries inspect a few bytes and never allocate at an enormous address. -/
private def writtenAt (write : Write) (address : Nat) : Option UInt8 := do
  if write.words then
    let k ← (List.range (write.data.size/32)).reverse.find? fun k =>
      let start := (write.start+32*k)%UInt256.size
      start ≤ address && address < start+32
    return write.data[32*k+address-(write.start+32*k)%UInt256.size]?.getD 0
  else
    guard (write.start ≤ address && address < write.start+write.data.size)
    return write.data[address-write.start]?.getD 0

private def oracle (writes : List Write) (address : Nat) : UInt8 :=
  ((writes.filterMap (writtenAt · address)).head?).getD 0

private def query (image : ByteImage.Image) (start size : Expr) : IO Value := do
  let some value := ByteImage.resolvePruned image start size |
    throw (IO.userError "bounded byte readability query was refused")
  return value

private def agrees (value : Value) (env : MemoryBytes.Environment)
    (start size : Nat) (writes : List Write) : IO Unit := do
  let some result := value.eval env | throw (IO.userError "valid pruned query failed to evaluate")
  check (result.size == size) "pruned query changed the requested byte length"
  for i in List.range size do
    check (result.at i == oracle writes (start+i))
      s!"query-directed history reduction changed byte {i} at address {start}"

private def windowQueries : IO Unit := do
  let env := environment
  let a := (env.saved 1).extract 0 64
  let b := (env.saved 2).extract 0 32
  let first : ByteImage.Image := ⟨.imageWrite .empty (numeral 0) false (.saved 1 (numeral 64))⟩
  let disjoint : ByteImage.Image :=
    ⟨.imageWrite first.value (numeral 256) false (.saved 2 (numeral 32))⟩
  let value ← query disjoint (numeral 0) (numeral 32)
  check (value.savedSites.contains 1 && !value.savedSites.contains 2)
    "a proved-disjoint producer still expands inside an unrelated byte query"
  agrees value env 0 32 [⟨256,b,false⟩,⟨0,a,false⟩]
  let covered : ByteImage.Image :=
    ⟨.imageWrite first.value (numeral 0) false (.saved 2 (numeral 32))⟩
  let value ← query covered (numeral 7) (numeral 17)
  check (!value.savedSites.contains 1 && value.savedSites.contains 2)
    "a fully covered query retained obsolete content history"
  agrees value env 7 17 [⟨0,b,false⟩,⟨0,a,false⟩]
  let partial_ : ByteImage.Image :=
    ⟨.imageWrite first.value (numeral 16) false (.saved 2 (numeral 32))⟩
  let value ← query partial_ (numeral 0) (numeral 64)
  check (value.savedSites.contains 1 && value.savedSites.contains 2)
    "partial coverage discarded a still-observed old prefix or suffix"
  agrees value env 0 64 [⟨16,b,false⟩,⟨0,a,false⟩]
  let base := Expr.binary 0x16 (.ref (.word 1)) (numeral 255)
  let nearby : ByteImage.Image := ⟨.imageWrite
    (.imageWrite .empty base false (.saved 1 (numeral 32)))
    (add base (numeral 64)) false (.saved 2 (numeral 32))⟩
  let value ← query nearby base (numeral 32)
  check (!value.savedSites.contains 2)
    "shared symbolic-base disjointness did not reduce a byte query"
  for x in [0,1,63,255,256] do
    agrees value (environment x) (x%256) 32
      [⟨x%256+64,b,false⟩,⟨x%256,a.extract 0 32,false⟩]
  let unknown : ByteImage.Image := ⟨.imageWrite
    (.imageWrite .empty base false (.saved 1 (numeral 32)))
    (.ref (.word 2)) false (.saved 2 (numeral 32))⟩
  let value ← query unknown base (numeral 32)
  check (value.savedSites.contains 1 && value.savedSites.contains 2)
    "an uncertain alias was pruned as if its window were disjoint"
  for (x,y) in [(0,0),(31,30),(31,32),(255,271),(256,512)] do
    agrees value (environment x y) (x%256) 32
      [⟨y,b,false⟩,⟨x%256,a.extract 0 32,false⟩]
  let linear : ByteImage.Image :=
    ⟨.imageWrite first.value (numeral 128) true (.saved 2 (numeral 64))⟩
  let value ← query linear (numeral 0) (numeral 16)
  check (!value.savedSites.contains 2) "a nonwrapping word run was not pruned when disjoint"
  agrees value env 0 16 [⟨128,(env.saved 2).extract 0 64,true⟩,⟨0,a,false⟩]
  let wrapped : ByteImage.Image :=
    ⟨.imageWrite first.value (numeral (UInt256.size-16)) true (.saved 2 (numeral 64))⟩
  for (start,size) in [(0,64),(16,32),(UInt256.size-16,32),(UInt256.size-1,32)] do
    let value ← query wrapped (numeral start) (numeral size)
    check (value.savedSites.contains 2) "a wrapping word run was mistaken for a far-away disjoint write"
    agrees value env start size [⟨UInt256.size-16,(env.saved 2).extract 0 64,true⟩,⟨0,a,false⟩]

private def failedAndLazyQueries : IO Unit := do
  let invalidSource := Value.source .returndata 7 (numeral 1) (numeral 1)
  let invalidScalar := Expr.unary 0xff (numeral 0)
  let invalidImages : List Value := [
    .imageWrite .empty (numeral 512) false invalidSource,
    .imageWrite .empty invalidScalar false (.word (numeral 42)),
    .imageWrite .empty (numeral 512) true (.saved 7 (numeral 33))]
  for image in invalidImages do
    let disjoint ← query ⟨image⟩ (numeral 1) (numeral 1)
    check ((disjoint.eval environment).isNone)
      "pruning an unrelated producer incorrectly removed failed evaluation"
    let covered ← query ⟨.imageWrite image (numeral 0) false (.word (numeral 7))⟩
      (numeral 1) (numeral 1)
    check ((covered.eval environment).isNone)
      "covering old bytes incorrectly removed a failed producer evaluation"
  let good := Value.imageWrite .empty (numeral 0) false (.word (numeral 42))
  let bad := Value.imageWrite .empty (numeral 512) false invalidSource
  let value ← query ⟨.select (.ref (.word 1)) good bad⟩ (numeral 0) (numeral 32)
  check (((value.eval (environment 1)).map (·.toBytes)) == some (IR.be32 42) &&
    (value.eval (environment 0)).isNone)
    "a lazy byte selection evaluated the unselected failing source or hid a selected failure"

private inductive Item where
  | op (byte : UInt8)
  | push (value : Nat)
  | target (name : String)
  | label (name : String)
  | site (name : String) (byte : UInt8)

private structure Fixture where
  code : ByteArray
  sites : Std.HashMap String Nat

private def push (n : Nat) : List UInt8 :=
  let width := max 1 (n.log2/8+1)
  UInt8.ofNat (0x5f+width) :: (List.range width).map (fun i => UInt8.ofNat (n/256^(width-1-i)))

private def assemble (items : List Item) (leadingBytes : ByteArray := .empty) : Fixture := Id.run do
  let mut sites := {}
  let mut pc := leadingBytes.size
  for item in items do
    match item with
    | .label name | .site name _ => sites := sites.insert name pc
    | _ => pure ()
    pc := pc + match item with | .push n => (push n).length | .target _ => 3 | _ => 1
  let bytes := items.flatMap fun item => match item with
    | .op byte | .site _ byte => [byte]
    | .push n => push n
    | .target name => let n := sites.getD name 0; [0x61,UInt8.ofNat (n/256),UInt8.ofNat n]
    | .label _ => [0x5b]
  return ⟨leadingBytes ++ ⟨bytes.toArray⟩,sites⟩

private def planned (f : Fixture) : Program × FlowPlan :=
  let p := decompile fullTrace f.code
  let (ranges,_) := MemoryRangeFlow.analyze p.executable
  (p,MemoryBytes.analyze p.layout p.source p.sourceSSA ranges)

private def lineWidths (text : String) : IO Unit := do
  for (line,index) in (text.splitOn "\n").zipIdx do
    let trimmed := line.trimAscii.toString
    -- Detached literal/metadata sections are data, not executable code.
    if trimmed.startsWith "data [" || trimmed.startsWith "metadata [" then continue
    check (line.length ≤ 160)
      s!"reading code line {index+1} exceeds 160 columns ({line.length})"

private def occurrences (text needle : String) : Nat := (text.splitOn needle).length-1

private def scalarName : Expr → String
  | .ref (.word 1) => "condition"
  | .ref (.word pc) => "already_sampled_scalar_with_long_binding_" ++ toString pc
  | .ref (.entry pc depth) => s!"entry{pc}_{depth}"
  | .lit n => toString n.toNat
  | .sampledHash pc => s!"hash{pc}"
  | .sampledUnary pc _ _ => s!"sample{pc}"
  | .unary op a => s!"unary{op.toNat}(" ++ scalarName a ++ ")"
  | .binary op a b => s!"binary{op.toNat}(" ++ scalarName a ++ ", " ++ scalarName b ++ ")"
  | .ternary op a b c => s!"ternary{op.toNat}(" ++ scalarName a ++ ", " ++
      scalarName b ++ ", " ++ scalarName c ++ ")"

private def prettyContext : Reading.ByteText.Context := {
  prepare := id
  scalarText := scalarName
  sourceText := fun _ site offset size => s!"source_{site}(" ++ offset ++ ", " ++ size ++ ")"
  legacyText := Value.text scalarName }

/-- This checks the actual public formatter's binding scopes, not only the
    abstract byte values. Each branch has a source unavailable in the other;
    both inline and statement conditionals must leave those sources lazy. -/
private def prettyScopes : IO Unit := do
  let condition := Expr.ref (.word 1)
  let complex := Expr.binary 1 (.ref (.word 700)) (.ref (.word 701))
  let image (site : Nat) := Value.imageWrite .empty complex false (.saved site (numeral 32))
  let arms : List (Value × Value × String × String) := [
    (.concat (.source .returndata 101 (numeral 0) (numeral 32)) (.saved 101 (numeral 32)),
     .concat (.source .returndata 202 (numeral 0) (numeral 32)) (.saved 202 (numeral 32)),
     "source_101(","source_202("),
    (.imageSlice (image 101) complex (numeral 32),
     .imageSlice (image 202) complex (numeral 32),"bytes101","bytes202")]
  for (yes,no,left,right) in arms do
    let code := Reading.ByteText.render prettyContext 900 (.select condition yes no)
    let lines := code.lines.toList
    if lines.isEmpty then
      check (code.value.contains "condition != 0 ? " && code.value.contains left && code.value.contains right)
        "a compact conditional lost its lazy branch-local alternatives"
      continue
    let first := lines.findIdx (· == "if condition != 0 {")
    let otherwise := lines.findIdx (· == "} else {")
    let finish := lines.findIdx (· == "}")
    check (first < otherwise && otherwise < finish && finish < lines.length)
      "complex byte selection did not retain explicit lazy branch scopes"
    let leftUses := (List.range lines.length).filter fun i => (lines[i]?.getD "").contains left
    let rightUses := (List.range lines.length).filter fun i => (lines[i]?.getD "").contains right
    check (!leftUses.isEmpty && !rightUses.isEmpty &&
      leftUses.all (fun i => first < i && i < otherwise) &&
      rightUses.all (fun i => otherwise < i && i < finish))
      "common-expression sharing lifted a branch-local byte source outside its selected arm"
    check (!code.value.contains left && !code.value.contains right)
      "post-join result still evaluates branch-local source expressions"
  let repeated := Value.concat (.word complex) (.word complex)
  let code := Reading.ByteText.render prettyContext 901 repeated
  let text := code.assign "result"
  check (occurrences text "already_sampled_scalar_with_long_binding_700" == 1 &&
    occurrences text "already_sampled_scalar_with_long_binding_701" == 1)
    "identical complex scalar subtrees were not shared within one query scope"
  let sampledA := Expr.sampledUnary 31 0x54 (.ref (.word 999))
  let sampledB := Expr.sampledUnary 32 0x54 (.ref (.word 999))
  let same := (Reading.ByteText.render prettyContext 902
    (.concat (.word sampledA) (.word sampledA))).assign "same"
  let different := (Reading.ByteText.render prettyContext 903
    (.concat (.word sampledA) (.word sampledB))).assign "different"
  check (occurrences same "evm.sload(" == 1 && occurrences different "evm.sload(" == 2)
    "sharing confused one sampled operation with two different producer checkpoints"
  let code := Reading.ByteText.render prettyContext 904 (.concat
    (.imageSlice (image 101) (numeral 0) (numeral 32))
    (.imageSlice (image 101) (numeral 0) (numeral 64)))
  let lines := code.lines.toList
  let starts := (List.range lines.length).filter fun i =>
    (lines[i]?.getD "").contains " = overlay_slice("
  check (starts.length == 2) "distinct immutable byte windows were incorrectly merged"
  let text := code.assign "windows"
  check (text.contains "length=32" && text.contains "length=64" &&
    occurrences text "already_sampled_scalar_with_long_binding_700" == 1 &&
    occurrences text "already_sampled_scalar_with_long_binding_701" == 1)
    "finite windows lost their distinct lengths or repeated an immutable scalar"
  let saved := Value.saved 7 (numeral 32)
  let covered := Value.imageSlice
    (.imageWrite .empty (numeral 100) false saved) (numeral 107) (numeral 16)
  let compact := (Reading.ByteText.render prettyContext 905 covered).assign "covered"
  check (!compact.contains "if " && compact.contains "pad_slice(bytes7, 7, 16)")
    "a proved covered window retained an unnecessary per-byte history decision"
  let naturalValue := Value.imageSlice
    (.imageWrite .empty (numeral (UInt256.size-16)) false saved)
    (numeral (UInt256.size-1)) (numeral 16)
  let natural := (Reading.ByteText.render prettyContext 906 naturalValue).assign "natural"
  -- A linear placement may extend past the word modulus. The checked layout
  -- can conservatively retain that placement instead of taking its bounded
  -- fast path; neither representation may turn it into a wrapping word run.
  check ((natural.contains "pad_slice(bytes7, 15, 16)" ||
      (natural.contains "overlay_slice(" && natural.contains "linear(at=" &&
        natural.contains "data=bytes7")) &&
    !natural.contains "add256(" && !natural.contains "word_starts_wrap(")
    "a contiguous query offset acquired machine-word address wrapping"
  let expected := (environment.saved 7).extract 15 31
  let some naturalWindow := Reading.ByteLift.lower? naturalValue |
    throw (IO.userError "above-modulus linear query lost its exact finite window")
  check (((naturalValue.eval environment).map (·.toBytes)) == some expected &&
    ((naturalWindow.evaluate environment).map (·.toBytes)) == some expected)
    "above-modulus linear query changed its payload suffix"
  let wrapped := Value.imageSlice
    (.imageWrite .empty (numeral (UInt256.size-16)) true (.saved 7 (numeral 64)))
    (numeral 0) (numeral 32)
  let wrapped := (Reading.ByteText.render prettyContext 907 wrapped).assign "wrapped"
  check (wrapped.contains "word_starts_wrap(")
    "a wrapping placement incorrectly used the contiguous-window formatting shortcut"
  let failed := Value.imageWrite .empty (numeral 512) false
    (.source .returndata 77 (numeral 1) (numeral 1))
  for value in [
      Value.imageSlice (.imageWrite failed (numeral 100) false saved) (numeral 107) (numeral 16),
      Value.imageSlice (.imageWrite .empty (numeral 100) false
        (.source .returndata 77 (numeral 1) (numeral 32))) (numeral 107) (numeral 16)] do
    let text := (Reading.ByteText.render prettyContext 908 value).assign "partial"
    check (text.contains "source_77(" && text.contains "overlay_slice(")
      "covered-window formatting discarded a possibly failing source or older history"

private def repeatedScalar (padding : Nat) : Fixture := assemble <|
  (List.replicate padding [.push 0,.op 0x50]).flatten ++
  [.push 0,.site "sample" 0x54,.push 255,.op 0x16,.push 3,.op 0x02,.push 7,.site "base" 0x01] ++
  (List.range 8).flatMap (fun k => [.push (42+k),.op 0x81,.push (32*k),.op 0x01,.op 0x52]) ++
  [.op 0x50,.push 999,.push 0,.op 0x55,.push 512,.push 0,.site "return" 0xf3]

private def scalarSharing (entry : Invocation) : IO Unit := do
  for padding in [0,3] do
    let f := repeatedScalar padding
    let (p,plan) := planned f
    check (plan.closed && plan.consumers.contains (f.sites.getD "return" 0))
      "shared-expression fixture lost its exact byte consumer"
    for text in [render p,renderSourceOrder p] do
      lineWidths text
      check (occurrences text "evm.sload(0)" == 1)
        "scalar sharing duplicated or removed the original effectful SLOAD sample"
      check (occurrences text "0xff" ≤ 4)
        "one complex scalar was repeatedly expanded across a byte query"
    for seed in ([0,1,31,63,127,255,256,UInt256.size-1] : List Nat) do
      let account := {Account.empty with
        code := p.source
        storage := Account.empty.storage.set 0 (UInt256.ofNat seed)}
      let input := {entry with accounts := entry.accounts.set entry.environment.address account}
      check ((← Regression.ByteContent.inspect p plan input) > 0)
        "shared scalar byte query was not compared with actual EVM memory"
      let final ← Regression.MemorySSA.execute p input
      check ((final.world.accountMap entry.environment.address).storage 0 == 999)
        "shared-scalar fixture did not invalidate the original storage source"

private def invoke (target : Nat) : List Item :=
  [.push 0,.push 0,.push 0,.push 0,.push 0,.push target,.push 65535,.op 0xf1,.op 0x50]

private def sourceSnapshots (entry : Invocation) : IO Unit := do
  let f := assemble <| invoke 0x4321 ++
    [.push 64,.push 0,.push 96,.site "snapshot" 0x3e] ++ invoke 0x4322 ++
    [.push 170,.push 0,.op 0x35,.op 0x53,.push 64,.push 96,.site "return" 0xf3]
  let (p,plan) := planned f
  check (plan.captures.contains (f.sites.getD "snapshot" 0) &&
    plan.consumers.contains (f.sites.getD "return" 0))
    "readability sharing lost an old returndata snapshot"
  let some (.source .returndata site _ _) := plan.captures[f.sites.getD "snapshot" 0]? |
    throw (IO.userError "returndata capture lost its call-result identity")
  for text in [render p,renderSourceOrder p] do
    lineWidths text
    let beforeSecond := (text.splitOn "target=0x4322").head?.getD ""
    check (occurrences text "return_data_slice(" == 1 &&
      text.contains s!"return_data_slice(returndata{site}, " &&
      beforeSecond.contains s!", returndata{site}) = evm.call(" &&
      (beforeSecond.contains "check_return_data_range(" || beforeSecond.contains " = return_data_slice("))
      "old returndata or its original range check was resampled after the next CALL"
  let first := {Account.empty with code := Hex.hexToBytes "602a5f52600760205260405ff3"}
  let second := {Account.empty with code := Hex.hexToBytes "60ff5f5260205ff3"}
  for address in ([0,95,96,127,159,160] : List Nat) do
    let input := {entry with
      gas := 500000
      accounts := (entry.accounts.set 0x4321 first).set 0x4322 second
      environment := {entry.environment with calldata := IR.be32 (UInt256.ofNat address)}}
    let _ ← Regression.ByteContent.inspect p plan input
    let memory := MachineState.writeBytes
      (MachineState.writeBytes .empty (IR.be32 42 ++ IR.be32 7) 96) ⟨#[170]⟩ address
    check ((← Regression.MemorySSA.execute p input).world.hReturn == MachineState.readPadded memory 96 64)
      "shared byte query used newer returndata or lost its dynamic overwrite"

private def conditionalFixture : Fixture := assemble [
  .op 0x34,.target "code",.op 0x57,
  .push 64,.push 0,.push 96,.site "input" 0x37,.target "join",.op 0x56,
  .label "code",.push 64,.push 0,.push 96,.site "codeCopy" 0x39,
  .label "join",.push 170,.push 0,.op 0x35,.site "overwrite" 0x53,
  .push 64,.push 96,.site "return" 0xf3]

private def conditionalSharing (entry : Invocation) : IO Unit := do
  let f := conditionalFixture
  let (p,plan) := planned f
  let some value := plan.consumers[f.sites.getD "return" 0]? |
    throw (IO.userError "conditional byte consumer was not recovered")
  check (value.savedSites.contains (f.sites.getD "input" 0) &&
    value.savedSites.contains (f.sites.getD "codeCopy" 0))
    "conditional sharing unconditionally selected one branch's byte source"
  for text in [render p,renderSourceOrder p] do lineWidths text
  for condition in [0,7] do
    for address in ([0,95,96,127,159,160] : List Nat) do
      let input := {entry with environment := {entry.environment with
        weiValue := condition,calldata := IR.be32 (UInt256.ofNat address) ++ sample 3 32}}
      check ((← Regression.ByteContent.inspect p plan input) > 0)
        "conditional query failed to use only its actually defined branch snapshots"

private def tailFixture (config : Regression.ByteLoops.Config) (clobber : Bool) : Fixture × Nat :=
  let base := Regression.ByteLoops.fixture {config with limitMask := some 63,returnOutput := false}
  let tail := assemble (
    [.op 0x50,.op 0x50,.op 0x90,.op 0x80,.push 31,.op 0x16,
     .op 0x80,.op 0x15,.target "aligned",.op 0x57,
     .op 0x90,.op 0x82,.op 0x01,.op 0x03] ++
    (if clobber then [.op 0x80,.push 170,.op 0x90,.op 0x53] else []) ++
    [.site "tail" 0x51,.push 0,.op 0x52,.push 32,.push 0,.site "return" 0xf3,
     .label "aligned",.op 0x00]) (base.code.extract 0 (base.code.size-1))
  (tail,base.sites.getD "loop" 0)

private def hasImageQuery : Value → Bool
  | .imageSlice .. => true
  | .concat a b | .select _ a b | .imageWrite a _ _ b => hasImageQuery a || hasImageQuery b
  | .slice a _ _ => hasImageQuery a
  | _ => false

private def tailSources (entry : Invocation) : IO Unit := do
  for config in [({} : Regression.ByteLoops.Config),
      {source := 0,destination := 224,padding := 3},
      {source := 128,destination := 128},
      {storage := true,source := 17,destination := 352}] do
    for clobber in [false,true] do
      let (f,header) := tailFixture config clobber
      let (p,plan) := planned f
      let tail := f.sites.getD "tail" 0
      let some value := plan.loads[tail]? | throw (IO.userError "generic partial tail lost exact byte contents")
      if !clobber then
        check (value.savedSites.contains header && !hasImageQuery value)
          "partial tail did not use its captured word run"
      for length in [0,1,31,32,33,63] do
        let input := {entry with environment :=
          {entry.environment with calldata := IR.be32 (UInt256.ofNat length)}}
        let _ ← Regression.ByteContent.inspect p plan input
        let final ← Regression.MemorySSA.execute p input 2048
        if length%32 == 0 then
          check (final.halt == .Success) "aligned length unexpectedly entered a partial-tail read"
        else
          let raw := IR.be32 (UInt256.ofNat (42+(length+31)/32-1))
          let expected := if clobber then raw.set! 0 170 else raw
          check (final.world.hReturn == expected)
            "last-word recovery ignored a later overwrite or chose the wrong source word"

private def wordQueryBoundaries : IO Unit := do
  let source := (environment.saved 7).extract 0 64
  let env := {environment with saved := fun _ => source}
  for destination in [0,128,UInt256.size-32,UInt256.size-16] do
    let image : ByteImage.Image :=
      ⟨.imageWrite .empty (numeral destination) true (.saved 7 (numeral 64))⟩
    for k in [0,1] do
      let start := (destination+32*k)%UInt256.size
      let some value := wordRunQuery [] image (numeral start) (numeral 32) |
        throw (IO.userError "complete word at a modular boundary was not recovered")
      check (((value.eval env).map (·.toBytes)) == some (source.extract (32*k) (32*k+32)))
        "modular word query selected the wrong captured chunk"
    check ((wordRunQuery [] image (numeral ((destination+1)%UInt256.size)) (numeral 32)).isNone &&
      (wordRunQuery [] image (numeral ((destination+64)%UInt256.size)) (numeral 32)).isNone)
      "unaligned or out-of-run word query acquired an incorrect source chunk"
    let changed : ByteImage.Image :=
      ⟨.imageWrite image.value (numeral destination) false (.byte (numeral 170))⟩
    check ((wordRunQuery [] changed (numeral destination) (numeral 32)).isNone)
      "last-word recovery skipped a more recent byte overwrite"
  let failures : List Value := [
    .imageWrite .empty (numeral 512) false (.source .returndata 77 (numeral 1) (numeral 1)),
    .imageWrite .empty (.unary 0xff (numeral 0)) false (.word (numeral 42))]
  for previous in failures do
    let image : ByteImage.Image :=
      ⟨.imageWrite previous (numeral 0) true (.saved 7 (numeral 64))⟩
    check ((image.value.eval env).isNone &&
      (wordRunQuery [] image (numeral 0) (numeral 32)).isNone)
      "word-run shortcut discarded a failed scalar or returndata producer in older history"
  -- Even a matching path fact cannot turn an unsupported scalar into a
  -- total expression. Check the original operands before simplification.
  let unsupported := Expr.unary 0xff (numeral 0)
  for field in ([0,1,2,3] : List Nat) do
    let destination := if field == 0 then unsupported else numeral 0
    let start := if field == 1 then unsupported else numeral 0
    let size := if field == 2 then unsupported else numeral 32
    let width := if field == 3 then unsupported else numeral 64
    let fakeExact := if field < 2 then 0 else if field == 2 then 32 else 64
    let facts : List Fact := [(unsupported,MemoryRange.Range.exact fakeExact)]
    let image : ByteImage.Image :=
      ⟨.imageWrite .empty destination true (.saved 7 width)⟩
    check ((wordRunQuery facts image start size).isNone)
      "path simplification concealed an unsupported original word-query operand"

/-- The range transfer and the scalar rewrite must agree on the same checked
    path. Exercise different mask widths and the boundary just outside each
    mask, rather than baking the string layout's AND 31 into the analysis. -/
private def pathMaskRanges : IO Unit := do
  let input := Expr.ref (.word 1)
  for bits in [1,2,3,4,5,8,160] do
    let mask := 2^bits-1
    let range : MemoryRange.Range := ⟨1,mask⟩
    let facts : List Fact := [(input,range)]
    for (left,right) in [(input,numeral mask),(numeral mask,input)] do
      let masked := Expr.binary 0x16 left right
      check (maskUnder facts left right == input)
        "a proved bounded scalar retained a redundant low-bit mask"
      check ((boundsWith facts masked) == range &&
        ((boundsWith facts masked).meet (.exact 0)).isEmpty)
        "a nonzero bounded mask invented an impossible zero-remainder path"
      for value in [1,min 7 mask,mask] do
        let env := (environment value).words
        check ((maskUnder facts left right).eval env == masked.eval env)
          "bounded-mask simplification changed an actual word value"
    let uncertain : List Fact := [(input,⟨1,mask+1⟩)]
    check (maskUnder uncertain input (numeral mask) != input &&
      (boundsWith uncertain (.binary 0x16 input (numeral mask))).lo == 0)
      "a low-bit mask was removed without proving that the operand fits"
    check (((maskUnder uncertain input (numeral mask)).eval (environment (mask+1)).words) == some 0)
      "the wrap-to-zero mask boundary was discarded"
  let notLow : List Fact := [(input,⟨1,5⟩)]
  check (maskUnder notLow input (numeral 5) != input &&
    ((maskUnder notLow input (numeral 5)).eval (environment 3).words) == some 1)
    "a sparse bit mask was incorrectly treated as consecutive low one-bits"
  let unsupported := Expr.unary 0xff input
  check (((maskUnder [] unsupported (numeral 31)).eval environment.words).isNone)
    "mask simplification concealed a failed scalar evaluation"

private def wethReading : IO Unit := do
  let source := Hex.hexToBytes (← IO.FS.readFile "Tests/Fixtures/weth9.hex").trimAscii.toString
  let p := decompile fullTrace source
  let prepared := prepareReading p
  let some display := prepared.display | throw (IO.userError "WETH readability plan missing")
  let content := display.1.content
  check (content.loops.size == 4) "WETH lost one of its four actual byte-producing loops"
  for (text,sourceOrder) in [(prepared.render,false),(prepared.renderSourceOrder,true)] do
    lineWidths text
    for token in ["mload(","mstore(","mstore8(","mcopy(","memory[","cell[","word_at(","storage_words_at("] do
      check (!text.contains token) s!"WETH readability restored hidden or explicit memory: {token}"
    for (header,summary) in content.loops.toList do
      Regression.ByteLoops.checkBuilder text header (summary.sourceKind == .storage) sourceOrder
    check (occurrences text " = bytes" ≥ 2) "WETH storage builders no longer append their produced chunks"
    check (occurrences text "for (i" == 2 && !text.contains "sourceBytes")
      "whole-word copies were not removed while preserving both storage-producing loops"

def runContent (entry : Invocation) : IO Unit := do
  windowQueries
  failedAndLazyQueries
  wordQueryBoundaries
  pathMaskRanges
  tailSources entry

def runSnapshots (entry : Invocation) : IO Unit := do
  sourceSnapshots entry
  conditionalSharing entry

def runDisplay (entry : Invocation) : IO Unit := do
  scalarSharing entry
  runSnapshots entry
  wethReading

def run (entry : Invocation) : IO Unit := do
  runContent entry
  prettyScopes
  runDisplay entry

end Regression.ByteReadability
