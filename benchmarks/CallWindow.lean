import Decompiler.High

/-!
Additional check for the input of a failed CALL, CALLCODE, STATICCALL or
DELEGATECALL. The length on the stack can exceed any host array bound.
Replay the *first* attempt with an input on each side, compare physical
buffers, offsets and lengths, and prove equality of the complete payloads.

The native corpus comparison checks a finite byte prefix. This supplement
requires equal finite buffers and verifies the original formal document
again. If either walk exhausts its probe budget the check returns none.
Neither the decompiler nor its admission policy imports this module.

Run from a built checkout with the runtime and input in hexadecimal.

    lake env lean --run benchmarks/CallWindow.lean RUNTIME.hex PROGRAM.evm INPUT.hex GAS

The CLI uses the benchmark's account pair, no call value and gas below
2^64. The theorem takes an arbitrary invocation.
-/

open Decompiler EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured
open Decompiler.High.Flow (Message inputShape)

namespace CallWindow

def firstPayload : List Event → Option Payload
  | .attempt r _ :: _ => r.input
  | _ => none

structure View where
  kind : Message
  gas : UInt256
  addr : UInt256
  value : UInt256
  pos : UInt256
  size : UInt256
  dst : UInt256
  count : UInt256

def View.index (v : View) : Nat := match v.kind with
  | .call | .callcode => 3
  | .delegate | .staticCall => 2

def View.words (v : View) : List UInt256 := match v.kind with
  | .call | .callcode => [v.gas,v.addr,v.value,v.pos,v.size,v.dst,v.count]
  | .delegate | .staticCall => [v.gas,v.addr,v.pos,v.size,v.dst,v.count]

def View.stage (v : View) (s : State) : State := {s with stack := v.words}

def View.command (v : View) : Control :=
  .args (.prim v.kind.name []) ((inputShape v.kind.op).values v.words).reverse []

def View.ofControl (c : Control) : Option {v : View // c = v.command} :=
  match c with
  | .args (.prim k []) [.view dst count,.view pos size,.uint value,.uint addr,.uint gas] [] =>
    if h : k = "evm.call_into" then
      some ⟨⟨.call,gas,addr,value,pos,size,dst,count⟩,by subst k; rfl⟩
    else if h : k = "evm.callcode_into" then
      some ⟨⟨.callcode,gas,addr,value,pos,size,dst,count⟩,by subst k; rfl⟩
    else none
  | .args (.prim k []) [.view dst count,.view pos size,.uint addr,.uint gas] [] =>
    if h : k = "evm.staticcall_into" then
      some ⟨⟨.staticCall,gas,addr,0,pos,size,dst,count⟩,by subst k; rfl⟩
    else if h : k = "evm.delegatecall_into" then
      some ⟨⟨.delegate,gas,addr,0,pos,size,dst,count⟩,by subst k; rfl⟩
    else none
  | _ => none

theorem sourcePayload (s t : State) (v : View) (active : s.isRunning = true)
    (ordinary : precompileActive s = false) (op : s.decodedOp = some v.kind.op) :
    firstPayload (observe s t) = payloadAt s v.index := by
  simp only [observe,active,ordinary,op,ite_true,Bool.false_eq_true,ite_false]
  rcases v with ⟨kind,gas,addr,value,pos,size,dst,count⟩
  cases kind <;> rfl

theorem nativeAttempt (d : Document) (s : State) (env : Locals) (ks : List Kont)
    (v : View) (active : s.halt = .Running) (top : s.callStack = []) :
    let m : EvmLang.High.Machine := ⟨s,v.command,env,ks⟩
    let t := applyOperation v.kind.op (v.stage s)
    d.step m = afterNative m v.kind.name
      (collect v.kind.op t (operationEvents v.kind.op (v.stage s) t ++ observeExit t)) := by
  cases s
  simp only at active top
  subst_vars
  rcases v with ⟨kind,gas,addr,value,pos,size,dst,count⟩
  cases kind <;> dsimp only [View.command,View.stage,View.words,Message.name,Message.op] <;> rfl

theorem highPayload (d : Document) (m n : EvmLang.High.Machine) (es : List Event)
    (v : View) (site : m.control = v.command)
    (active : m.evm.halt = .Running) (top : m.evm.callStack = [])
    (fault : (applyOperation v.kind.op (v.stage m.evm)).isRunning = false)
    (step : d.step m = some (n,es)) :
    firstPayload es = payloadAt (v.stage m.evm) v.index := by
  have h := nativeAttempt d m.evm m.locals m.stack v active top
  rw [← site] at h
  change d.step m = _ at h
  rw [h] at step
  simp [collect,fault,afterNative] at step
  rcases step with ⟨_,rfl⟩
  rcases v with ⟨kind,gas,addr,value,pos,size,dst,count⟩
  cases kind <;> rfl

/-- Both views include every byte after the finite buffer as zero. -/
theorem sameView (a b : State) (i : Nat) (off : a.stack[i]? = b.stack[i]?)
    (len : a.stack[i+1]? = b.stack[i+1]?) (mem : a.memory = b.memory) :
    payloadAt a i = payloadAt b i := by
  simp only [payloadAt,off,len,mem]

def View.payload (v : View) (s : State) : Payload :=
  ⟨v.size.toNat,fun i => if i < v.size.toNat then s.memory[v.pos.toNat+i]?.getD 0 else 0⟩

theorem stagedPayload (v : View) (s : State) :
    payloadAt (v.stage s) v.index = some (v.payload s) := by
  rcases v with ⟨kind,gas,addr,value,pos,size,dst,count⟩
  cases kind <;> rfl

def failed (s : State) : Bool :=
  s.callStack.isEmpty && match s.halt with
    | .Exception _ => true
    | _ => false

structure Witness (d : Document) (lo : State) (m : EvmLang.High.Machine) where
  view : View
  operation : lo.decodedOp = some view.kind.op
  primitive : m.control = view.command
  lowFault : failed (Osaka.next lo) = true
  exact : ∃ n es, d.step m = some (n,es) ∧ failed n.evm = true ∧
    firstPayload (observe lo (Osaka.next lo)) = some (view.payload m.evm) ∧
    firstPayload es = some (view.payload m.evm)

def inspectStep (d : Document) (lo : State) (m : EvmLang.High.Machine) :
    Option (Witness d lo m) := do
  let some ⟨v,site⟩ := View.ofControl m.control | none
  let .isTrue running := decEq lo.isRunning true | none
  let .isTrue ordinary := decEq (precompileActive lo) false | none
  let .isTrue op := decEq lo.decodedOp (some v.kind.op) | none
  let .isTrue runningHigh := decEq m.evm.isRunning true | none
  have active : m.evm.halt = .Running := by
    cases h : m.evm.halt <;> simp [State.isRunning,h] at runningHigh ⊢
  let .isTrue top := decEq m.evm.callStack.isEmpty true | none
  let .isTrue lowFault := decEq (failed (Osaka.next lo)) true | none
  let staged := v.stage m.evm
  let .isTrue fault := decEq (applyOperation v.kind.op staged).isRunning false | none
  let .isTrue offset := decEq lo.stack[v.index]? staged.stack[v.index]? | none
  let .isTrue length := decEq lo.stack[v.index+1]? staged.stack[v.index+1]? | none
  let .isTrue memory := decEq lo.memory m.evm.memory | none
  match step : d.step m with
  | none => none
  | some (next,es) =>
    let .isTrue highFault := decEq (failed next.evm) true | none
    return ⟨v,op,site,lowFault,by
      refine ⟨next,es,step,highFault,?_⟩
      rw [sourcePayload _ _ v running ordinary op,
        highPayload d m next es v site active (List.isEmpty_iff.mp top) fault step, stagedPayload]
      exact ⟨(sameView lo staged v.index offset length memory).trans (stagedPayload v m.evm),rfl⟩⟩

def referenceBefore : Nat → State → Option State
  | 0,_ => none
  | n+1,s =>
    if s.isDone then none
    else
      let t := Osaka.next s
      if (firstPayload (observe s t)).isSome then some s else referenceBefore n t

def programBefore (d : Document) : Nat → EvmLang.High.Machine → Option EvmLang.High.Machine
  | 0,_ => none
  | n+1,m => do
    let (t,es) ← d.step m
    if (firstPayload es).isSome then some m else programBefore d n t

structure Result where
  size : Nat
  offset : Nat
  memoryBytes : Nat
  operation : String

def inspectRun (d : Document) (inv : Invocation) (src : ByteArray) :
    Option Result := do
  let before ← referenceBefore 100000 (inv.start src)
  let control ← programBefore d 1500000 (d.start (input inv))
  let w ← inspectStep d before control
  return ⟨w.view.size.toNat,w.view.pos.toNat,control.evm.memory.size,w.view.kind.name⟩

def SameInput (d : Document) (inv : Invocation) (src : ByteArray) (r : Result) : Prop :=
  ∃ lo m n es, ∃ (p : Payload) (v : View), referenceBefore 100000 (inv.start src) = some lo ∧
    programBefore d 1500000 (d.start (input inv)) = some m ∧ d.step m = some (n,es) ∧
    lo.decodedOp = some v.kind.op ∧ m.control = v.command ∧ v.kind.name = r.operation ∧
    failed (Osaka.next lo) = true ∧ failed n.evm = true ∧
    firstPayload (observe lo (Osaka.next lo)) = some p ∧ firstPayload es = some p ∧
    p.length = r.size ∧ m.evm.memory.size = r.memoryBytes ∧
    ∀ i, p.byte i = if i < r.size then m.evm.memory[r.offset+i]?.getD 0 else 0

theorem inspectRun_sound {d : Document} {inv : Invocation} {src : ByteArray} {r : Result}
    (ok : inspectRun d inv src = some r) : SameInput d inv src r := by
  cases a : referenceBefore 100000 (inv.start src) with
  | none => simp [inspectRun,a] at ok
  | some lo =>
    cases b : programBefore d 1500000 (d.start (input inv)) with
    | none => simp [inspectRun,a,b] at ok
    | some m =>
      cases c : inspectStep d lo m with
      | none => simp [inspectRun,a,b,c] at ok
      | some w =>
        simp [inspectRun,a,b,c] at ok
        subst r
        obtain ⟨n,es,step,fault,left,right⟩ := w.exact
        exact ⟨lo,m,n,es,w.view.payload m.evm,w.view,a,b,step,w.operation,w.primitive,rfl,
          w.lowFault,fault,left,right,rfl,rfl,fun _ => rfl⟩

/-- Check the supplied text against the actual producer before walking
    either program. A missing witness is inconclusive. -/
def verify (src : ByteArray) (text : String) (inv : Invocation) : Option Result :=
  if Decompiler.High.verifyText src text then
    (EvmLang.High.parseWhole text).bind fun doc => inspectRun doc inv src
  else none

theorem verify_sound {src : ByteArray} {text : String} {inv : Invocation} {r : Result}
    (ok : verify src text inv = some r) :
    FinalTextCorrect src text ∧
    ∃ doc, EvmLang.High.parseWhole text = some doc ∧ SameInput doc inv src r := by
  unfold verify at ok
  split at ok
  · rename_i accepted
    refine ⟨Decompiler.High.verifyText_sound accepted,?_⟩
    cases parsed : EvmLang.High.parseWhole text with
    | none => simp [parsed] at ok
    | some doc =>
      rw [parsed] at ok
      exact ⟨doc,rfl,inspectRun_sound ok⟩
  · contradiction

/-- Only the top-level terminal projection is insensitive to the private
    memory counter. Before an exit, costs and MSIZE can depend on it. -/
theorem terminalMemory (d : Document) (m : EvmLang.High.Machine) (done : m.done = true)
    (bytes : ByteArray) (active : UInt256) :
    let t := {m.evm with memory := bytes, activeWords := active}
    let n := {m with evm := t}
    t.isDone = true ∧ reference.step t = none ∧ d.step n = none ∧
      t.toResult = m.evm.toResult ∧
      DecompilerBase.Formal.mark t = DecompilerBase.Formal.mark m.evm ∧
      observeExit t = observeExit m.evm := by
  intro t n
  have closed : t.isDone = true := done
  exact ⟨closed,reference.final closed,Document.halted (show n.done = true from closed),
    rfl,rfl,rfl⟩

private def readHex (path : String) : IO ByteArray := do
  let raw := (← IO.FS.readFile path).trimAscii.toString.toLower
  let hex := if raw.startsWith "0x" then (raw.drop 2).toString else raw
  let some bytes := EvmLang.parseHexChars hex.toList
    | throw (IO.userError s!"Invalid hex in {path}")
  return ⟨bytes.toArray⟩

/-- Use the same ordinary account pair as the corpus execution comparison. -/
private def invocation (src data : ByteArray) (gas : Nat) : Invocation :=
  let contract := {Account.empty with code := src, balance := 10000}
  let caller := {Account.empty with balance := 10000}
  let accounts := (AccountMap.empty.set 99 contract).set 77 caller
  {environment := {(default : ExecutionEnv) with
      address := 99,codeAddr := 99,caller := 77,origin := 77,weiValue := 0,
      permitStateMutation := true,calldata := data},
    accounts,substate := {Substate.empty with originalAccountMap := accounts},gas}

def checkFiles (codePath textPath inputPath : String) (gas : Nat) : IO Unit := do
  let code ← readHex codePath
  let data ← readHex inputPath
  let text ← IO.FS.readFile textPath
  let some result := verify code text (invocation code data gas)
    | throw (IO.userError "No witness for a matching failed view on the first input-bearing attempt")
  IO.println s!"{result.operation} offset={result.offset} length={result.size} memoryBytes={result.memoryBytes}"

end CallWindow

def main (args : List String) : IO Unit := do
  let [code,text,data,gasText] := args
    | throw (IO.userError "CallWindow RUNTIME.hex PROGRAM.evm INPUT.hex GAS")
  let some gas := gasText.toNat? | throw (IO.userError "GAS must be a natural number")
  unless gas < 2^64 do throw (IO.userError "Use an entry gas budget below 2^64")
  CallWindow.checkFiles code text data gas
