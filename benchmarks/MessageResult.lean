import Decompiler.High
import Decompiler.High.Flow.Child

/-!
Compare a completed ordinary message with the result available to a caller.
The raw trace still records the balance at the failing instruction. A caller
gets no gas or bytes from an exceptional child. A REVERT returns both.
This benchmark does not model transaction fees or contract deployment.

Run benchmarks/compare_osaka.py after building the decompiler. The driver
uses the real formal output and supplies the same frames to EELS separately.
The theorems cover the pinned semantics. Agreement with Python is tested
on a finite set of inputs.
-/
open Decompiler EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured
open Decompiler.High.Flow (appendFrames)
open private Decompiler.High.Flow.halted_next from Decompiler.High.Flow.Child

namespace MessageResult

structure Reply where
  halt : HaltKind
  gas : Nat
  data : ByteArray
  world : World

def reply (start : World) (halt : HaltKind) (gas : Nat) (data : ByteArray) (raw : World) : Reply :=
  match halt with
  | .Exception _ => ⟨halt,0,.empty,start⟩
  | _ => ⟨halt,gas,data,effectiveWorld start halt raw⟩

/-- The pinned reference actually restores these fields on the very next
    step of a suspended CALL-family parent. No successful path is assumed. -/
theorem resumed (s : State) (f : Frame) (ended : s.isRunning = false)
    (empty : s.callStack = []) (call : f.createAddr = none) :
    let result := reply ⟨f.snapAccountMap,f.snapSubstate⟩ s.halt s.gasAvailable s.hReturn (snapshot s)
    let parent := Osaka.next (appendFrames s [f])
    parent.gasAvailable = f.gasAvailable + result.gas ∧
      parent.returnData = result.data ∧ snapshot parent = result.world := by
  dsimp only
  rw [Decompiler.High.Flow.halted_next _ _ ended empty]
  cases h : s.halt with
  | Running => simp [State.isRunning,h] at ended
  | Success | Returned | Reverted | Exception =>
    simp only [State.resumeByHalt,h,call]
    exact ⟨rfl,rfl,rfl⟩

def reports {α : Type} (sys : System α) (s : α) (start : World) (result : Reply) : Prop :=
  ∃ before h g data raw, Complete sys s (before ++ [.exit h g data raw]) ∧
    reply start h g data raw = result

/-- A projection of the full trace theorem for the exact verified file.
    The proof works for arbitrary invocations, without an execution bound. -/
theorem verified {src : ByteArray} {text : String} {doc : Document}
    (accepted : Decompiler.High.verifyText src text = true)
    (parsed : parseWhole text = some doc) (inv : Invocation) (result : Reply) :
    let start : World := ⟨inv.accounts, inv.substate⟩
    reports reference (inv.start src) start result ↔
      reports (language doc) (doc.start (input inv)) start result := by
  obtain ⟨d,p,_,_,ok⟩ := Decompiler.High.verifyText_sound accepted
  obtain rfl := Option.some.inj (p.symm.trans parsed)
  simp only [reports,(ok inv).outcomes]

private def endState (s : State) : Nat → Option State
  | 0 => none
  | n+1 => if s.isDone then some s else endState (Osaka.next s) n

private def runCase (name : String) : IO Unit := do
  let key := (System.FilePath.mk name).fileName.getD name
  let src := Hex.hexToBytes (← IO.FS.readFile (name ++ ".hex")).trimAscii.toString
  let text ← IO.FS.readFile (name ++ ".evm")
  unless Decompiler.High.verifyText src text do throw (IO.userError s!"replay {name}")
  let some doc := parseWhole text | throw (IO.userError s!"parse {name}")
  let account := {Account.empty with code := src, balance := 10000}
  let sender := {Account.empty with balance := 10000}
  let accounts := (AccountMap.empty.set 99 account).set 77 sender
  let start : World := ⟨accounts, {Substate.empty with originalAccountMap := accounts}⟩
  let word := fun v => Data.Bytes.natToBytesPadded v 32
  let inputs : List (Nat × Nat) :=
    [(0,0),(0,1),(1,0),(77,77),(7,3),(3,100),(2^256-1,100),(3,2^256-1)]
  for (a,b) in inputs do
    let data := word a ++ word b ++ word 9
    for gas in List.range 201 ++ [2100,22100,50000,2^64-1] do
      let inv : Invocation := {environment := {(default : ExecutionEnv) with
        address := 99,codeAddr := 99,caller := 77,origin := 77,weiValue := .ofNat b,
        permitStateMutation := true,calldata := data},accounts,substate := start.substate,gas}
      let some low := endState (inv.start src) 100000 | throw (IO.userError s!"reference budget {name}")
      let high := doc.run (input inv) 100000
      let some (.exit h raw out world) := high.events.getLast? | throw (IO.userError s!"no exit {name}")
      unless decide (high.status = .finished) && h == low.halt && low.gasAvailable == raw &&
          low.hReturn == out && (low.accountMap 99).storage 0 == (world.accounts 99).storage 0 do
        throw (IO.userError s!"raw frame disagreement {name} {a} {b} {gas}")
      let result := reply start h raw out world
      let outcome ← match h with
        | .Success => pure "stop"
        | .Returned => pure "return"
        | .Reverted => pure "revert"
        | .Exception .OutOfGas => pure "oog"
        | _ => throw (IO.userError s!"unexpected {repr h} {name} {gas}")
      let slot := ((result.world.accounts 99).storage 0).toNat
      let top := (low.stack.head?.map fun x => toString x.toNat).getD ""
      IO.println s!"{key},{a},{b},{gas},{outcome},{result.gas},{Hex.bytesToHex result.data},{slot},{raw},{top}"

end MessageResult

def main (args : List String) : IO Unit := do
  for name in args do MessageResult.runCase name
