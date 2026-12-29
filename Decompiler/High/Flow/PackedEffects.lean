import Decompiler.High.Flow.Effects
import Decompiler.High.Flow.Immutable

/-!
Storage events can occur between two scratch images. Every event must
still occur at the original instruction with the same outcome and gas.
Only the pending memory bytes may differ until the final commit.
-/
namespace Decompiler.High.Flow.Packed
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (Image Holds Suffix)
open Dispatcher (Valid)

def independent : Effect → Bool
  | .sload | .tload | .sstore | .tstore | .calldataload => true
  | _ => false

private theorem observed (a : Effect) (ok : independent a = true) (s t : State) (mem : ByteArray) :
    operationEvents a.op {s with memory := mem} {t with memory := mem} =
      operationEvents a.op s t := by
  cases a <;> first | contradiction | rfl

set_option maxRecDepth 2048 in
private theorem replaceMemory (a : Effect) (ok : independent a = true) (base : State) (mem : ByteArray)
    (pc : UInt256) (vs : List UInt256) (inputs : a.op.popArity ≤ vs.length) :
    let s := raw base pc vs
    runOp a.op {s with memory := mem} none = {runOp a.op s none with memory := mem} := by
  unfold runOp
  dsimp only [raw]
  by_cases h : Gas.baseCost .Osaka a.op ≤ base.gasAvailable
  · rw [dite_eq_left h,dite_eq_left h]
    cases a <;> try contradiction
    case sload =>
      cases vs with
      | nil => rfl
      | cons k rest =>
        simp only [Effect.op,callOperation,stepF.stackMemFlow,Gas.sloadTotal,Gas.sloadColdSurcharge]
        split <;> split <;> rfl
    case calldataload => cases vs <;> rfl
    case tload =>
      cases vs <;> rfl
    case sstore =>
      change 2 ≤ vs.length at inputs
      rcases vs with _|⟨key,_ | ⟨value,rest⟩⟩ <;> try contradiction
      simp only [Effect.op,callOperation,stepF.stackMemFlow,Gas.sstoreColdSurcharge,
          State.consumeGas,State.fork]
      split
      · rfl
      split
      · rfl
      by_cases fee : Gas.sstoreCost base.executionEnv.fork
          (base.substate.originalStorage base.executionEnv.address key)
          ((base.accountMap base.executionEnv.address).storage key) value +
          Gas.sstoreColdSurcharge base key ≤
          base.gasAvailable - Gas.baseCost .Osaka .SSTORE
      · simp only [Gas.sstoreColdSurcharge] at fee
        simp only [dite_eq_left fee]
        rfl
      · simp only [Gas.sstoreColdSurcharge] at fee
        simp only [dite_eq_right fee]
        rfl
    case tstore =>
      simp only [Effect.op,callOperation,stepF.stackMemFlow]
      repeat' first | (split <;> try rfl) | rfl
  · rw [dite_eq_right h,dite_eq_right h]
    rfl

theorem storageMemory (a : Effect) (ok : independent a = true) (base : State) (mem : ByteArray)
    (pc : UInt256) (vs : List UInt256) (inputs : a.op.popArity ≤ vs.length) :
    let s := raw base pc vs
    runOp a.op {s with memory := mem} none = {runOp a.op s none with memory := mem} ∧
    (runOp a.op s none).memory = s.memory :=
  ⟨replaceMemory a ok base mem pc vs inputs,
    congrArg (·.memory) (replaceMemory a ok base base.memory pc vs inputs)⟩

private structure Independent {shape : Result} (rule : Rule shape) : Prop where
  frame : ∀ base m pc vs, rule.op.popArity ≤ vs.length →
    let state := raw base pc vs
    runOp rule.op {state with memory := m} none = {runOp rule.op state none with memory := m} ∧
    (runOp rule.op state none).memory = state.memory
  event : ∀ s t m, operationEvents rule.op {s with memory := m} {t with memory := m} =
    operationEvents rule.op s t

private def through {src pc shape port i} (op : Rule shape) (sound : Independent op)
    (site : Valid src pc op.op none) (args rest : List Arg)
    (arity : args.length = op.op.popArity)
    (cap : (args++rest).length+op.op.pushArity ≤ 1024+op.op.popArity)
    (n : Nat) (free : Fresh n rest) (still : Fresh n (Image.live i)) (safe : floor port ≤ n)
    (tail : Suffix src (pc+1) (shape.slots n rest) i (.resume port)) :
    Suffix src pc (args++rest) i (.resume port) where
  body := shape.bind n (.apply op.name [] ((inputShape op.op).exprs args)) tail.body
  closes := by
    intro other d s env ks vs mem r vals image sc inside
    obtain ⟨rfl,inside⟩ := inside
    have original := vals
    rw [arguments_append] at vals
    cases av : arguments env args with
    | none => simp [av] at vals
    | some inputs =>
      cases rv : arguments env rest with
      | none => simp [av,rv] at vals
      | some remainder =>
        have eq : inputs++remainder = vs := by simpa [av,rv] using vals
        subst vs
        have length := (argLength av).trans arity
        obtain ⟨hi,values,es,call,top,events,endState⟩ := op.mirror s pc inputs remainder r length
        let cut := shape.kont n tail.body
        have enter : d.step (machine s env ks (.eval (shape.bind n (.apply op.name [] ((inputShape op.op).exprs args)) tail.body))) =
            some (machine s env (cut::ks) (.eval (.apply op.name [] ((inputShape op.op).exprs args))),[]) := by
          apply liveStep r; cases shape <;> rfl
        have invoke := nativeStep (d := d) (env := env) (ks := cut::ks) r op.enters call top
        have start := ((inputShape op.op).prepare (d := d) (ks := cut::ks) r op.name av).finish
          (show Segment (language d) _ es _ from ⟨0,Steps.one invoke⟩)
        let stack := inputs++remainder
        let state := raw s pc stack
        let actual := {s with memory := mem}
        have rd : Ready src actual := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
        obtain ⟨commute,preserved⟩ := sound.frame s mem pc stack (by
          simp only [stack,List.length_append,length]
          omega)
        have low := lowStep rd (instruction rd site (argLength original ▸ cap))
        rw [instructionEvents rd site] at low
        change reference.step (raw actual pc stack) = some
          (runOp op.op {state with memory := mem} none,
           operationEvents op.op {state with memory := mem} (runOp op.op {state with memory := mem} none) ++
             observeExit (runOp op.op {state with memory := mem} none)) at low
        change runOp op.op {state with memory := mem} none =
          {runOp op.op state none with memory := mem} at commute
        rw [commute,sound.event,show observeExit {runOp op.op state none with memory := mem} =
          observeExit (runOp op.op state none) from rfl] at low
        change operationEvents op.op state (runOp op.op state none) ++
          observeExit (runOp op.op state none) = es at events
        rw [events] at low
        rcases endState with done | ⟨v,rfl,arrived,r'⟩
        · exact Open.join ⟨0,Steps.one low⟩ (scopes enter start) (Open.done done.1 done.2)
        · have bind : d.step (machine hi env (cut::ks) (.values (shape.values v))) =
              some (machine hi (shape.locals n v env) (shape.saved ks) (.eval tail.body),[]) := by
            apply liveStep r'; cases shape <;> rfl
          have keep : arguments (shape.locals n v env) (shape.slots n rest) = some (shape.stack v remainder) := by
            cases shape with
            | word => exact pushLocal free rv
            | unit => exact rv
          have extended : sc.valid (shape.locals n v env) (shape.saved ks) := by
            cases shape with
            | word => exact sc.push (.uint v) inside safe
            | unit => exact inside
          change runOp op.op state none = raw hi (pc+1) (shape.stack v remainder) at arrived
          change (runOp op.op state none).memory = s.memory at preserved
          rw [arrived] at low preserved
          change hi.memory = s.memory at preserved
          have next : Holds src hi.memory (shape.locals n v env) i mem := by
            rw [preserved]
            cases shape with
            | word => exact image.extend still _
            | unit => exact image
          exact Open.join ⟨0,Steps.one low⟩ (scopes enter start)
            (Open.before (r'.raw (pc+1) (shape.stack v remainder)).live bind
              (tail.closes d hi _ (shape.saved ks) _ mem r' keep next sc ⟨rfl,extended⟩))

def effect {src pc port i} (a : Effect) (ok : independent a = true)
    (site : Valid src pc a.op none) (args rest : List Arg) (arity : args.length = a.op.popArity)
    (cap : (args++rest).length+a.op.pushArity ≤ 1024+a.op.popArity)
    (n : Nat) (free : Fresh n rest) (still : Fresh n (Image.live i)) (safe : floor port ≤ n)
    (tail : Suffix src (pc+1) (a.shape.slots n rest) i (.resume port)) :
    Suffix src pc (args++rest) i (.resume port) :=
  through a.rule ⟨storageMemory a ok,observed a ok⟩ site args rest arity cap n free still safe tail

end Decompiler.High.Flow.Packed
