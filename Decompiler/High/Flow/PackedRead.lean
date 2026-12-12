import Decompiler.High.Flow.Packed
import Decompiler.High.Flow.Environment

/-!
A word frame may read e.g. the caller or current address between two
stores. Evaluate that native instruction at its real place (including its
gas and possible failure). Only the uncommitted memory differs. An
operation outside Read's finite vocabulary has no lifting rule here.
-/
namespace Decompiler.High.Flow.Packed
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (Image Holds Suffix)
open Dispatcher (Valid)

private theorem readMemory (a : Read) (s : State) (mem : ByteArray) :
    runOp a.op {s with memory := mem} none = {runOp a.op s none with memory := mem} ∧
    (runOp a.op s none).memory = s.memory := by
  unfold runOp
  dsimp only
  by_cases h : Gas.baseCost .Osaka a.op ≤ s.gasAvailable
  · rw [dif_pos h,dif_pos h]
    cases a <;> exact ⟨rfl,rfl⟩
  · rw [dif_neg h,dif_neg h]
    exact ⟨rfl,rfl⟩

private theorem quiet (a : Read) (s t : State) : operationEvents a.op s t = [] := by
  cases a <;> rfl

def sample {src pc i b} (a : Read) (site : Valid src pc a.op none) (args : List Arg)
    (cap : args.length + a.op.pushArity ≤ 1024 + a.op.popArity)
    (n : Nat) (free : Fresh n args) (keeps : Fresh n i.live)
    (tail : Suffix src (pc+1) (.local n::args) i b) : Suffix src pc args i b where
  body := .bind false [some n] (.apply a.name [] []) tail.body
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    let lowState := {s with memory := mem}
    have rd : Ready src lowState := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
    let k := Kont.bind [some n] tail.body
    have enter : d.step (machine s env ks (.eval (.bind false [some n] (.apply a.name [] []) tail.body))) =
        some (machine s env (k::ks) (.eval (.apply a.name [] [])),[]) := liveStep r rfl
    have call : d.step (machine s env (k::ks) (.eval (.apply a.name [] []))) =
        some (machine s env (k::ks) (.args (.prim a.name []) [] []),[]) := liveStep r rfl
    have zero : ([] : List UInt256).length = a.rule.op.popArity := by cases a <;> rfl
    obtain ⟨hi,values,es,get,top,events,status⟩ := a.rule.mirror s pc [] vs r zero
    rw [InputShape.values_nil] at get
    have invoke := nativeStep (d := d) (env := env) (ks := k::ks) r a.rule.enters get top
    have high := scopes enter (scopes call
      (show Segment (language d) _ es _ from ⟨0,Steps.one invoke⟩))
    obtain ⟨commute,preserved⟩ := readMemory a (raw s pc vs) mem
    have low := lowStep rd (instruction rd site (argLength vals ▸ cap))
    rw [instructionEvents rd site,quiet, List.nil_append] at low
    change operationEvents a.op (raw s pc vs) (runOp a.op (raw s pc vs) none) ++
      observeExit (runOp a.op (raw s pc vs) none) = es at events
    rw [quiet,List.nil_append] at events
    change reference.step (raw lowState pc vs) = some
      (runOp a.op {raw s pc vs with memory := mem} none,
       observeExit (runOp a.op {raw s pc vs with memory := mem} none)) at low
    rw [commute,show observeExit {runOp a.op (raw s pc vs) none with memory := mem} = es from events] at low
    rcases status with done|⟨value,rfl,arrived,r'⟩
    · exact Open.join ⟨0,Steps.one low⟩ high (Open.done done.1 done.2)
    · change runOp a.op (raw s pc vs) none = raw hi (pc+1) (value :: vs) at arrived
      rw [arrived] at low preserved
      change hi.memory = s.memory at preserved
      have bind : d.step (machine hi env (k::ks) (.values [.uint value])) =
          some (machine hi ((n,.uint value)::env) (.pop 1::ks) (.eval tail.body),[]) := liveStep r' rfl
      have h' : Holds src hi.memory env i mem := preserved.symm ▸ h
      exact Open.join ⟨0,Steps.one low⟩ high
        (Open.before (r'.raw (pc+1) (value::vs)).live bind
          (tail.closes d hi _ _ _ mem r' (pushLocal free vals) (h'.extend keeps _) sc
            (Immutable.Boundary.extend inside [(n,.uint value)])))

end Decompiler.High.Flow.Packed
