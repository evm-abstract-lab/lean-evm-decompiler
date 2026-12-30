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

theorem readMemory (a : Read) (s : State) (mem : ByteArray) :
    runOp a.op {s with memory := mem} none = {runOp a.op s none with memory := mem} ∧
    (runOp a.op s none).memory = s.memory := by
  unfold runOp
  dsimp only
  by_cases h : Gas.baseCost .Osaka a.op ≤ s.gasAvailable
  · rw [dite_eq_left h,dite_eq_left h]
    cases a <;> exact ⟨rfl,rfl⟩
  · rw [dite_eq_right h,dite_eq_right h]
    exact ⟨rfl,rfl⟩

private theorem quiet (a : Read) (s t : State) : operationEvents a.op s t = [] := by
  cases a <;> rfl

/-- These instructions return zero-extended account addresses. Reusing
    that bound never replaces the actual read or its gas check. -/
def addressRead : Read → Bool
  | .address | .caller | .origin | .coinbase => true
  | _ => false

def readArg (a : Read) (n : Nat) : Arg :=
  if addressRead a then .bounded n 0 (2^160) else .local n

private theorem addressFits (a : AccountAddress) : a.toUInt256.toNat < 2^160 :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ UInt256.size) a.isLt

private theorem readValue (a : Read) {s hi : State} {pc vs v} (running : hi.halt = .Running)
    (ok : runOp a.op (raw s pc vs) none = raw hi (pc+1) (v::vs)) : a.value hi = v := by
  unfold runOp at ok
  dsimp only at ok
  split at ok
  · have stack := congrArg (fun t : State => t.stack) ok
    have eq : a.value s :: vs = v :: vs := by cases a <;> exact stack
    have observed := congrArg (fun t : State => a.value t) ok
    have same : a.value s = a.value hi := by cases a <;> exact observed
    exact same.symm.trans (List.cons.inj eq).1
  · have halt := congrArg (fun t : State => t.halt) ok
    change HaltKind.Exception .OutOfGas = hi.halt at halt
    rw [running] at halt
    contradiction

private theorem readArgs (a : Read) {env args vs n s v} (free : Fresh n args)
    (vals : arguments env args = some vs) (eq : a.value s = v) :
    arguments ((n,.uint v)::env) (readArg a n::args) = some (v::vs) := by
  unfold readArg
  split
  · rename_i isAddr
    have fits : v.toNat < 2^160 := by
      rw [← eq]
      cases a <;> try contradiction
      all_goals exact addressFits _
    have range : Arg.word ((n,.uint v)::env) (.bounded n 0 (2^160)) = some v :=
      Arg.bounded_word.mpr ⟨by simp [List.lookup],Nat.zero_le _,fits⟩
    rw [arguments_cons,range,arguments_extend free,vals]; rfl
  · exact pushLocal free vals

/-- Keep the exact sampled value available to the immediately following
    proof. This includes the length of a child result before it is copied. -/
def sampleWith {src pc i b} (a : Read) (site : Valid src pc a.op none) (args : List Arg)
    (cap : args.length + a.op.pushArity ≤ 1024 + a.op.popArity)
    (n : Nat) (free : Fresh n args) (keeps : Fresh n i.live) (safe : b.floor ≤ n)
    (body : EvmLang.High.Expr)
    (resumeAt : ∀ {port} d s env ks vs mem, Ready src s →
      arguments env (readArg a n::args) = some vs → Holds src s.memory env i mem →
      (readArg a n).word env = some (a.value s) →
      ∀ sc : Scope src port d, b.accepts sc env ks →
        Open d sc.cut (raw {s with memory := mem} (pc+1) vs) (machine s env ks (.eval body))) :
    Suffix src pc args i b where
  body := .bind false [some n] (.apply a.name [] []) body
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    let lowState := {s with memory := mem}
    have rd : Ready src lowState := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
    let k := Kont.bind [some n] body
    have enter : d.step (machine s env ks (.eval (.bind false [some n] (.apply a.name [] []) body))) =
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
          some (machine hi ((n,.uint value)::env) (.pop 1::ks) (.eval body),[]) := liveStep r' rfl
      have h' : Holds src hi.memory env i mem := preserved.symm ▸ h
      have valueEq := readValue a r'.running arrived
      have all := readArgs a free vals valueEq
      have sampled : (readArg a n).word ((n,.uint value)::env) = some (a.value hi) := by
        rw [valueEq]
        rw [arguments_cons] at all
        cases getWord : (readArg a n).word ((n,.uint value)::env) <;> simp [getWord,arguments_extend free,vals] at all
        exact congrArg some (List.cons.inj all).1
      exact Open.join ⟨0,Steps.one low⟩ high
        (Open.before (r'.raw (pc+1) (value::vs)).live bind
          (resumeAt d hi _ _ _ mem r' all (h'.extend keeps _) sampled sc
            (Immutable.Boundary.push inside (.uint value) safe)))

def sample {src pc i b} (a : Read) (site : Valid src pc a.op none) (args : List Arg)
    (cap : args.length + a.op.pushArity ≤ 1024 + a.op.popArity)
    (n : Nat) (free : Fresh n args) (keeps : Fresh n i.live) (safe : b.floor ≤ n)
    (tail : Suffix src (pc+1) (readArg a n::args) i b) : Suffix src pc args i b :=
  sampleWith a site args cap n free keeps safe tail.body
    (fun d s env ks vs mem r vals h _ => tail.closes d s env ks vs mem r vals h)

/-- The same read proof also applies to an empty pending image. Its
    unsigned bound remains available across unrelated later effects. -/
def direct {src pc port} (a : Read) (site : Valid src pc a.op none) (args : List Arg)
    (cap : args.length + a.op.pushArity ≤ 1024 + a.op.popArity)
    (n : Nat) (free : Fresh n args) (safe : floor port ≤ n)
    (tail : Region src (pc+1) (readArg a n::args) port) : Region src pc args port :=
  resume (sample a site args cap n free (by simp [Fresh,Image.live]) safe {
    body := tail.body
    closes := by
      intro p d s env ks vs mem r vals h sc inside
      obtain ⟨rfl,ok⟩ := inside
      cases h
      exact tail.closes d s env ks vs r vals sc ok })

end Decompiler.High.Flow.Packed
