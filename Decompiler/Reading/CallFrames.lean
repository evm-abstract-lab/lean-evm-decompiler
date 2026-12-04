import Decompiler.Reading.StackFacts

namespace Decompiler.Reading.Operand

open EvmSemantics EVM

private def callPops : Option Operation → Option Nat
  | some (.System .CALL) | some (.System .CALLCODE) => some 7
  | some (.System .STATICCALL) | some (.System .DELEGATECALL) => some 6
  | _ => none

private inductive FrameChange : List Frame → List Frame → Prop
  | same (s) : FrameChange s s
  | push (f s) : FrameChange s (f::s)
  | pop (f s) : FrameChange (f::s) s

private theorem pad_frames (s t : State) : (Osaka.padFinalPush s t).callStack = t.callStack := by
  simp only [Osaka.padFinalPush,Id.run]
  repeat' first | rfl | split

private theorem frame_change {s t : State} (h : Osaka.Step s t) : FrameChange s.callStack t.callStack := by
  obtain ⟨u,h,rfl⟩ := h
  rw [pad_frames]
  cases h with
  | running _ _ step =>
    cases step <;> first | apply FrameChange.same | apply FrameChange.push
  | precompileSuccess => apply FrameChange.same
  | precompileOog => apply FrameChange.same
  | returning step =>
    cases step <;> simp only [*] <;> try apply FrameChange.pop
    simp only [State.resumeCreateSuccess]
    repeat' first | apply FrameChange.pop | split

private def bottom (n : Nat) (stack : List Frame) := stack.drop (stack.length-n)

private theorem bottom_cons (f : Frame) {xs : List Frame} {n : Nat} (below : n ≤ xs.length) :
    bottom n (f::xs) = bottom n xs := by
  simp only [bottom,List.length_cons]
  rw [show xs.length+1-n = (xs.length-n)+1 by omega]
  rfl

private theorem FrameChange.keeps {a b : List Frame} (step : FrameChange a b) {n : Nat}
    (pre : n ≤ a.length) (post : n ≤ b.length) : bottom n a = bottom n b := by
  cases step with
  | same => rfl
  | push f xs => exact (bottom_cons f pre).symm
  | pop f xs => exact bottom_cons f post

/-- An arbitrary child trace up to the first resumption of the caller. This
    includes further external calls, reentry, precompiles and failing children. -/
inductive Inside (depth : Nat) : State → State → Prop
  | nil {s : State} : Inside depth s s
  | cons {s t u : State} (step : Osaka.Step s t) (suspended : depth ≤ t.callStack.length)
      (rest : Inside depth t u) : Inside depth s u

private theorem Inside.keeps {n : Nat} {s t : State} (h : Inside n s t) (start : n ≤ s.callStack.length) :
    bottom n s.callStack = bottom n t.callStack := by
  induction h with
  | nil => rfl
  | cons step depth _ ih => exact ((frame_change step).keeps start depth).trans (ih depth)

private def Opened (s t : State) (n : Nat) : Prop :=
  (t.callStack = s.callStack ∧ (Effect.shift n 1).Describes s.stack t.stack) ∨
  ∃ f, t.callStack = f :: s.callStack ∧ f.stack = s.stack.drop n

set_option maxHeartbeats 3800000 in
private theorem opens {s t : State} {n : Nat} (step : StepRunning s t)
    (call : callPops s.decodedOp = some n) (normal : t.halt = .Running) : Opened s t n := by
  cases step <;> try contradiction
  all_goals try simp only [*] at call
  all_goals try simp [callPops] at call
  all_goals try (subst n; first
    | (apply Or.inr; refine ⟨_,rfl,?_⟩; simp only [*]; rfl)
    | (apply Or.inl; exact ⟨rfl,by simp [Effect.Describes, *]⟩))
  case pushN k data width pos decoded gas cap =>
    simp [State.decodedOp,decoded] at call

/-- A call can fail before opening a child, or can resume after any finite
    nested trace. No assumption about return bytes or the success flag. -/
inductive Continuation (s : State) : State → Prop
  | immediate {t : State} (step : Osaka.Step s t) (same : t.callStack = s.callStack) : Continuation s t
  | resumed {entered done_ t : State} (first : Osaka.Step s entered) (childRunning : entered.halt = .Running) (opened : entered.callStack.length = s.callStack.length+1)
      (nested : Inside (s.callStack.length+1) entered done_)
      (atReturn : done_.callStack.length = s.callStack.length+1) (last : StepReturn done_ t) :
      Continuation s t

private theorem return_suffix {s t : State} {f : Frame} {rest : List Frame} (h : StepReturn s t)
    (cs : s.callStack = f::rest) : ∃ flag, t.stack = flag :: f.stack := by
  cases h <;> simp_all [State.resumeSuccess,State.resumeRevert,State.resumeException,
    State.resumeCreateSuccess,State.resumeCreateRevert,State.resumeCreateException,State.resumeWith]
  repeat' first | exact ⟨_,rfl⟩ | split

private theorem pad_halt (s t : State) : (Osaka.padFinalPush s t).halt = t.halt := by
  simp only [Osaka.padFinalPush,Id.run]
  repeat' first | rfl | split

private theorem pad_suffix (s t : State) : (Osaka.padFinalPush s t).stack.drop 1 = t.stack.drop 1 ∧
    (Osaka.padFinalPush s t).stack.length = t.stack.length := by
  cases stack : t.stack <;> simp only [Osaka.padFinalPush,Id.run,stack]
  all_goals repeat' first | exact ⟨rfl,rfl⟩ | split
  all_goals simp [show (pure t : Id State) = t from rfl,stack]

private theorem opened_step {s t : State} {n : Nat} (op : callPops s.decodedOp = some n)
    (initial : s.halt = .Running) (normal : t.halt = .Running) (step : Osaka.Step s t) : Opened s t n := by
  obtain ⟨u,step,rfl⟩ := step
  rw [pad_halt] at normal
  have raw : Opened s u n := by
    cases step with
    | running _ _ h => exact opens h op normal
    | precompileSuccess => contradiction
    | precompileOog => contradiction
    | returning h => cases h <;> simp_all
  simpa only [Opened,Effect.Describes,pad_frames,(pad_suffix s u).1,(pad_suffix s u).2] using raw

/-- A CALL-family instruction pops its arguments and produces one word in the
    resumed *caller*. The active child's transient operand stack is unrelated. -/
theorem call_suffix {s t : State} {n : Nat} (op : callPops s.decodedOp = some n)
    (initial : s.halt = .Running) (normal : t.halt = .Running) (flow : Continuation s t) :
    (Effect.shift n 1).Describes s.stack t.stack := by
  cases flow with
  | immediate step same =>
    obtain direct | ⟨f,saved,_⟩ := opened_step op initial normal step
    · exact direct.2
    · have impossible := congrArg List.length (same.symm.trans saved)
      simp at impossible
  | resumed first childRunning depth nested atReturn last =>
    obtain ⟨same,_⟩ | ⟨f,saved,words⟩ := opened_step op initial childRunning first
    · rw [same] at depth
      omega
    · have same := nested.keeps (Nat.le_of_eq depth.symm)
      simp only [bottom,depth,atReturn,Nat.sub_self,List.drop_zero] at same
      obtain ⟨flag,out⟩ := return_suffix last (same.symm.trans saved)
      simp [Effect.Describes,out,words]

def callAt (image : ByteArray) (pc : Nat) : Option Nat :=
  (Decode.decodeAt image pc).bind fun (o,_) =>
    if o.availableInFork .Osaka then callPops (some o) else none

def callerAtPC (image : ByteArray) (pc : Nat) : Effect :=
  match callAt image pc with
  | some n => .shift n 1
  | none => atPC image pc

private theorem callAt_state (s : State) (fork : s.fork = .Osaka) :
    callAt s.executionEnv.code s.pc.toNat = callPops s.decodedOp := by
  cases dec : Decode.decodeAt s.executionEnv.code s.pc.toNat with
  | none => simp [callAt,State.decodedOp,State.decoded,dec,callPops]
  | some pair =>
    obtain ⟨o,imm⟩ := pair
    cases avail : o.availableInFork .Osaka <;>
      simp [callAt,State.decodedOp,State.decoded,dec,fork,avail,callPops]

/-- Normal continuation of one instruction as seen from its caller. -/
inductive FrameInstruction (s t : State) : Prop where
  | localStep (kind : callAt s.executionEnv.code s.pc.toNat = none) (step : Osaka.Step s t)
  | callStep {n : Nat} (kind : callAt s.executionEnv.code s.pc.toNat = some n)
      (flow : Continuation s t)

theorem caller_effect_sound {s t : State} (fork : s.fork = .Osaka) (running : s.halt = .Running)
    (normal : t.halt = .Running) (step : FrameInstruction s t) :
    (callerAtPC s.executionEnv.code s.pc.toNat).Describes s.stack t.stack := by
  cases step with
  | localStep kind step => simpa [callerAtPC,kind] using atPC_sound fork running step normal
  | callStep kind flow =>
    have call := (callAt_state s fork).symm.trans kind
    simpa [callerAtPC,kind] using call_suffix call running normal flow

/-- A certificate only describes successful executions of this exact sequence
    of physical PCs. Faults and entering the last PC independently have no such
    prefix. No CFG candidate is a premise of an instruction transfer. -/
inductive Prefix (image : ByteArray) : List Nat → State → State → Prop where
  | nil (s) : Prefix image [] s s
  | cons {s t u pc pcs} (code : s.executionEnv.code = image) (loc : s.pc.toNat = pc)
      (fork : s.fork = .Osaka) (running : s.halt = .Running) (normal : t.halt = .Running)
      (step : FrameInstruction s t) (rest : Prefix image pcs t u) : Prefix image (pc::pcs) s u

theorem prefix_sound {image : ByteArray} {pcs : List Nat} {s t : State} (path : Prefix image pcs s t)
    {a : Facts} (h : Models a s.stack) :
    Models (pcs.foldl (fun f pc => advance (callerAtPC image pc) f) a) t.stack := by
  induction path generalizing a with
  | nil => exact h
  | cons code loc fork running normal step _ ih =>
    exact ih (advance_sound h (code ▸ loc ▸ caller_effect_sound fork running normal step))

end Decompiler.Reading.Operand
