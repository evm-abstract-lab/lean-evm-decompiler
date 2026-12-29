import Decompiler.High.Flow.Child

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

inductive Message where | call | callcode | delegate | staticCall
  deriving Repr, DecidableEq

def Message.op : Message → Operation
  | .call => .CALL | .callcode => .CALLCODE | .delegate => .DELEGATECALL | .staticCall => .STATICCALL

def Message.name : Message → String
  | .call => "evm.call_into" | .callcode => "evm.callcode_into"
  | .delegate => "evm.delegatecall_into" | .staticCall => "evm.staticcall_into"

def Message.ofOp : Operation → Option Message
  | .CALL => some .call | .CALLCODE => some .callcode | .DELEGATECALL => some .delegate
  | .STATICCALL => some .staticCall | _ => none

def resultValues (s : State) (v : UInt256) : List Scalar :=
  [.boolean (v.toNat != 0),.bytes s.returnData.data.toList]

private theorem Message.nestedStep (k : Message) (s : State) (openFrame : s.callStack.isEmpty = false) :
    nested k.name s = collect k.op (Osaka.next s) (observe s (Osaka.next s)) := by
  cases s with
  | mk w pc stack count halt frames =>
    cases frames with
    | nil => contradiction
    | cons => cases k <;> rfl

private theorem keepChild (k : Message) (s : State) (es : List Event) (openFrame : s.callStack.isEmpty = false) :
    collect k.op s es = some (s,[],es) := by simp [collect,openFrame]

theorem collectFlag (k : Message) (s : State) (v : UInt256) (es : List Event)
    (stack : s.stack = [v]) (top : s.callStack = []) (running : s.halt = .Running) :
    collect k.op s es = some ({s with stack := []},resultValues s v,es) := by
  cases s; simp only at stack top running; subst_vars; cases k <;> rfl

private theorem childStep {d : Document} {s env ks name result}
    (live : s.isDone = false)
    (advance : afterNative (machine s env ks (.child name)) name (nested name s) = result) :
    d.step (machine s env ks (.child name)) = result := by
  unfold Document.step
  rw [ite_eq_right (Bool.eq_false_iff.mp (show (machine s env ks (.child name)).done = false from live))]
  exact advance

/-- Match any nested execution one physical transition at a time. A child
    can call back into the parent, fail, exhaust gas, or run indefinitely.
    The continuation receives its success bit and exact immutable return data. -/
theorem Message.child {cut} (k : Message) (d : Document) (f : Frame) (loPC hiPC : UInt256)
    (rest : List UInt256) (env : Locals) (ks : List Kont) (call : f.createAddr = none)
    (resume : ∀ s : State, s.executionEnv = f.executionEnv → s.halt = .Running → s.callStack = [] →
      (∃ out, s.memory = State.writeReturn f.memory out f.retOffset f.retSize) →
      ∀ v : UInt256, (v = 0 ∨ v = 1) →
        Open d cut (raw s loPC (v::rest)) (machine s env ks (.values (resultValues s v))))
    (initial : State) :
    Open d cut (appendFrames initial [parent f loPC rest])
      (machine (appendFrames initial [parent f hiPC []]) env ks (.child k.name)) := by
  let left := parent f loPC rest
  let right := parent f hiPC []
  let rel := fun (x : State) (y : Machine) =>
    Open d cut x y ∨ ∃ c, x = appendFrames c [left] ∧ y = machine (appendFrames c [right]) env ks (.child k.name)
  refine ⟨rel,?_,.inr ⟨initial,rfl,rfl⟩⟩
  rintro x y (known|⟨c,rfl,rfl⟩)
  · rcases Open.aligned x y known with done|⟨es,u,v,l,h,t⟩
    · exact .inl done
    · exact .inr ⟨es,u,v,l,h,.inl t⟩
  have lowLive := appendedLive c left
  have hiLive := appendedLive c right
  have openFrame (t : State) (g : Frame) : (appendFrames t [g]).callStack.isEmpty = false := by simp [appendFrames]
  let lo := appendFrames c [left]
  let hi := appendFrames c [right]
  let ev := observe lo (Osaka.next lo)
  have low : reference.step lo = some (Osaka.next lo,ev) := by simp [reference,lo,lowLive,ev]
  by_cases live : c.isDone = false
  · let n := Osaka.next c
    have l := next_append c [left] live
    have h := next_append c [right] live
    have events : observe hi (Osaka.next hi) = ev := by
      change observe (appendFrames c [right]) _ = observe (appendFrames c [left]) _
      rw [l,h,observe_append c n right left live]
    have upper : d.step (machine hi env ks (.child k.name)) =
        some (machine (appendFrames n [right]) env ks (.child k.name),ev) := by
      apply childStep hiLive
      rw [k.nestedStep hi (openFrame c right),events]
      change afterNative _ _ (collect k.op (Osaka.next (appendFrames c [right])) ev) = _
      rw [h,keepChild k _ ev (openFrame n right)]
      simp [afterNative,appendFrames]
    refine .inr ⟨ev,_,_,⟨0,Steps.one low⟩,⟨0,Steps.one upper⟩,.inr ⟨n,l,rfl⟩⟩
  · have ended : c.isDone = true := by cases t : c.isDone <;> simp_all
    have finished : c.isRunning = false ∧ c.callStack = [] := by
      simpa [State.isDone,State.isHalted] using ended
    obtain ⟨v,flag,l,words,_,environment,running,top,events⟩ := resume_parent c f loPC hiPC rest finished.1 finished.2 call
    let t := Osaka.next hi
    let res := {t with stack := []}
    have upper : d.step (machine hi env ks (.child k.name)) =
        some (machine res env ks (.values (resultValues res v)),ev) := by
      apply childStep hiLive
      rw [k.nestedStep hi (openFrame c right)]
      have event : observe hi t = ev := events.symm
      change afterNative _ _ (collect k.op t (observe hi t)) = _
      rw [event,collectFlag k t v ev words top running]
      simp [afterNative,res,show t.callStack = [] from top,resultValues]
    have returned := returned_memory c right finished.1 finished.2 call
    have linked := resume res environment running top returned v flag
    refine .inr ⟨ev,_,_,⟨0,Steps.one low⟩,⟨0,Steps.one upper⟩,.inl ?_⟩
    change Open d cut (Osaka.next (appendFrames c [parent f loPC rest])) _
    rw [l]
    exact linked

end Decompiler.High.Flow
