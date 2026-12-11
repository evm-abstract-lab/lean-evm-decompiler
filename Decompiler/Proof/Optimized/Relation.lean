import Decompiler.Proof.Optimized.Readback
import EvmIR.Semantics

namespace Decompiler.Proof.Optimized

open EvmSemantics EVM IR

/-- Register materialization and instruction scheduling are implementation
details. The relation retains the exact editable body, every observable EVM
state component, and the editable bodies of all suspended callers. The latter
is needed because a state observation intentionally omits executable IR. -/
structure Related (a : IR.Optimized.Runtime) (b : IR.Runtime) : Prop where
  body : a.body = b.body
  state : a.observe = b.observe
  frames : a.callers.map (·.body) = b.callers.map (·.body)

namespace Related

theorem world {a b} (h : Related a b) : a.world = b.world :=
  congrArg State.toSharedState h.state

theorem pc {a b} (h : Related a b) : a.pc = b.pc :=
  congrArg State.pc h.state

theorem halt {a b} (h : Related a b) : a.halt = b.halt :=
  congrArg State.halt h.state

theorem values {a b} (h : Related a b) : a.values.observe = b.values.observe :=
  congrArg State.stack h.state

theorem callers {a b} (h : Related a b) :
    a.callers.map IR.Optimized.ReturnPoint.observe = b.callers.map IR.ReturnPoint.observe :=
  congrArg State.callStack h.state

theorem callers_length {a b} (h : Related a b) : a.callers.length = b.callers.length := by
  simpa using congrArg List.length h.frames

theorem execLength {a b} (h : Related a b) : a.execLength = b.execLength :=
  congrArg State.execLength h.state

theorem active {a b} (h : Related a b) : a.active = b.active := by
  simp only [IR.Optimized.Runtime.active, IR.Runtime.active, h.body, h.world]

theorem running {a b} (h : Related a b) : a.running = b.running := by
  simp only [IR.Optimized.Runtime.running, IR.Runtime.running, h.halt]
  rfl

theorem done {a b} (h : Related a b) : a.done = b.done := by
  simp only [IR.Optimized.Runtime.done, IR.Runtime.done, h.running]
  have sizes := h.callers_length
  cases ha : a.callers <;> cases hb : b.callers <;> simp_all

end Related

theorem start_related (body : Body) (entry : Invocation) (flow : DefUse) :
    Related (IR.Optimized.Runtime.start body entry flow) (IR.Runtime.start body entry) :=
  ⟨rfl, rfl, rfl⟩

end Decompiler.Proof.Optimized
