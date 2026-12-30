import Decompiler.High.Track.LogWindowNative

namespace Decompiler.High.Track.Erase.LogWindow
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open EvmLang.Pure (Kind ScalarKind)
open private EvmLang.High.invoke EvmLang.High.operation EvmLang.High.nativeInputs
  EvmLang.High.stage EvmLang.High.unstage from EvmLang.Native
open private Decompiler.High.Track.stageView Decompiler.High.Track.collectLog
  Decompiler.High.Track.readyLog from Decompiler.High.Track.Log

inductive Tag where | zero | one | two | three | four

def Tag.emit : Tag → String
  | .zero => "evm.emit0" | .one => "evm.emit1" | .two => "evm.emit2"
  | .three => "evm.emit3" | .four => "evm.emit4"

def Tag.log : Tag → String
  | .zero => "evm.log0" | .one => "evm.log1" | .two => "evm.log2"
  | .three => "evm.log3" | .four => "evm.log4"

def tag? : String → Option Tag
  | "evm.emit0" => some .zero | "evm.emit1" => some .one | "evm.emit2" => some .two
  | "evm.emit3" => some .three | "evm.emit4" => some .four
  | _ => none

def Tag.op : Tag → Operation.LogOp
  | .zero => ⟨0⟩ | .one => ⟨1⟩ | .two => ⟨2⟩ | .three => ⟨3⟩ | .four => ⟨4⟩

private def numeric (k : Tag) (vs : List Scalar) :=
  List.replicate k.op.topics.val Kind.number == vs.map ScalarKind

private theorem dispatch (k : Tag) :
    EntersPrimitive k.emit ∧ EntersPrimitive k.log ∧
    EvmLang.High.operation k.emit = some (.Log k.op) ∧
    EvmLang.High.operation k.log = some (.Log k.op) ∧
    EvmLang.High.nativeInputs k.emit (.Log k.op) = .view :: List.replicate k.op.topics.val .number ∧
    EvmLang.High.nativeInputs k.log (.Log k.op) = .bytes :: List.replicate k.op.topics.val .number ∧
    (∀ a s, native k.emit a s = EvmLang.High.invoke k.emit a s) ∧
    (∀ a s, native k.log a s = EvmLang.High.invoke k.log a s) := by
  cases k <;> exact ⟨by intro _ _ _ _ _; rfl,by intro _ _ _ _ _; rfl,rfl,rfl,rfl,rfl,
    fun _ _ => rfl,fun _ _ => rfl⟩

variable {src : ByteArray} {d : Document} {s : State} {m : ByteArray} {x : Locals}
  {a b : List Kont} {p n : UInt256} {vs : List Scalar}

private def recorded (k : Tag) (input out : State) :=
  collect (.Log k.op) out (operationEvents (.Log k.op) input out ++ observeExit out)

private theorem source (k : Tag) (r : Ready src s) (p n : UInt256) (vs : List Scalar) :
    native k.emit (.view p n::vs) s =
      if numeric k vs then
        let input := borrowed s p n (vs.filterMap Scalar.numeric)
        recorded k input (applyOperation (.Log k.op) input)
      else none := by
  obtain ⟨_,_,op,_,kinds,_,act,_⟩ := dispatch k
  rw [act]
  unfold EvmLang.High.invoke numeric
  have top : s.callStack.isEmpty = true := by simp [r.top]
  have live : s.isRunning = true := by simp [State.isRunning,r.running]
  by_cases good : (List.replicate k.op.topics.val Kind.number == vs.map ScalarKind) = true
  · simp [op,kinds,guard,top,live,ScalarKind,good,
      Decompiler.High.Track.stageView k.op p n good]
    rfl
  · simp [op,kinds,guard,top,live,ScalarKind,good]

private theorem target (k : Tag) (r : Ready src s) (data : ByteArray)
    (size : data.size = n.toNat) (good : numeric k vs = true) :
    native k.log (.bytes data.data.toList::vs) s =
      let input := staged s data n (vs.filterMap Scalar.numeric)
      recorded k input (EvmLang.High.unstage s (applyOperation (.Log k.op) input)) := by
  obtain ⟨_,_,_,op,_,kinds,_,act⟩ := dispatch k
  rw [act]
  unfold EvmLang.High.invoke
  unfold numeric at good
  simp [op,kinds,guard,r.top,State.isRunning,r.running,ScalarKind,good,stageBytes k.op data n size good]
  rfl

/-- Returning operations discard the scratch operands. A terminal
    exception may have a different private stack, but keeps the same
    halt, remaining gas, return data, world and ordered events. -/
theorem action (k : Tag) (r : Ready src s) (m data : ByteArray) (vs : List Scalar)
    (size : data.size = n.toNat) (funded : Covered s.activeWords.toNat p.toNat n.toNat)
    (window : MachineState.readPadded s.memory p.toNat n.toNat = data)
    (next : ∀ {t}, Ready src t →
      Run d (machine t x a (.values [.unit])) (machine (changeMemory t m) x b (.values [.unit]))) :
    Run d (machine s x a (.args (.prim k.emit []) (.view p n::vs).reverse []))
      (machine (changeMemory s m) x b (.args (.prim k.log []) (.bytes data.data.toList::vs).reverse [])) := by
  have left := source k r p n vs
  cases good : numeric k vs with
  | false =>
    rw [good,ite_eq_right (by decide : ¬false = true)] at left
    refine Run.stuck r.live (ready r m).live ?_
    apply liveStep r
    rw [(dispatch k).1,List.reverse_reverse,left]
    rfl
  | true =>
    rw [good,ite_eq_left rfl] at left
    have right := target k (ready r m) data size good
    let topics := vs.filterMap Scalar.numeric
    let input := borrowed s p n topics
    let other := staged s data n topics
    let t := applyOperation (.Log k.op) input
    let u := applyOperation (.Log k.op) other
    obtain ⟨top,words,env,eq⟩ := operationFrame k.op s data p n topics r.top funded size window
    change t.callStack = [] at top
    change t.activeWords = _ at words
    change t.executionEnv = _ at env
    change u = {t with stack := u.stack, memory := data, activeWords := temporary data} at eq
    have topU : u.callStack = [] := by rw [eq]; exact top
    let resumed := {t with memory := m, stack := u.stack}
    have restored : EvmLang.High.unstage (changeMemory s m) u = resumed := by
      rw [EvmLang.High.unstage,topU]
      change {u with memory := m, activeWords := s.activeWords,callStack := []} = _
      rw [← top,eq,← words]
    change native _ _ _ = recorded k input t at left
    change native _ _ _ = recorded k other (EvmLang.High.unstage (changeMemory s m) u) at right
    rw [restored] at right
    unfold recorded at left right
    have topR : resumed.callStack = [] := top
    rw [Decompiler.High.Track.collectLog _ _ _ top] at left
    rw [Decompiler.High.Track.collectLog _ _ _ topR,
      show resumed.isRunning = t.isRunning from rfl] at right
    cases active : t.isRunning with
    | false =>
      rw [active,ite_eq_right (by decide : ¬false = true)] at left right
      have done : t.isDone = true := by simp [State.isDone,State.isHalted,top,active]
      exact Run.step (nativeStep r (dispatch k).1 left top)
        (nativeStep (ready r m) (dispatch k).2.1 right topR) (Run.endAt done done)
    | true =>
      rw [active,ite_eq_left rfl] at left right
      have ok := Decompiler.High.Track.readyLog r top env active
      exact Run.step (nativeStep r (dispatch k).1 left top)
        (nativeStep (ready r m) (dispatch k).2.1 right topR) (next (ok.raw t.pc []))

end Decompiler.High.Track.Erase.LogWindow
