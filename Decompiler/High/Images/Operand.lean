import Batteries.Tactic.OpenPrivate
import Decompiler.High.Outline.Payments

/-!
Compare the two operands of a final overlay. Pure arguments terminate
silently or get stuck at the same operation. Reading calldata additionally
consults the current message, whose input is unchanged by an image write.
-/
namespace Decompiler.High.Images.Operand
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Simplify.Arrives.before Decompiler.High.Simplify.Arrives.chain
  Decompiler.High.Simplify.calculate from Decompiler.High.Simplify.Terms

private def Yields (d : Document) (s : State) (x : Locals) (e : Expr) (value : Option Scalar) :=
  ∀ ks, Arrives d (machine s x ks (.eval e)) (value.map fun v => machine s x ks (.values [v]))

private def Gather (d : Document) (s : State) (x : Locals) (args : List Expr)
    (values : Option (List Scalar)) :=
  ∀ ks tag rev, Arrives d (machine s x ks (.args tag rev args))
    (values.map fun vs => machine s x ks (.args tag (vs.reverse ++ rev) []))

def Same (n : Nat) (e f : Expr) : Prop :=
  ∀ (d : Document) (s : State) (x : Locals) (data : Octets), s.isDone = false →
    x.lookup n = some (.bytes data) →
    ∃ value, Yields d (Outline.withMemory s ⟨data.toArray⟩) x e value ∧ Yields d s x f value

private def Args (n : Nat) (es fs : List Expr) : Prop :=
  ∀ (d : Document) (s : State) (x : Locals) (data : Octets), s.isDone = false →
    x.lookup n = some (.bytes data) →
    ∃ values, Gather d (Outline.withMemory s ⟨data.toArray⟩) x es values ∧ Gather d s x fs values

variable {d : Document} {s : State} {x : Locals} {n : Nat}
  {e f : Expr} {es fs : List Expr} {w : Option Scalar} {vs : Option (List Scalar)}

private theorem empty : Args n [] [] := by
  intro d s x data live hit
  exact ⟨some [],fun _ _ _ => ⟨0,.nil _⟩,fun _ _ _ => ⟨0,.nil _⟩⟩

private theorem cons (live : s.isDone = false) (head : Yields d s x e w) (tail : Gather d s x es vs) :
    Gather d s x (e::es) (w.bind fun v => vs.map (List.cons v)) := by
  intro ks tag rev
  let slot := Kont.collect tag rev es
  have first : d.step (machine s x ks (.args tag rev (e::es))) =
      some (machine s x (slot::ks) (.eval e),[]) := by rw [step_live live]; rfl
  apply Decompiler.High.Simplify.Arrives.before first
  apply Decompiler.High.Simplify.Arrives.chain (head (slot::ks))
  · intro v found
    have move : d.step (machine s x (slot::ks) (.values [v])) =
        some (machine s x ks (.args tag (v::rev) es),[]) := by rw [step_live live]; rfl
    apply Decompiler.High.Simplify.Arrives.before move
    have run := tail ks tag (v::rev)
    rw [found]
    cases vs <;> simpa using run
  · intro miss; rw [miss]; rfl

private theorem prepend (head : Same n e f) (tail : Args n es fs) : Args n (e::es) (f::fs) := by
  intro d s x data live hit
  obtain ⟨_,a,b⟩ := head d s x data live hit
  obtain ⟨_,l,r⟩ := tail d s x data live hit
  exact ⟨_,cons (s := Outline.withMemory s ⟨data.toArray⟩) live a l,cons live b r⟩

private theorem call {op fields} (live : s.isDone = false)
    (kind : unaryOutput op fields = true) (args : Gather d s x es vs) :
    Yields d s x (.apply op fields es) (vs.bind (oneValue op fields)) := by
  intro ks
  let t := Target.prim op fields
  have enter : d.step (machine s x ks (.eval (.apply op fields es))) =
      some (machine s x ks (.args t [] es),[]) := by rw [step_live live]; rfl
  apply Decompiler.High.Simplify.Arrives.before enter
  apply Decompiler.High.Simplify.Arrives.chain (args ks t [])
  · intro vals got
    rw [got,List.append_nil]
    exact Decompiler.High.Simplify.calculate live kind vals
  · intro miss; rw [miss]; rfl

private theorem pureCall {op fields} (kind : unaryOutput op fields = true)
    (args : Args n es fs) : Same n (.apply op fields es) (.apply op fields fs) := by
  intro d s x data live hit
  obtain ⟨_,l,r⟩ := args d s x data live hit
  exact ⟨_,call (s := Outline.withMemory s ⟨data.toArray⟩) live kind l,call live kind r⟩

private theorem independent (pure : admissible false 65536 e = true) : Same n e e := by
  intro d s x data live hit
  exact ⟨readTerm none x e,fun ks => evaluateWith false (s := Outline.withMemory s ⟨data.toArray⟩) x ks live e pure,
    fun ks => evaluateWith false x ks live e pure⟩

private theorem image (n : Nat) : Same n .buffer (.var n) := by
  intro d s x data live hit
  let old := Outline.withMemory s ⟨data.toArray⟩
  refine ⟨some (.bytes data),fun ks => Silent.one ?_,fun ks => Silent.one ?_⟩
  · rw [step_live (s := old) live]
    change some (machine old x ks (.values [.bytes data.toArray.toList]),[]) = _
    simp [old]
  · rw [step_live live]
    change (do let v ← x.lookup n; some (machine s x ks (.values [v]),[])) = _
    rw [hit]; rfl

private theorem calldata (live : s.isDone = false) :
    Yields d s x (.apply "evm.calldata" [] [])
      (if s.callStack.isEmpty then some (.bytes s.executionEnv.calldata.data.toList) else none) := by
  intro ks
  let name := "evm.calldata"
  let t := Target.prim name []
  let val := Scalar.bytes s.executionEnv.calldata.data.toList
  have one : d.step (machine s x ks (.eval (.apply name [] []))) =
      some (machine s x ks (.args t [] []),[]) := by rw [step_live live]; rfl
  have two : d.step (machine s x ks (.args t [] [])) =
      some (machine s x ks (if s.callStack.isEmpty then .values [val] else .child name),[]) := by
    rw [step_live live]; rfl
  apply Decompiler.High.Simplify.Arrives.before one
  apply Decompiler.High.Simplify.Arrives.before two
  cases active : s.callStack.isEmpty with
  | true => exact ⟨0,.nil _⟩
  | false =>
    refine ⟨_,⟨0,.nil _⟩,live,?_⟩
    rw [step_live live]
    change afterNative _ name (nested name s) = none
    have absent : nested name s = none := by
      unfold nested
      simp only [active,Bool.not_false]
      rfl
    rw [absent]; rfl

private theorem snapshot (n : Nat) : Same n (.apply "evm.calldata" [] []) (.apply "evm.calldata" [] []) := by
  intro d s x data live _
  exact ⟨_,calldata (s := Outline.withMemory s ⟨data.toArray⟩) live,calldata live⟩

private def payload (n : Nat) : (e : Expr) → Option (PLift (Same n e e))
  | .apply "slice_zero_padded" [] [.apply "evm.calldata" [] [],offset,count] =>
    if valid : admissible false 65536 offset = true ∧ admissible false 65536 count = true then
      some ⟨pureCall (by decide) (prepend (snapshot n) (prepend (independent valid.1)
        (prepend (independent valid.2) empty)))⟩
    else none
  | e => if ok : admissible false 65536 e = true then some ⟨independent ok⟩ else none

def overlay (n : Nat) (offset val : Expr) :
    Option (PLift (Same n (.apply "overlay" [] [.buffer,offset,val])
      (.apply "overlay" [] [.var n,offset,val]))) := do
  let ⟨data⟩ ← payload n val
  if ok : admissible false 65536 offset = true then
    return ⟨pureCall (by decide) (prepend (image n) (prepend (independent ok) (prepend data empty)))⟩
  else none

theorem paths (proof : Same n e f) {data : Octets} (live : s.isDone = false)
    (hit : x.lookup n = some (.bytes data)) (a b : List Kont) :
    ∃ v : Option Scalar,
      Arrives d (machine (Outline.withMemory s ⟨data.toArray⟩) x a (.eval e))
        (v.map fun w => machine (Outline.withMemory s ⟨data.toArray⟩) x a (.values [w])) ∧
      Arrives d (machine s x b (.eval f)) (v.map fun w => machine s x b (.values [w])) := by
  obtain ⟨v,old,new⟩ := proof d s x data live hit
  exact ⟨v,old a,new b⟩

end Decompiler.High.Images.Operand
