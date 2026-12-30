import Decompiler.High.Simplify.Simulation
import Decompiler.High.Flow.Steps

/-!
A pure expression may still be partial. The small-step characterization
below covers both a returned value and a stuck primitive, without a
totality assumption on `pureValues`. Only local reads, literals and
single-result *language* primitives can move. A buffer snapshot or an
environmental sample is never a replayable expression.
-/
namespace Decompiler.High.Simplify
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow

private def fromSignature (op : String) (fs : List Field) : Bool :=
  ((pureTypes op fs).map (fun t => t.2.length)) == some 1

/-- The frequent closed signatures reduce in the kernel. This saves the
    allocation of names, input lists and primitive closures on each pass.
    Packed operations share the language's layout check. All other
    unlisted name and field combinations consult the language directly. -/
private def specialize : (op : String) → (fs : List Field) → {v : Bool // v = fromSignature op fs}
  | "+", [] | "unpack_bytes", [.uint 256] | "unpack_bytes", [.uint 8]
  | "slice_zero_padded", [] | "-", []
  | "overlay", [] | "pack_bytes", [.uint 256] | "pack_bytes", [.uint 8]
  | "cast", [.address] | "cast", [.uint 160] | "cast", [.uint 112] | "cast", [.uint 224]
  | "abi.error_words_window", [] | "abi.error_copy_window", [] | "buffer.view", []
  | "!=", [] | "==", [] | "<", [] | ">=", [] | ">", [] | "<=", []
  | "<<", [] | ">>", [] | "*", [] | "/", [] | "%", [] | "&", [] | "|", [] | "^", []
  | "evm.keccak256", [] | "slice", [] | "bool.word", [] | "!", [] => ⟨true,rfl⟩
  | "abi.packed_store", fs | "abi.packed_window", fs =>
    if valid : PackedWindow.valid fs then
      ⟨true,by
        conv => rhs; unfold fromSignature pureTypes valueSignature; enter [1,2,2]; whnf
        rw [valid]; rfl⟩
    else ⟨fromSignature _ fs,rfl⟩
  | "evm.iszero", [] | "evm.not", [] | "evm.exp", [] | "evm.byte", []
  | "slot.mapping", [] | "slot.array", [] | "storage.bytes_length", []
  | "abi.dynamic_size", [] | "abi.ceil32", []
  | "bytes.zeros", [] | "byte_at", [] | "with_byte", [] => ⟨true,rfl⟩
  -- Even a single-result native read has no pure signature.
  | "revert", [] | "invalid", [] | "return", [] | "stop", []
  | "evm.returndatasize", [] | "evm.returndata", [] | "evm.gas", []
  | "abi.head", [] | "abi.element", [] | "abi.field", []
  | "evm.calldata", [] | "evm.calldatasize", [] | "evm.calldataload", [] | "evm.code", []
  | "evm.extcodesize", [] | "evm.extcodehash", [] | "evm.balance", []
  | "evm.callvalue", [] | "evm.caller", [] | "evm.timestamp", [] | "evm.address", []
  | "evm.sload", [] | "evm.sstore", [] | "evm.tload", [] | "evm.tstore", []
  | "evm.call_into", [] | "evm.staticcall_into", [] | "evm.delegatecall_into", [] | "evm.callcode_into", []
  | "evm.call", [] | "evm.staticcall", [] | "evm.delegatecall", [] | "evm.callcode", []
  | "evm.emit0", [] | "evm.emit1", [] | "evm.emit2", [] | "evm.emit3", [] | "evm.emit4", []
  | "resource.paid_words", [] => ⟨false,rfl⟩
  | op,fs => ⟨fromSignature op fs,rfl⟩

def unaryOutput (op : String) (fs : List Field) : Bool := (specialize op fs).val

theorem unaryOutput_eq (op : String) (fs : List Field) :
    unaryOutput op fs = (((pureTypes op fs).map (fun t => t.2.length)) == some 1) :=
  (specialize op fs).property

theorem single_value {op fs vs result} (kind : unaryOutput op fs = true)
    (ok : pureValues op fs vs = some result) : ∃ v, result = [v] := by
  rw [unaryOutput_eq] at kind
  unfold pureTypes valueSignature at kind
  unfold pureValues valueEval at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨item,same,_,_,vals,_,_,out,final⟩ := ok
  rw [same] at kind
  simp [guard] at out
  cases final
  simp [out] at kind
  exact List.length_eq_one_iff.mp kind

mutual
/-- `limit` excludes any local which the continuation could shadow. -/
def admissible (buffer : Bool) (limit : Nat) : Expr → Bool
  | .buffer => buffer
  | .literal _ => true
  | .var n => n < limit
  | .apply op fs es => unaryOutput op fs && admissibleList buffer limit es
  | _ => false
termination_by structural e => e

def admissibleList (buffer : Bool) (limit : Nat) : List Expr → Bool
  | [] => true
  | a::as => admissible buffer limit a && admissibleList buffer limit as
termination_by structural es => es
end

def oneValue (op : String) (fs : List Field) (vs : List Scalar) : Option Scalar := do
  let [v] ← pureValues op fs vs | none
  return v

mutual
def readTerm (image : Option Scalar) (env : Locals) : Expr → Option Scalar
  | .buffer => image
  | .literal v => some v
  | .var n => env.lookup n
  | .apply op fs es => (readTerms image env es).bind (oneValue op fs)
  | _ => none
termination_by structural e => e

def readTerms (image : Option Scalar) (env : Locals) : List Expr → Option (List Scalar)
  | [] => some []
  | a::as => do return (← readTerm image env a)::(← readTerms image env as)
termination_by structural es => es
end


abbrev simple := admissible false
abbrev simpleList := admissibleList false
abbrev compute := readTerm none
abbrev computeList := readTerms none

def image (s : State) (allow : Bool) : Option Scalar :=
  if allow then some (.bytes s.memory.data.toList) else none

theorem step_live {d : Document} {s : State} {env ks c}
    (live : s.isDone = false) :
    d.step (machine s env ks c) = transition d (machine s env ks c) :=
  ite_eq_right (Bool.eq_false_iff.mp live)

def Arrives (d : Document) (x : Machine) (outcome : Option Machine) : Prop :=
  match outcome with
  | none => ∃ y, Silent d x y ∧ y.done = false ∧ d.step y = none
  | some y => Silent d x y

private theorem Arrives.before {d : Document} {x y z} (one : d.step x = some (y,[]))
    (rest : Arrives d y z) : Arrives d x z := by
  cases z with
  | some => exact (Silent.one one).then rest
  | none =>
    obtain ⟨t,steps,live,stuck⟩ := rest
    exact ⟨t,(Silent.one one).then steps,live,stuck⟩

private theorem Arrives.chain {α : Type} {d : Document} {x z} {f : α → Machine} {value : Option α}
    (first : Arrives d x (value.map f))
    (second : ∀ v, value = some v → Arrives d (f v) z)
    (failed : value = none → z = none) : Arrives d x z := by
  cases value with
  | none => exact (failed rfl).symm ▸ first
  | some a =>
    have reached : Silent d x (f a) := first
    have next := second a rfl
    cases z with
    | some => exact reached.then next
    | none =>
      obtain ⟨t,steps,live,stuck⟩ := next
      exact ⟨t,reached.then steps,live,stuck⟩

private theorem calculate {op fs} {d : Document} {s env ks} (live : State.isDone s = false)
    (unary : unaryOutput op fs = true) (args : List Scalar) :
    Arrives d (machine s env ks (.args (.prim op fs) args.reverse []))
      ((oneValue op fs args).map fun v => machine s env ks (.values [v])) := by
  cases typed : pureTypes op fs with
  | none => simp [unaryOutput_eq,typed] at unary
  | some shape =>
    have step : d.step (machine s env ks (.args (.prim op fs) args.reverse [])) = (do
        let vs ← pureValues op fs args
        some (machine s env ks (.values vs),[])) := by
      rw [step_live live]
      simp only [transition]
      rw [List.reverse_reverse]
      change (match pureTypes op fs with
        | some _ => _
        | none => _) = _
      rw [typed]; rfl
    cases value : pureValues op fs args with
    | none =>
      rw [value] at step
      rw [oneValue,value]
      exact ⟨_,⟨0,.nil _⟩,live,step⟩
    | some vs =>
      obtain ⟨v,rfl⟩ := single_value unary value
      rw [value] at step
      rw [oneValue,value]
      exact Silent.one step

mutual
theorem evaluateWith (allow : Bool) {limit : Nat} {d : Document} {s : State} (env : Locals) (ks : List Kont)
    (live : s.isDone = false) (e : Expr) (ok : admissible allow limit e = true) :
    Arrives d (machine s env ks (.eval e)) ((readTerm (image s allow) env e).map fun v => machine s env ks (.values [v])) := by
  cases e <;> try contradiction
  case buffer =>
    have h : allow = true := ok
    subst allow
    apply Silent.one; rw [step_live live]; rfl
  case literal =>
    rw [readTerm]
    apply Silent.one; rw [step_live live]; rfl
  case var n =>
    rw [readTerm]
    have step : d.step (machine s env ks (.eval (.var n))) = (do
        let v ← env.lookup n
        some (machine s env ks (.values [v]),[])) := by rw [step_live live]; rfl
    cases found : env.lookup n with
    | none =>
      rw [found] at step
      exact ⟨_,⟨0,.nil _⟩,live,step⟩
    | some v =>
      rw [found] at step
      exact Silent.one step
  case apply op fs es =>
    obtain ⟨kind,args⟩ := Bool.and_eq_true _ _ |>.mp ok
    rw [readTerm]
    have init : d.step (machine s env ks (.eval (.apply op fs es))) =
        some (machine s env ks (.args (.prim op fs) [] es),[]) := by rw [step_live live]; rfl
    apply Arrives.before init
    apply Arrives.chain (evaluateList allow env ks live (.prim op fs) [] es args)
    · intro vs result
      rw [result,List.append_nil]
      exact calculate live kind vs
    · intro bad
      rw [bad]; rfl
termination_by structural e

theorem evaluateList (allow : Bool) {limit : Nat} {d : Document} {s : State} (env : Locals) (ks : List Kont)
    (live : s.isDone = false) (t : Target) (rev : List Scalar) (es : List Expr) (ok : admissibleList allow limit es = true) :
    Arrives d (machine s env ks (.args t rev es))
      ((readTerms (image s allow) env es).map fun vs => machine s env ks (.args t (vs.reverse ++ rev) [])) := by
  cases es with
  | nil => exact ⟨0,.nil _⟩
  | cons e es =>
    obtain ⟨x,xs⟩ := Bool.and_eq_true _ _ |>.mp ok
    let k := Kont.collect t rev es
    have begin : d.step (machine s env ks (.args t rev (e::es))) =
        some (machine s env (k::ks) (.eval e),[]) := by rw [step_live live]; rfl
    rw [readTerms]
    apply Arrives.before begin
    apply Arrives.chain (evaluateWith allow env (k::ks) live e x)
    · intro v read
      have collect : d.step (machine s env (k::ks) (.values [v])) =
          some (machine s env ks (.args t (v::rev) es),[]) := by rw [step_live live]; rfl
      apply Arrives.before collect
      have tail := evaluateList allow (d := d) env ks live t (v::rev) es xs
      rw [read]
      cases gets : readTerms (image s allow) env es <;> simpa [gets] using tail
    · intro bad; rw [bad]; rfl
termination_by structural es
end

theorem evaluate {limit : Nat} {d : Document} {s : State} (env : Locals) (ks : List Kont)
    (live : s.isDone = false) (e : Expr) (ok : simple limit e = true) :
    Arrives d (machine s env ks (.eval e)) ((compute env e).map fun v => machine s env ks (.values [v])) :=
  evaluateWith false env ks live e ok

theorem replay {limit : Nat} {d : Document} {s : State} {env e v}
    (live : s.isDone = false) (ok : simple limit e = true) (read : compute env e = some v)
    (ks : List Kont) : Segment (language d) (machine s env ks (.eval e)) []
      (machine s env ks (.values [v])) := by
  have path := evaluate (d := d) env ks live e ok
  rw [read] at path
  obtain ⟨n,steps⟩ := path
  cases n with
  | zero => cases steps
  | succ m => exact ⟨m,steps⟩

end Decompiler.High.Simplify
