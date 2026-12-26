import Decompiler.High.Flow.Primitive
import Decompiler.Proof.Bytes

/-!
Evaluate ordinary typed byte expressions in the actual language machine.
The shared binding holds a complete bytes value. Constructing a new value
and replacing the binding are distinct steps, including on overlapping copies.
-/
namespace Decompiler.High.Flow.Bytes

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

def snapshot (a : ByteArray) : Scalar := .bytes a.data.toList

def Eval (d : Document) (s : State) (env : Locals) (e : Expr) (value : Scalar) : Prop :=
  ∀ ks, Silent d (machine s env ks (.eval e)) (machine s env ks (.values [value]))

def operand : Arg → Operand
  | .literal v => .const v.toNat
  | .local n | .signed n _ | .bounded n .. | .fragment n .. | .choices n _ => .var n

theorem resolve {env a w} (read : Arg.word env a = some w) :
    (operand a).resolve env = some w.toNat := by
  cases a with
  | literal x => cases read; rfl
  | signed id neg =>
    have found := (Arg.signed_word.mp read).1
    simp [operand,Operand.resolve,found,Scalar.numeric]
  | bounded id lo hi =>
    have found := (Arg.bounded_word.mp read).1
    simp [operand,Operand.resolve,found,Scalar.numeric]
  | choices id labels =>
    have found := (Arg.choices_word.mp read).1
    simp [operand,Operand.resolve,found,Scalar.numeric]
  | fragment id bits low =>
    have found := (Arg.fragment_word.mp read).1
    simp [operand,Operand.resolve,found,Scalar.numeric]
  | «local» n =>
    cases h : env.lookup n with
    | none => simp [Arg.word,h] at read
    | some v =>
      cases v <;> simp [Arg.word,h] at read
      subst w
      simp [operand,Operand.resolve,h,Scalar.numeric]

theorem bound (words : Nat) (p n : UInt256) (ok : words < UInt256.size) :
    MachineState.activeWordsAfter words p.toNat n.toNat < UInt256.size := by
  have off : p.toNat < UInt256.size := p.val.isLt
  have size : n.toNat < UInt256.size := n.val.isLt
  have large : 64 < UInt256.size := by decide
  unfold MachineState.activeWordsAfter
  split
  · exact ok
  · simp only [Nat.max_lt]; omega

theorem charged {d : Document} {src s env ks e fee cost words} (r : Ready src s)
    (q : Fee.quote env s.activeWords.toNat fee = some (cost,words)) :
    d.step (machine s env ks (.eval (.meter [fee] e))) =
      some (machine (pay s cost words) env ks (.eval (.meter [] e)),observeExit (pay s cost words)) := by
  apply liveStep r
  change (do let v ← charge env s fee
             some (machine v env ks (.eval (.meter [] e)),observeExit v)) = _
  rw [charge_of_quote q]; rfl

theorem buffer {d src s env} (r : Ready src s) : Eval d s env .buffer (snapshot s.memory) :=
  fun _ => Silent.one (liveStep r rfl)

theorem calldata {d src s env} (r : Ready src s) :
    Eval d s env (.apply "evm.calldata" [] []) (snapshot s.executionEnv.calldata) := by
  intro ks
  have enter : d.step (machine s env ks (.eval (.apply "evm.calldata" [] []))) =
      some (machine s env ks (.args (.prim "evm.calldata" []) [] []),[]) := liveStep r rfl
  exact (Silent.one enter).then (Silent.one (nativeStep (args := []) r (fun _ _ _ _ _ => rfl) rfl r.top))

theorem code {d src s env} (r : Ready src s) :
    Eval d s env (.apply "evm.code" [] []) (snapshot s.executionEnv.code) := by
  intro ks
  have enter : d.step (machine s env ks (.eval (.apply "evm.code" [] []))) =
      some (machine s env ks (.args (.prim "evm.code" []) [] []),[]) := liveStep r rfl
  exact (Silent.one enter).then (Silent.one (nativeStep (args := []) r (fun _ _ _ _ _ => rfl) rfl r.top))

theorem returndata {d src s env} (r : Ready src s) :
    Eval d s env (.apply "evm.returndata" [] []) (snapshot s.returnData) := by
  intro ks
  have enter : d.step (machine s env ks (.eval (.apply "evm.returndata" [] []))) =
      some (machine s env ks (.args (.prim "evm.returndata" []) [] []),[]) := liveStep r rfl
  exact (Silent.one enter).then (Silent.one (nativeStep (args := []) r (fun _ _ _ _ _ => rfl) rfl r.top))

theorem word {d src s env a v} (r : Ready src s) (read : Arg.word env a = some v) :
    Eval d s env a.expr (.uint v) := fun _ => Silent.one (arg_eval r read)

theorem compute {d : Document} {src s env ks name fields rev values}
    (r : Ready src s) (op : pureValues name fields rev.reverse = some values) :
    Silent d (machine s env ks (.args (.prim name fields) rev []))
      (machine s env ks (.values values)) := by
  apply Silent.one
  apply liveStep r
  let m := machine s env ks (.args (.prim name fields) rev [])
  change (match pureTypes name fields with
    | some _ => do
      let out ← pureValues name fields rev.reverse
      some (machine s env ks (.values out), [])
    | none => do
      guard fields.isEmpty
      afterNative m name (native name rev.reverse s)) = _
  rw [pureValues_typed op]
  simp [op]

/-- Evaluate a sequence of proved word expressions from left to right.
    A compact literal may take several silent steps. No source operation
    or fee is repeated in evaluating these explicit operands. -/
private theorem valuesAs {d src s env ks} (r : Ready src s) (t : Target) (emit : Arg → Expr)
    (correct : ∀ {a v}, Arg.word env a = some v → Eval d s env (emit a) (.uint v)) :
    ∀ (args : List Arg) (words : List UInt256) (rev : List Scalar), arguments env args = some words →
    Silent d (machine s env ks (.args t rev (args.map emit)))
      (machine s env ks (.args t ((words.map Scalar.uint).reverse ++ rev) [])) := by
  intro args
  induction args with
  | nil =>
    intro ws rev check
    have eq : [] = ws := Option.some.inj check
    subst ws
    exact ⟨0,.nil _⟩
  | cons a rest ih =>
    intro ws rev check
    rw [arguments_cons] at check
    cases av : a.word env <;> simp [av] at check
    cases tail : arguments env rest <;> simp [tail] at check
    rename_i x xs
    subst ws
    apply (evalArg r r (correct av)).then
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih xs (.uint x::rev) tail

/-- Compute a primitive with the exact argument values in its own
    order, including shift amounts and modular arithmetic operands. -/
theorem onWordsAs {d src s env name args vs out} (r : Ready src s) (emit : Arg → Expr)
    (correct : ∀ {a v}, Arg.word env a = some v → Eval d s env (emit a) (.uint v))
    (bound : arguments env args = some vs)
    (eval : pureValues name [] (vs.map Scalar.uint) = some [out]) :
    Eval d s env (.apply name [] (args.map emit)) out := by
  intro ks
  let op := Target.prim name []
  have enter : d.step (machine s env ks (.eval (.apply name [] (args.map emit)))) =
      some (machine s env ks (.args op [] (args.map emit)),[]) := liveStep r rfl
  apply (Silent.one enter).then
  apply (valuesAs r op emit correct args vs [] bound).then
  apply compute r
  simpa only [List.append_nil,List.reverse_reverse] using eval

/-- A layout operation samples one buffer version, then evaluates only
    explicit word arguments. No hidden stack reads or effects are added. -/
theorem onBufferAs {d src s env name fields args vs out} (r : Ready src s) (emit : Arg → Expr)
    (correct : ∀ {a v}, Arg.word env a = some v → Eval d s env (emit a) (.uint v))
    (bound : arguments env args = some vs)
    (eval : pureValues name fields (snapshot s.memory :: vs.map Scalar.uint) = some [out]) :
    Eval d s env (.apply name fields (.buffer :: args.map emit)) out := by
  intro ks
  let op := Target.prim name fields
  have enter : d.step (machine s env ks (.eval (.apply name fields (.buffer :: args.map emit)))) =
      some (machine s env ks (.args op [] (.buffer :: args.map emit)),[]) := liveStep r rfl
  apply (Silent.one enter).then
  apply (evalArg r r (buffer r)).then
  apply (valuesAs r op emit correct args vs [snapshot s.memory] bound).then
  apply compute r
  simpa only [List.reverse_append,List.reverse_reverse,List.reverse_singleton,List.singleton_append] using eval

theorem onBuffer {d src s env name fields args vs out} (r : Ready src s)
    (bound : arguments env args = some vs)
    (eval : pureValues name fields (snapshot s.memory :: vs.map Scalar.uint) = some [out]) :
    Eval d s env (.apply name fields (.buffer :: args.map Arg.expr)) out :=
  onBufferAs r Arg.expr (word r) bound eval

theorem unary {d src s env name fields arg v result} (r : Ready src s) (get : Eval d s env arg v)
    (op : pureValues name fields [v] = some [result]) :
    Eval d s env (.apply name fields [arg]) result := by
  intro ks
  have enter : d.step (machine s env ks (.eval (.apply name fields [arg]))) =
      some (machine s env ks (.args (.prim name fields) [] [arg]),[]) := liveStep r rfl
  exact (Silent.one enter).then ((evalArg r r get).then (compute (rev := [v]) r op))

theorem binary {d src s env name a b x y out} (r : Ready src s)
    (left : Bytes.Eval d s env a x) (right : Bytes.Eval d s env b y)
    (operation : pureValues name [] [x,y] = some [out]) :
    Bytes.Eval d s env (.apply name [] [a,b]) out := by
  intro ks
  have enter : d.step (machine s env ks (.eval (.apply name [] [a,b]))) =
      some (machine s env ks (.args (.prim name []) [] [a,b]),[]) := liveStep r rfl
  exact (Silent.one enter).then ((evalArg r r left).then
    ((evalArg r r right).then (Bytes.compute (rev := [y,x]) r operation)))

theorem applyThree {d : Document} {src s t u env ks name e1 e2 e3 a b c out}
    (r : Ready src s) (r' : Ready src t) (r'' : Ready src u)
    (first : ∀ k, Silent d (machine s env k (.eval e1)) (machine t env k (.values [a])))
    (second : Eval d t env e2 b)
    (third : ∀ k, Silent d (machine t env k (.eval e3)) (machine u env k (.values [c])))
    (op : pureValues name [] [a,b,c] = some [out]) :
    Silent d (machine s env ks (.eval (.apply name [] [e1,e2,e3]))) (machine u env ks (.values [out])) := by
  have enter : d.step (machine s env ks (.eval (.apply name [] [e1,e2,e3]))) =
      some (machine s env ks (.args (.prim name []) [] [e1,e2,e3]),[]) := liveStep r rfl
  exact (Silent.one enter).then ((evalArg r r' first).then ((evalArg r' r' second).then
    ((evalArg r' r'' third).then (compute (rev := [c,b,a]) r'' op))))

private theorem padded (a : ByteArray) (start count : Nat) :
    Octets.padded a.data.toList start count = (MachineState.readPadded a start count).data.toList := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < count
  · have atByte := Proof.Memory.read_byte a start count i inside
    have bound : i < (MachineState.readPadded a start count).size := by simpa using inside
    rw [getElem?_pos _ i bound,Option.getD_some] at atByte
    have range : (List.range count)[i]? = some i := by
      rw [getElem?_pos _ i (by simpa using inside),List.getElem_range]
    simp only [Octets.padded,List.getElem?_map,range,Option.map_some]
    simp only [Array.getElem?_toList]
    change some (a[start+i]?.getD 0) = (MachineState.readPadded a start count)[i]?
    rw [getElem?_pos _ i bound,atByte]
  · rw [getElem?_neg _ i (by simp [inside]),getElem?_neg _ i (by
      simp only [Array.length_toList]; change ¬i < (MachineState.readPadded a start count).size; simpa using inside)]

def slice (source : Expr) (p n : Arg) : Expr := .apply "slice_zero_padded" [] [source,p.expr,n.expr]
def strictSlice (source : Expr) (p n : Arg) : Expr := .apply "slice" [] [source,p.expr,n.expr]
def put (p : Arg) (data : Expr) : Expr := .setBuffer (.apply "overlay" [] [.buffer,p.expr,data])

theorem slice_steps {d src s t env source data p n offset count} (r : Ready src s) (r' : Ready src t)
    (get : ∀ ks, Silent d (machine s env ks (.eval source)) (machine t env ks (.values [snapshot data])))
    (pos : Arg.word env p = some offset) (len : Arg.word env n = some count) :
    ∀ ks, Silent d (machine s env ks (.eval (slice source p n)))
      (machine t env ks (.values [snapshot (MachineState.readPadded data offset.toNat count.toNat)])) := by
  intro ks
  apply applyThree r r' r' get (word r' pos) (word r' len)
  change some [Scalar.bytes (Octets.padded data.data.toList offset.toNat count.toNat)] = _
  rw [padded]; rfl

theorem slice_eval {d src s env source data p n offset count} (r : Ready src s)
    (get : Eval d s env source (snapshot data))
    (pos : Arg.word env p = some offset) (len : Arg.word env n = some count) :
    Eval d s env (slice source p n) (snapshot (MachineState.readPadded data offset.toNat count.toNat)) :=
  slice_steps r r get pos len

/-- Widths describe logical fields, not an assumption that the final
    length still agrees with its producer. -/
def packedSlice (fields : List Field) (p n : Arg) : Expr :=
  if PackedWindow.valid fields then .apply "abi.packed_window" fields [.buffer,p.expr,n.expr]
  else slice .buffer p n

theorem packedSlice_eval {d src s env p n off count} (r : Ready src s)
    (pos : Arg.word env p = some off) (len : Arg.word env n = some count) (fields : List Field) :
    Eval d s env (packedSlice fields p n)
      (snapshot (MachineState.readPadded s.memory off.toNat count.toNat)) := by
  unfold packedSlice
  split
  · rename_i valid
    have pair : arguments env [p,n] = some [off,count] := by
      rw [arguments_cons,arguments_cons,pos,len]; rfl
    apply onBuffer r pair
    change valueEval "abi.packed_window" fields [.bytes s.memory.data.toList,.uint off,.uint count] = _
    rw [packed_window_value valid,padded]
    rfl
  · exact slice_eval r (buffer r) pos len

/-- A successful range check makes the reference read exact, including
    an empty slice at the end of the input. -/
theorem strictSlice_eval {d src s env source data p n offset count} (r : Ready src s)
    (get : Eval d s env source (snapshot data))
    (pos : Arg.word env p = some offset) (len : Arg.word env n = some count)
    (inside : offset.toNat + count.toNat ≤ data.size) :
    Eval d s env (strictSlice source p n) (snapshot (MachineState.readPadded data offset.toNat count.toNat)) := by
  intro ks
  apply applyThree r r r get (word r pos) (word r len)
  change (do let vs ← (do let xs ← Octets.strict data.data.toList offset.toNat count.toNat
                          return [Scalar.bytes xs])
             guard ([Pure.Kind.bytes] = vs.map Pure.ScalarKind)
             return vs) = _
  have start : offset.toNat ≤ data.size := by omega
  have avail : count.toNat ≤ data.size - offset.toNat := by omega
  have ok : Octets.InRange data.data.toList offset.toNat count.toNat := by
    simp only [Octets.InRange,Array.length_toList]
    exact ⟨start,avail⟩
  rw [Octets.strict,if_pos ok]
  have same : Octets.clamped data.data.toList offset.toNat count.toNat =
      (MachineState.readPadded data offset.toNat count.toNat).data.toList := by
    simp [Octets.clamped,MachineState.readPadded,Nat.min_eq_left start,Nat.min_eq_right avail]
  rw [same]; rfl

theorem put_steps {d src s t env ks p offset e data} (r : Ready src s) (r' : Ready src t)
    (pos : Arg.word env p = some offset)
    (get : ∀ k, Silent d (machine s env k (.eval e)) (machine t env k (.values [snapshot data]))) :
    Silent d (machine s env ks (.eval (put p e)))
      (machine {t with memory := MachineState.writeBytes s.memory data offset.toNat} env ks (.values [.unit])) := by
  let value := Expr.apply "overlay" [] [.buffer,p.expr,e]
  let out := MachineState.writeBytes s.memory data offset.toNat
  have enter : d.step (machine s env ks (.eval (put p e))) =
      some (machine s env (.setBuffer::ks) (.eval value),[]) := liveStep r rfl
  have merge : pureValues "overlay" [] [snapshot s.memory,.uint offset,snapshot data] = some [snapshot out] := by
    change some [snapshot (MachineState.writeBytes ⟨s.memory.data.toList.toArray⟩
      ⟨data.data.toList.toArray⟩ offset.toNat)] = _
    simp [out]
  have finish : d.step (machine t env (.setBuffer::ks) (.values [snapshot out])) =
      some (machine {t with memory := out} env ks (.values [.unit]),[]) := by
    apply liveStep r'
    change some (machine {t with memory := ⟨out.data.toList.toArray⟩} env ks (.values [.unit]),[]) = _
    simp
  exact (Silent.one enter).then ((applyThree r r r' (buffer r) (word r pos) get merge).then (Silent.one finish))

theorem put_eval {d src s env ks p offset e data} (r : Ready src s)
    (pos : Arg.word env p = some offset) (get : Eval d s env e (snapshot data)) :
    Silent d (machine s env ks (.eval (put p e)))
      (machine {s with memory := MachineState.writeBytes s.memory data offset.toNat} env ks (.values [.unit])) :=
  put_steps r r pos get

end Decompiler.High.Flow.Bytes
