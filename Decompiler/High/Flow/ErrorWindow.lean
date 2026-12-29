import Decompiler.High.Flow.Immutable
import Decompiler.Memory.ErrorFrame

/-!
Replay the HIR Error(string) analysis against the stack aliases actually
used by the executable suffix. The proposed encoding must reproduce every
ordered write. A projection reads the original memory only for uncovered
positions. The original cursor reload and the final exit can request
different intervals, including when a write overlaps the cursor itself.
-/
namespace Decompiler.High.Flow.Immutable.Errors
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Decompiler.MemoryPresentation

private def patch (w : ErrorFrame.Patch) : ErrorWindow.Patch := ⟨w.offset,w.bytes⟩

private def copied : ErrorFrame.Body → Bool
  | .copied => true
  | .words => false

private theorem sameWrites (e : ErrorFrame.Encoding) :
    ErrorWindow.patches (copied e.body) e.message.toUTF8 = e.writes.map patch := by
  cases e with
  | mk message body =>
    cases body <;> simp [ErrorWindow.patches,copied,ErrorFrame.Encoding.writes,patch,
      IR.be32,Function.comp_def]

private theorem sameByte (base : UInt256) (a : Nat) (ws : List ErrorFrame.Patch) :
    ErrorWindow.newest base a (ws.map patch) = ErrorFrame.newest base a ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold ErrorWindow.newest at *
    rw [List.map_cons,List.foldr_cons,ih]
    rfl

/-- The language builtin computes the HIR last-writer projection for
    *any* window. The base is a word and each field address can wrap. -/
theorem project (e : ErrorFrame.Encoding) (m : ByteArray) (p : UInt256) (start count : Nat) :
    ErrorWindow.project (copied e.body) m p e.message.toUTF8 start count =
      MachineState.readPadded (ErrorFrame.applyWrites p m e.writes) start count := by
  rw [← ErrorFrame.window_bytes p e.writes start count m (fun j => m[start+j]?.getD 0) (by intros; rfl)]
  unfold ErrorWindow.project
  rw [sameWrites]
  apply congrArg ByteArray.mk
  apply congrArg (@Array.ofFn _ count)
  funext i
  simp only [MemoryBytes.Sequence.at,ErrorFrame.window,sameByte]
  change _ = if i.val < count then
    (match ErrorFrame.newest p (start+i.val) e.writes with
      | some b => b | none => m[start+i.val]?.getD 0) else 0
  rw [ite_eq_left i.isLt]
  cases ErrorFrame.newest p (start+i.val) e.writes <;> rfl

private def name : ErrorFrame.Body → String
  | .copied => "abi.error_copy_window"
  | .words => "abi.error_words_window"

private theorem value (e : ErrorFrame.Encoding) (m : ByteArray) (p off size : UInt256) :
    pureValues (name e.body) [] [Bytes.snapshot m,.uint p,Bytes.snapshot e.message.toUTF8,.uint off,.uint size] =
      some [Bytes.snapshot (MachineState.readPadded (ErrorFrame.applyWrites p m e.writes) off.toNat size.toNat)] := by
  have primitive (kind : ErrorFrame.Body) (a b : List UInt8) :
      pureValues (name kind) [] [.bytes a,.uint p,.bytes b,.uint off,.uint size] =
        some [.bytes (ErrorWindow.project (copied kind) ⟨a.toArray⟩ p ⟨b.toArray⟩ off.toNat size.toNat).data.toList] := by
    cases kind <;> rfl
  rw [← project]
  simp [Bytes.snapshot,primitive]

private def expr (e : ErrorFrame.Encoding) (p off size : Arg) : EvmLang.High.Expr :=
  .apply (name e.body) [] [.buffer,p.expr,.literal (Bytes.snapshot e.message.toUTF8),off.expr,size.expr]

private theorem get {src d s env p off size b a n} (r : Ready src s)
    (basis : Arg.word env p = some b) (pos : Arg.word env off = some a) (len : Arg.word env size = some n)
    (e : ErrorFrame.Encoding) :
    Bytes.Eval d s env (expr e p off size)
      (Bytes.snapshot (MachineState.readPadded (ErrorFrame.applyWrites b s.memory e.writes) a.toNat n.toNat)) := by
  intro ks
  let literal := EvmLang.High.Expr.literal (Bytes.snapshot e.message.toUTF8)
  let t := Target.prim (name e.body) []
  have enter : d.step (machine s env ks (.eval (expr e p off size))) =
      some (machine s env ks (.args t [] [.buffer,p.expr,literal,off.expr,size.expr]),[]) := liveStep r rfl
  have data : Bytes.Eval d s env literal (Bytes.snapshot e.message.toUTF8) :=
    fun _ => Silent.one (liveStep r rfl)
  apply (Silent.one enter).then
  apply (evalArg r r (Bytes.buffer r)).then
  apply (evalArg r r (Bytes.word r basis)).then
  apply (evalArg r r data).then
  apply (evalArg r r (Bytes.word r pos)).then
  apply (evalArg r r (Bytes.word r len)).then
  exact Bytes.compute r (value e s.memory b a n)

private abbrev Facts := List (Arg × ErrorFrame.Term)

/-- Before the reload only literals and addresses are needed. Later
    arithmetic need not be interpreted by this checker. Actual exit
    bounds always come from the already verified live expressions. -/
private def Agrees (env : Locals) (p : UInt256) (facts : Facts) : Prop :=
  ∀ a t, (a,t) ∈ facts → Arg.word env a = some (t.eval p 0)

private def search? (arg : Arg) : (facts : Facts) →
    Option {t : ErrorFrame.Term // ∀ {env p}, Agrees env p facts → Arg.word env arg = some (t.eval p 0)}
  | [] => none
  | (a,t)::rest => do
    if same : arg = a then
      return ⟨t,fun ok => by subst arg; exact ok a t (List.mem_cons_self ..)⟩
    else
      let old ← search? arg rest
      return ⟨old.val,fun ok => old.property (fun x v hit => ok x v (List.mem_cons_of_mem _ hit))⟩

private def term? (facts : Facts) (a : Arg) :
    Option {t : ErrorFrame.Term // ∀ {env p}, Agrees env p facts → Arg.word env a = some (t.eval p 0)} :=
  match a with
  | .literal x => some ⟨.literal x,fun _ => rfl⟩
  | other => search? other facts

private def addr? (facts : Facts) (a : Arg) :
    Option {k : UInt256 // ∀ {env p}, Agrees env p facts → Arg.word env a = some (UInt256.add p k)} := do
  let ⟨.address k,ok⟩ ← term? facts a | none
  return ⟨k,ok⟩

private def word? (facts : Facts) (a : Arg) :
    Option {x : UInt256 // ∀ {env p}, Agrees env p facts → Arg.word env a = some x} := do
  let ⟨.literal x,ok⟩ ← term? facts a | none
  return ⟨x,ok⟩

private def equation? (facts : Facts) (op : IR.Binary) (a b : Arg) :
    Option {t : ErrorFrame.Term // ∀ {env p x y}, Agrees env p facts →
      Arg.word env a = some x → Arg.word env b = some y → t.eval p 0 = op.apply x y} := do
  let left ← term? facts a
  let right ← term? facts b
  let term ← (show Option {v : ErrorFrame.Term // ∀ p,
      v.eval p 0 = op.apply (left.val.eval p 0) (right.val.eval p 0)} from
    match op with
    | .add => (ErrorFrame.plus left.val right.val).map fun r => ⟨r.val,fun p => r.property p 0⟩
    | .sub => (ErrorFrame.minus left.val right.val).map fun r => ⟨r.val,fun p => r.property p 0⟩
    | _ => none)
  return ⟨term.val,by
    intro env p x y ok ax by'
    rw [← Option.some.inj ((left.property ok).symm.trans ax),
      ← Option.some.inj ((right.property ok).symm.trans by')]
    exact term.property p⟩

/-- Delay byte construction while replay is only answering an
    arithmetic query. The final projection still compares every write,
    in order, including duplicates and overlapping copies. -/
private inductive Write where
  | word (offset : Nat) (value : UInt256)
  | copy (offset start count : Nat)

private def Write.encode (src : ByteArray) : Write → ErrorFrame.Patch
  | .word off v => ⟨off,IR.be32 v⟩
  | .copy off start count => ⟨off,MachineState.readPadded src start count⟩

/-- Build a non-header word directly in big-endian order. Taking an
    eight-bit result already discards the higher bits of the shifted word. -/
private def directWord (word : UInt256) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 32 => UInt8.ofNat (word.toNat >>> (8 * (31-i.val)))⟩

private theorem directWord_eq (word : UInt256) : directWord word = IR.be32 word := by
  apply ByteArray.ext
  apply Array.ext (by simp [directWord])
  intro i hi hj
  have bound : i < 32 := by simpa [directWord] using hi
  have h := Proof.Memory.be32_byte word i bound
  rw [getElem?_pos _ i (show i < (IR.be32 word).size from hj),Option.getD_some] at h
  simp only [directWord,Array.getElem_ofFn]
  change UInt8.ofNat (word.toNat >>> (8 * (31-i))) = (IR.be32 word)[i]
  rw [h,Nat.shiftRight_eq_div_pow,Nat.pow_mul,show 256 = 2 ^ 8 by decide,UInt8.ofNat_mod_size]

/-- Error frames often share the selector and short length words.
    Cache only full values. No message byte or address is inferred. -/
private def selector : UInt256 := .ofNat (0x08c379a0 * 2^224)
private def smallWords : Thunk (Array (Thunk ByteArray)) := Thunk.mk fun _ =>
  Array.ofFn fun i : Fin 257 => Thunk.mk fun _ => directWord (.ofNat i.val)

private def encodedWord (word : UInt256) : ByteArray :=
  if word = selector then directWord selector
  else if h : word.toNat < 257 then
    (smallWords.get[word.toNat]'(by simpa [smallWords,Thunk.get] using h)).get
  else directWord word

private theorem encodedWord_eq (word : UInt256) : encodedWord word = IR.be32 word := by
  unfold encodedWord
  split
  · rename_i same
    exact (directWord_eq selector).trans (congrArg IR.be32 same.symm)
  · split
    · have roundtrip : UInt256.ofNat word.toNat = word := by
        apply congrArg UInt256.mk
        exact Fin.ext (Nat.mod_eq_of_lt word.val.isLt)
      simp only [smallWords,Thunk.get,Array.getElem_ofFn,roundtrip,directWord_eq]
    · exact directWord_eq word

private def Write.render (src : ByteArray) : Write → ErrorFrame.Patch
  | .word off v => ⟨off,encodedWord v⟩
  | .copy off start count => ⟨off,MachineState.readPadded src start count⟩

@[csimp] private theorem Write.encode_eq : Write.encode = Write.render := by
  funext src w
  cases w <;> simp [Write.encode,Write.render,encodedWord_eq]

private def ordered (src : ByteArray) (recent : List Write) : List ErrorFrame.Patch :=
  recent.foldl (fun acc w => w.encode src :: acc) []

private theorem ordered_eq (src : ByteArray) (recent : List Write) :
    ordered src recent = recent.reverse.map (Write.encode src) := by
  rw [ordered,List.foldl_eq_foldr_reverse]
  generalize recent.reverse = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (x.encode src)) ih

private theorem ordered_cons (src : ByteArray) (w : Write) (recent : List Write) :
    ordered src (w::recent) = ordered src recent ++ [w.encode src] := by
  simp [ordered_eq]

private structure Recipe (src : ByteArray) (i : Image) where
  slot : Option UInt256
  basis : Arg
  facts : Facts
  recent : List Write
  sound : ∀ {env base mem}, Holds src base env i mem →
    ∃ p, Arg.word env basis = some p ∧ Agrees env p facts ∧ mem = ErrorFrame.applyWrites p base (ordered src recent)

private theorem appendWrite (p : UInt256) (m : ByteArray) (ws : List ErrorFrame.Patch)
    (k : UInt256) (data : ByteArray) :
    ErrorFrame.applyWrites p m (ws ++ [⟨k.toNat,data⟩]) =
      MachineState.writeBytes (ErrorFrame.applyWrites p m ws) data (UInt256.add p k).toNat := by
  have same : UInt256.ofNat k.toNat = k := by unfold UInt256.ofNat UInt256.toNat; simp
  simp [ErrorFrame.applyWrites,same]

private def rememberArithmetic {src i} (r : Recipe src i) (op : IR.Binary) (a b out : Arg) :
    Recipe src (.arithmetic i op a b out) :=
  match equation? r.facts op a b with
  | none => ⟨r.slot,r.basis,r.facts,r.recent,by
      intro env base mem h
      cases h with
      | arithmetic before _ _ _ => exact r.sound before⟩
  | some t => ⟨r.slot,r.basis,(out,t.val)::r.facts,r.recent,by
      intro env base mem h
      cases h with
      | arithmetic before first second result =>
        obtain ⟨p,pos,known,eq⟩ := r.sound before
        refine ⟨p,pos,?_,eq⟩
        intro arg val hit
        rcases List.mem_cons.mp hit with pair|old
        · cases pair; rw [t.property known first second]; exact result
        · exact known _ _ old⟩

private def replay? (src : ByteArray) : (i : Image) → Option (Recipe src i)
  | .read .initial (.literal slot) basis =>
    some ⟨some slot,basis,[(basis,.address 0)],[],by
      intro env base mem h
      cases h with
      | read before pos value =>
        cases before; cases pos
        refine ⟨_,value,?_,rfl⟩
        intro arg t hit
        cases List.mem_singleton.mp hit
        simp [ErrorFrame.Term.eval,ErrorFrame.add_zero,value]⟩
  | .read prev p v => do
    let r ← replay? src prev
    return ⟨r.slot,r.basis,r.facts,r.recent,by
      intro env base mem h
      cases h with
      | read before _ _ => exact r.sound before⟩
  | .arithmetic prev op a b v => return rememberArithmetic (← replay? src prev) op a b v
  | .store .initial dst (.literal v) =>
    some ⟨none,dst,[(dst,.address 0)],[.word 0 v],by
      intro env base mem h
      cases h with
      | store before pos value =>
        cases before
        cases value
        refine ⟨_,pos,?_,?_⟩
        · intro a t hit
          cases List.mem_singleton.mp hit
          simp [ErrorFrame.Term.eval,ErrorFrame.add_zero,pos]
        · simp [ordered,Write.encode,ErrorFrame.applyWrites,ErrorFrame.add_zero,show UInt256.ofNat 0 = 0 by rfl]⟩
  | .store prev dst v => do
    let r ← replay? src prev
    let offset ← addr? r.facts dst
    let word ← word? r.facts v
    return ⟨r.slot,r.basis,r.facts,.word offset.val.toNat word.val::r.recent,by
      intro env base mem h
      cases h with
      | store before pos value =>
        obtain ⟨ptr,basis,known,eq⟩ := r.sound before
        refine ⟨ptr,basis,known,?_⟩
        rw [ordered_cons,Write.encode,appendWrite,← eq,Option.some.inj (pos.symm.trans (offset.property known)),
          Option.some.inj (value.symm.trans (word.property known))]⟩
  | .copy prev dst off size => do
    let r ← replay? src prev
    let offset ← addr? r.facts dst
    let start ← word? r.facts off
    let len ← word? r.facts size
    guard (len.val.toNat ≤ 256)
    let copy := Write.copy offset.val.toNat start.val.toNat len.val.toNat
    return ⟨r.slot,r.basis,r.facts,copy::r.recent,by
      intro env base mem h
      cases h with
      | copy before pos place count =>
        obtain ⟨ptr,basis,known,eq⟩ := r.sound before
        refine ⟨ptr,basis,known,?_⟩
        simp only [ordered_cons,copy,Write.encode]
        rw [appendWrite,← eq,Option.some.inj (pos.symm.trans (offset.property known)),
          Option.some.inj (place.symm.trans (start.property known)),
          Option.some.inj (count.symm.trans (len.property known))]⟩
  | _ => none

/-- Re-express a chain of cursor increments as a single offset from
    the original sample. This includes wrapped additions. For a pending
    end pointer, place the constant on the left for the length formula. -/
def address? (src : ByteArray) (i : Image) (a b : Arg) (width : Nat) :
    Option (Inputs src i .add a b) := do
  let r ← replay? src i
  let ⟨.address delta,eq⟩ ← equation? r.facts .add a b | none
  if delta.toNat == width then
    return ⟨.literal delta,r.basis,by
      intro base env mem x y h av bv
      obtain ⟨_,baseRead,known,_⟩ := r.sound h
      exact ⟨delta,_,rfl,baseRead,(Reading.WordLayout.add_comm ..).trans (eq known av bv)⟩⟩
  return ⟨r.basis,.literal delta,by
    intro base env mem x y h av bv
    obtain ⟨_,baseRead,known,_⟩ := r.sound h
    exact ⟨_,delta,baseRead,rfl,eq known av bv⟩⟩

/-- Reuse the HIR word equations to fold constant offsets, e.g.
    (base+36) - (base+4) = 32 including when an address wraps. -/
def constant? (src : ByteArray) (i : Image) (op : IR.Binary) (a b : Arg) :
    Option {value : UInt256 // ∀ {base env mem x y}, Holds src base env i mem →
      Arg.word env a = some x → Arg.word env b = some y → value = op.apply x y} := do
  let r ← replay? src i
  let ⟨.literal value,eq⟩ ← equation? r.facts op a b | none
  return ⟨value,by
    intro base env mem x y h left right
    obtain ⟨_,_,known,_⟩ := r.sound h
    exact eq known left right⟩

/-- The HIR scan proposes a concrete packet. Authorize it only after
    checking its patches against the actual values from the current path. -/
def projection? (src : ByteArray) (frame : ErrorFrame.Frame) (i : Image) : Option (Projection src i) := do
  let r ← replay? src i
  guard (r.slot.any (·.toNat == frame.slot))
  if verified : ordered src r.recent = frame.sourceWrites.map (·.patch) then
    return ⟨expr frame.encoding r.basis,by
      intro d s env mem p n off count ready holds pos len
      obtain ⟨_,basis,_,eq⟩ := r.sound holds
      rw [eq,verified,← frame.checked.1]
      exact get ready basis pos len frame.encoding⟩
  else none

/-- A selector staged at the first store is enough to justify searching
    for a message. Only a successful patch comparison supplies a view. -/
def startsMessage : Image → Bool
  | .store .initial _ (.literal v) => v.toNat == 0x08c379a0 * 2^224
  | .store prev .. | .copy prev .. | .arithmetic prev .. | .read prev .. => startsMessage prev
  | _ => false

/-- Some compilers keep the original payload address in a local and
    never reload the cursor. Compare every actual patch with a candidate
    encoding, then read the actual window, even for overlapping writes
    and arbitrary preexisting bytes. -/
def stored? (src : ByteArray) (i : Image) : Option (Projection src i) := do
  guard (startsMessage i)
  let r ← replay? src i
  let writes := ordered src r.recent
  let length ← writes[2]?
  guard (length.offset == 36 && length.bytes.size == 32)
  let n := Data.Bytes.bytesToBigEndianNat length.bytes
  guard (n ≤ 256)
  let ⟨encoding,valid⟩ ← ErrorFrame.encoding? writes (68 + ((n+31)/32)*32)
  return ⟨expr encoding r.basis,by
    intro d s env mem p n off count ready holds pos len
    obtain ⟨_,basis,_,eq⟩ := r.sound holds
    dsimp only [writes] at valid
    rw [eq,← valid.1]
    exact get ready basis pos len encoding⟩

end Decompiler.High.Flow.Immutable.Errors
