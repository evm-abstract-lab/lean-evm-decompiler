import Decompiler.High.Flow.Immutable
import Decompiler.High.Flow.LoopValues
import Decompiler.Memory.PackedHashScan

/-!
Commit a series of full-word stores as one packed write on the language
buffer. The HIR analysis proposes field boundaries. The checked simulation
independently retains every evaluated address, word and gas checkpoint.
The memories agree again on resumption. A load inside the window must
be justified separately from the staged image. No allocation policy
or alias assumption is necessary.
-/
namespace Decompiler.High.Flow.Packed
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (Image Holds Suffix)

private def wordArgs : Image → Option (List Arg)
  | .initial => some []
  | .arithmetic prev .. | .read prev .. => wordArgs prev
  | .store prev p v => return (← wordArgs prev) ++ [p,v]
  | _ => none

/-- The image records pushes in reverse chronological order. The explicit
    expression lists the position and *whole word* in source order. -/
private theorem replay {src base env i mem args} (h : Holds src base env i mem)
    (writes : wordArgs i = some args) :
    ∃ ws, arguments env args = some ws ∧
      PackedWindow.stores base (ws.map Scalar.uint).reverse = some mem := by
  induction h generalizing args with
  | initial =>
    obtain rfl := Option.some.inj writes
    exact ⟨[],rfl,rfl⟩
  | arithmetic _ _ _ _ ih | read _ _ _ ih => exact ih writes
  | @store prev prior p v off val _ pos value ih =>
    cases old : wordArgs prev with
    | none => simp [wordArgs,old] at writes
    | some xs =>
      obtain ⟨ws,ok,same⟩ := ih old
      have eq : xs ++ [p,v] = args := by simpa [wordArgs,old] using writes
      subst args
      refine ⟨ws ++ [off,val],?_,?_⟩
      · rw [arguments_append,arguments_cons,arguments_cons,pos,value,ok]
        rfl
      · simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,
          List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
        rw [PackedWindow.stores,same]
        rfl
  | _ => contradiction

private def stored (m : ByteArray) (v : UInt256) (pos : Nat) :=
  MachineState.writeBytes m (IR.be32 v) pos

private theorem sameWord (m : ByteArray) (v : UInt256) (p : Nat) :
    MachineState.readPadded (stored m v p) p 32 = IR.be32 v := by
  rw [stored,Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (by simp),
    Nat.sub_self,Bytes.wholeWord]

private theorem otherWord (m : ByteArray) (v : UInt256) (p q : Nat)
    (disjoint : q+32 ≤ p ∨ p+32 ≤ q) :
    MachineState.readPadded (stored m v p) q 32 = MachineState.readPadded m q 32 := by
  rw [stored,Proof.Memory.outside_slice _ _ _ _ _ (by rw [Proof.Memory.be32_size]; omega)]

private def pairWrites (reverse : Bool) (key root : Arg) : List Arg :=
  if reverse then [.literal 32,root,.literal 0,key] else [.literal 0,key,.literal 32,root]

private theorem pairBytes {src base env i mem rev key root} (h : Holds src base env i mem)
    (writes : wordArgs i = some (pairWrites rev key root)) :
    ∃ k r, key.word env = some k ∧ root.word env = some r ∧
      MachineState.readPadded mem 0 64 = IR.be32 k ++ IR.be32 r := by
  obtain ⟨ws,vals,equal⟩ := replay h writes
  cases k : key.word env <;> cases r : root.word env <;>
    cases rev <;> simp [pairWrites,arguments,k,r,show Arg.word env (.literal 0) = some 0 from rfl,
      show Arg.word env (.literal 32) = some 32 from rfl] at vals
  · rename_i x y
    subst ws
    have eq : stored (stored base x 0) y 32 = mem := Option.some.inj equal
    subst mem
    refine ⟨x,y,rfl,rfl,?_⟩
    rw [show 64 = 32+32 by rfl,Proof.Memory.split_slice,Nat.zero_add,
      otherWord _ _ _ 0 (by decide),sameWord,sameWord]
  · rename_i x y
    subst ws
    have eq : stored (stored base y 32) x 0 = mem := Option.some.inj equal
    subst mem
    refine ⟨x,y,rfl,rfl,?_⟩
    rw [show 64 = 32+32 by rfl,Proof.Memory.split_slice,Nat.zero_add,
      sameWord,otherWord _ _ _ 32 (by decide),sameWord]

/-- A word key at zero followed by its root at 32 is exactly the
    language's slot calculation. Keep both stores in the original order
    for the subsequent buffer commit. This gives the actual numeric slot
    and makes no assumption about names, types, or disjoint storage. -/
private def asMapping {src : ByteArray} {i rev key root}
    (writes : wordArgs i = some (pairWrites rev key root)) : Immutable.Digest src i 0 64 where
  expr := .apply "slot.mapping" [] [root.expr,key.expr]
  eval := by
    intro d s env mem r h
    obtain ⟨k,b,kv,bv,bytes⟩ := pairBytes h writes
    rw [show (0 : UInt256).toNat = 0 from rfl,show (64 : UInt256).toNat = 64 from rfl,bytes]
    have args : arguments env [root,key] = some [b,k] := by rw [arguments_cons,arguments_cons,bv,kv]; rfl
    intro ks
    apply (primArgs (d := d) (ks := ks) r "slot.mapping" args).then
    apply Bytes.compute r
    change some [Scalar.uint (Slot.mapping b k)] = _
    simp [Slot.mapping,Slot.mappingBytes,digest,EvmLang.High.be32,IR.be32]
    apply congrArg keccak256
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [ByteArray.data_append]

private def mapping? (src : ByteArray) (i : Image) : Option (Immutable.Digest src i 0 64) := do
  let [_,a,_,b] ← wordArgs i | none
  if ok : wordArgs i = some (pairWrites false a b) then
    return asMapping ok
  if ok : wordArgs i = some (pairWrites true b a) then
    return asMapping ok
  none

/-- A single encoded root supplies the exact base of the storage array.
    An index of zero gives the base itself, before any address arithmetic
    performed by the caller. No storage access is performed here. -/
private def asArray {src : ByteArray} {i p root}
    (writes : wordArgs i = some [.literal p,root]) : Immutable.Digest src i p 32 where
  expr := .apply "slot.array" [] [root.expr,.literal (.uint 0)]
  eval := by
    intro d s env mem r h
    obtain ⟨ws,vals,equal⟩ := replay h writes
    cases word : root.word env <;> simp [arguments,word,show Arg.word env (.literal p) = some p from rfl] at vals
    rename_i x
    subst ws
    have eq : stored s.memory x p.toNat = mem := Option.some.inj equal
    subst mem
    rw [show (32 : UInt256).toNat = 32 from rfl,sameWord]
    have args : arguments env [root,.literal 0] = some [x,0] := by rw [arguments_cons,word]; rfl
    intro ks
    apply (primArgs (d := d) (ks := ks) r "slot.array" args).then
    apply Bytes.compute r
    change some [Scalar.uint (UInt256.add (Slot.arrayBase x) 0)] = _
    rw [MemoryPresentation.ErrorFrame.add_zero]
    simp [Slot.arrayBase,digest,EvmLang.High.be32,IR.be32]

def storageDigest? (src : ByteArray) (i : Image) (p n : UInt256) :
    Option (Immutable.Digest src i p n) := do
  if pair : p = 0 ∧ n = 64 then
    let input ← mapping? src i
    return by rw [pair.1,pair.2]; exact input
  if size : n = 32 then
    let [_,root] ← wordArgs i | none
    if words : wordArgs i = some [.literal p,root] then
      return by rw [size]; exact asArray words
  none

private def storeExpr (fs : List Field) (args : List Arg) : EvmLang.High.Expr :=
  .apply "abi.packed_store" fs (.buffer :: args.map SmallConstants.compactArg)

private theorem store_eval {src s d env i mem args fs} (r : Ready src s)
    (h : Holds src s.memory env i mem) (writes : wordArgs i = some args)
    (valid : PackedWindow.valid fs = true) (width : args.length = 2*fs.length) :
    Bytes.Eval d s env (storeExpr fs args) (Bytes.snapshot mem) := by
  obtain ⟨ws,ok,same⟩ := replay h writes
  apply Bytes.onBufferAs r SmallConstants.compactArg (SmallConstants.compactArg_eval r) ok
  change valueEval "abi.packed_store" fs (.bytes s.memory.data.toList :: ws.map Scalar.uint) = _
  apply packed_store_value valid _ same
  rw [← width,← argLength ok,List.map_map]
  exact List.map_const'

/-- Facts established by the ordered commit can refine its immediate
    consumer. The base image is existential from the consumer's point
    of view: no assumption about the incoming buffer is available. -/
structure Committed (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port)
    (i : Image) where
  body : EvmLang.High.Expr
  closes : ∀ d s env ks vs, Ready src s → arguments env slots = some vs →
    ∀ base, Holds src base env i s.memory →
      ∀ sc : Scope src port d, sc.valid env ks →
        Open d sc.cut (raw s pc vs) (machine s env ks (.eval body))

private def ordinary {src pc slots port} (i : Image) (tail : Region src pc slots port) :
    Committed src pc slots port i :=
  ⟨tail.body,fun d s env ks vs r vals _ _ => tail.closes d s env ks vs r vals⟩

private def install {src pc slots port} (i : Image) (operation : EvmLang.High.Expr)
    (materialize : ∀ {d s env mem}, Ready src s → Holds src s.memory env i mem →
      Bytes.Eval d s env operation (Bytes.snapshot mem)) (tail : Committed src pc slots port i) :
    Suffix src pc slots i (.resume port) where
  body := .seq (.setBuffer operation) tail.body
  closes := by
    intro port' d s env ks vs mem r vals h sc inside
    obtain ⟨rfl,ready⟩ := inside
    let saved := Kont.next tail.body::ks
    let next := {s with memory := mem}
    have after : Ready src next := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
    have enter : d.step (machine s env ks (.eval (.seq (.setBuffer operation) tail.body))) =
        some (machine s env saved (.eval (.setBuffer operation)),[]) := liveStep r rfl
    have begin : d.step (machine s env saved (.eval (.setBuffer operation))) =
        some (machine s env (.setBuffer::saved) (.eval operation),[]) := liveStep r rfl
    have write : d.step (machine s env (.setBuffer::saved) (.values [Bytes.snapshot mem])) =
        some (machine next env saved (.values [.unit]),[]) := by
      apply liveStep r
      change some (machine {s with memory := ⟨mem.data.toList.toArray⟩} env saved (.values [.unit]),[]) = _
      simp [next]
    have resume : d.step (machine next env saved (.values [.unit])) =
        some (machine next env ks (.eval tail.body),[]) := liveStep after rfl
    have eval := materialize (d := d) r h (.setBuffer::saved)
    exact Loops.prepend (after.raw pc vs).live
      ((Silent.one enter).then ((Silent.one begin).then (eval.then
        ((Silent.one write).then (Silent.one resume)))))
      (tail.closes d next env ks vs after vals s.memory h sc ready)

/-- A resumed computation sees the exact image, including writes
    outside the forwarded window and zero padding on growth. -/
def commitRaw {src pc slots} (i : Image) :
    ∀ {port}, Region src pc slots port → Suffix src pc slots i (.resume port) :=
  fun {_} tail => install i i.expr (fun r h => h.eval r) (ordinary i tail)

/-- Commit immediately after the last word, before the first possible
    consumer of the bytes. It is valid to return into a loop or a join. -/
def commitThen? {src pc slots} (i : Image) (fs : List Field) :
    Option (∀ {port}, Committed src pc slots port i → Suffix src pc slots i (.resume port)) := do
  let some args := wordArgs i | none
  if ok : wordArgs i = some args ∧ PackedWindow.valid fs = true ∧ args.length = 2*fs.length then
    return fun {_} => install i (storeExpr fs args) (fun r h => store_eval r h ok.1 ok.2.1 ok.2.2)
  else none

def commit? {src pc slots} (i : Image) (fs : List Field) :
    Option (∀ {port}, Region src pc slots port → Suffix src pc slots i (.resume port)) := do
  let commit ← commitThen? (src := src) (pc := pc) (slots := slots) i fs
  return fun {_} tail => commit (ordinary i tail)

def resume {src pc slots port} (s : Suffix src pc slots .initial (.resume port)) :
    Region src pc slots port where
  body := s.body
  closes := fun d st env ks vs r vals sc valid =>
    s.closes d st env ks vs st.memory r vals .initial sc ⟨rfl,valid⟩

/-- A literal contributes a fixed byte prefix; address-width shifts expose
    a 160-bit field. A whole word need not denote a numeric ABI parameter. -/
def field (f : MemoryPresentation.PackedHash.Field) : Field :=
  match f.operand with
  | .shifted _ 20 _ => .address
  | .shifted _ width _ => .uint (8*width)
  | .word _ => .uint 256
  | .literal _ => .fixed f.width

def layout (p : MemoryPresentation.PackedHash.Packet) : List Field :=
  p.fields.map field

end Decompiler.High.Flow.Packed
