import Decompiler.High.Track.Packed

/-!
Forwarding a word does not require knowing its bits. A retained source
records a complete 32-byte read equal to one live unsigned binding.
An overlapping byte write invalidates it, as does shadowing the name.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open EvmLang.Pure (ScalarKind)
open private Context.get_push from Decompiler.High.Track.Facts
open private Fact.one Fact.three Fact.window Fact.overlay Fact.encoded
  Fact.packedWord Fact.missesWord Fact.readWord_outside from Decompiler.High.Track.Values
open private Fact.numeric from Decompiler.High.Track.Packed

namespace Sources
variable {q : Context} {x : Locals} {m : ByteArray} {ls : Sources}

/-- Equal lexical offsets can identify the same word without knowing
    their numerical value. A bounded offset keeps its lexical key. -/
private structure Position (q : Context) (a : Expr) where
  key : Operand
  found : ∀ {m x value}, q.holds m x → fetch m x a = some value →
    ∃ p : UInt256, value = .uint p ∧ key.resolve x = some p.toNat

private def position? (q : Context) (a : Expr) : Option (Position q a) :=
  match a with
  | .literal (.uint p) => some ⟨.const p.toNat,fun _ h => ⟨p,(Option.some.inj h).symm,rfl⟩⟩
  | .var n =>
    match kind : q.get n with
    | .word p => some ⟨.const p.toNat,by
      intro m x value h hit
      have fixed := h.definitions.1 n value hit
      rw [kind] at fixed
      exact ⟨p,fixed,rfl⟩⟩
    | info =>
      if ok : info.isUnsigned then
        some ⟨.var n,by
          intro m x value h hit
          have number := h.definitions.1 n value hit
          rw [kind] at number
          obtain ⟨p,rfl⟩ := Info.uint ok number
          exact ⟨p,rfl,by rw [Operand.resolve,show x.lookup n = some (.uint p) from hit];rfl⟩⟩
      else none
  | _ => none

private def avoidRange (q : Context) (ls : Sources) (lo hi width : Nat) : Sources :=
  ls.filter fun (a,_) => match a with
    | .const i => Fact.missesWord lo hi width i
    | .var i =>
      match (q.get i).interval? with
      | some (alo,ahi) => ahi+32 ≤ lo || hi+width ≤ alo
      | none => false

def avoid (q : Context) (ls : Sources) (key : Operand) (width : Nat) : Sources :=
  match key with
  | .const p => avoidRange q ls p p width
  | .var n =>
    if ls.isEmpty then [] else
    match (q.get n).interval? with
    | some (lo,hi) => avoidRange q ls lo hi width
    | none => []

/-- Before making space for a new source, keep exactly the fixed and
    bounded words whose possible bytes are disjoint from the store. -/
private theorem avoid_bounded_retains {key : Operand} {lo hi : Nat}
    (bounds : (match key with
      | .const p => some (p,p)
      | .var n => (q.get n).interval?) = some (lo,hi))
    (ls : Sources) (width addr k i : Nat) :
    ((.const addr,k) ∈ avoid q ls key width ↔
      (.const addr,k) ∈ ls ∧ (addr+32 ≤ lo ∨ hi+width ≤ addr)) ∧
    ((.var i,k) ∈ avoid q ls key width ↔
      (.var i,k) ∈ ls ∧ ∃ alo ahi, (q.get i).interval? = some (alo,ahi) ∧
        (ahi+32 ≤ lo ∨ hi+width ≤ alo)) := by
  have same : avoid q ls key width = avoidRange q ls lo hi width := by
    cases key with
    | const => cases bounds; rfl
    | var n =>
      change (q.get n).interval? = some (lo,hi) at bounds
      rw [avoid,bounds]; cases ls <;> rfl
  rcases src : (q.get i).interval? with _|⟨alo,ahi⟩ <;>
    simp [same,avoidRange,Fact.missesWord,src,and_assoc]

/-- Resolution supplies the live binding needed to apply its interval. -/
private theorem resolved_interval {n lo hi p} (pre : q.holds m x)
    (atPos : (Operand.var n).resolve x = some p) (bounds : (q.get n).interval? = some (lo,hi)) :
    lo ≤ p ∧ p ≤ hi := by
  rw [Operand.resolve] at atPos
  cases get : x.lookup n with
  | none => rw [get] at atPos; contradiction
  | some v =>
    obtain ⟨w,rfl,lower,upper⟩ := Info.interval (pre.definitions.1 n v get) bounds
    rw [get] at atPos
    cases atPos
    exact ⟨lower,upper⟩

private theorem avoidRange_ok {base lo hi p} (pre : q.holds m x)
    (known : sourcesHold base x ls) (lower : lo ≤ p) (upper : p ≤ hi) (data : ByteArray) :
    sourcesHold (MachineState.writeBytes base data p) x (avoidRange q ls lo hi data.size) := by
  intro a n mem
  obtain ⟨seen,apart⟩ := List.mem_filter.mp mem
  obtain ⟨i,old,word⟩ := known _ _ seen
  refine ⟨i,old,?_⟩
  have miss : Fact.missesWord lo hi data.size i = true := by
    cases a with
    | const => cases old; exact apart
    | var j =>
      rcases bounds : (q.get j).interval? with _|⟨alo,ahi⟩
      · simp [bounds] at apart
      obtain ⟨left,right⟩ := resolved_interval pre old bounds
      simp [bounds] at apart
      simp only [Fact.missesWord,Bool.or_eq_true,decide_eq_true_eq]
      exact apart.imp (fun h => Nat.le_trans (Nat.add_le_add_right right 32) h)
        (fun h => Nat.le_trans h left)
  rw [Fact.readWord_outside lower upper miss]
  exact word

private theorem outside {base} {key : Operand} {p} (pre : q.holds m x)
    (known : sourcesHold base x ls) (atPos : key.resolve x = some p) (data : ByteArray) :
    sourcesHold (MachineState.writeBytes base data p) x (avoid q ls key data.size) := by
  cases key with
  | const j =>
    cases atPos
    exact avoidRange_ok pre known (Nat.le_refl _) (Nat.le_refl _) data
  | var n =>
    rw [avoid]
    split
    · simp [sourcesHold]
    split
    · rename_i lo hi bounds
      obtain ⟨lower,upper⟩ := resolved_interval pre atPos bounds
      exact avoidRange_ok pre known lower upper data
    · simp [sourcesHold]

/-- Leave fixed stores of exact values to the cell tracker. A dynamic
    address can use the local even when its bits are known. -/
@[inline] private def needsSource : Operand → Info → Bool
  | .const _, .word _ => false
  | _, _ => true

/-- Keep at most four live sources, newest first. A signed operand
    may pack the same bits but is not itself the result of MLOAD. -/
def record (q : Context) (ls : Sources) (p : Operand) (e : Expr) : Sources :=
  let rest := avoid q ls p 32
  match e with
  | .var n =>
    let info := q.get n
    if info.isUnsigned && needsSource p info then (p,n)::rest.take 3 else rest
  | _ => rest

theorem record_ok {base e v w} (pre : q.holds m x) (known : sourcesHold base x ls)
    {pos : Operand} {p : Nat} (atPos : pos.resolve x = some p) (hit : fetch m x e = some v) (num : v.numeric = some w) :
    sourcesHold (MachineState.writeBytes base (IR.be32 w) p) x (record q ls pos e) := by
  have rest := outside pre known atPos (IR.be32 w)
  rw [Proof.Memory.be32_size] at rest
  unfold record
  split
  · rename_i n
    dsimp only
    split <;> try exact rest
    rename_i same
    intro a k mem
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq
      have read : x.lookup n = some v := hit
      obtain ⟨value,rfl⟩ := Info.uint ((Bool.and_eq_true _ _).mp same).1 (pre.definitions.1 n _ read)
      cases (show value = w from Option.some.inj num)
      refine ⟨p,atPos,?_⟩
      rw [MachineState.readWord,Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (by simp),
        Nat.sub_self,Bytes.wholeWord,Proof.Memory.decode_be32]
      exact read
    · exact rest _ _ (List.mem_of_mem_take tail)
  · exact rest

/-- The proof follows the buffer that is actually committed, including
    the physical stores behind a shorter packed field spelling. -/
structure Writes (q : Context) (ls : Sources) (xs : List Expr) where
  result : Sources
  valid : ∀ {m x vs base prev current out}, q.holds m x → readArgs m x xs = some vs →
    (∀ v ∈ vs, ScalarKind v = .number) → PackedWindow.stores base prev = some current →
    sourcesHold current x ls → PackedWindow.stores base (vs.reverse ++ prev) = some out →
    sourcesHold out x result

private def writes? (q : Context) (ls : Sources) :
    (xs : List Expr) → Option (Writes q ls xs)
  | [] => some ⟨ls,by
    intro m x vs base prev current out _ hit _ before known after
    cases hit; cases before.symm.trans after; exact known⟩
  | pos::value::rest => do
    let addr ← position? q pos
    let tail ← writes? q (record q ls addr.key value) rest
    return ⟨tail.result,by
      intro m x vs base prev current out h hit typed before known after
      unfold readArgs at hit
      cases hp : readTerm (some (.bytes m.data.toList)) x pos <;>
        cases hv : readTerm (some (.bytes m.data.toList)) x value <;>
        cases hs : readTerms (some (.bytes m.data.toList)) x rest <;> simp [readTerms,hp,hv,hs] at hit
      rename_i pa v more
      subst vs
      obtain ⟨p,rfl,place⟩ := addr.found h hp
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at after
      obtain ⟨w,num⟩ := Fact.numeric (typed v (by simp))
      have step : PackedWindow.stores base (v::.uint p::prev) =
          some (MachineState.writeBytes current (IR.be32 w) p.toNat) := by
        rw [PackedWindow.stores,before,num]; rfl
      exact tail.valid h hs (fun z hz => typed z (by simp [hz])) step (record_ok h known place hv num) after⟩
  | _ => none

structure Saved (q : Context) (e : Expr) where
  sources : Sources
  valid : ∀ {m x bytes}, q.holds m x → fetch m x e = some (.bytes bytes) →
    sourcesHold ⟨bytes.toArray⟩ x sources

private def forget (q : Context) (e : Expr) : Saved q e :=
  ⟨[],fun _ _ => by simp [sourcesHold]⟩

private def single (q : Context) (narrow : Bool) (a b : Expr) :
    Saved q (.apply "overlay" [] [.buffer,a,.apply "pack_bytes" [.uint (if narrow then 8 else 256)] [b]]) :=
  match position? q a with
  | some addr =>
    ⟨if narrow then avoid q q.sources addr.key 1 else record q q.sources addr.key b,by
      intro m x bytes pre hit
      obtain ⟨_,pos,data,left,atPos,str,answer⟩ := Fact.three hit
      cases left
      obtain ⟨v,arg,pack⟩ := Fact.one str
      obtain ⟨w,num,rfl⟩ := Fact.packedWord narrow pack
      change oneValue "overlay" [] [Bytes.snapshot m,pos,Bytes.snapshot (Fact.encoded narrow w)] = _ at answer
      obtain ⟨p,rfl,place⟩ := addr.found pre atPos
      rw [Fact.overlay] at answer
      have eq := Scalar.bytes.inj (Option.some.inj answer)
      subst bytes
      simp
      cases narrow
      · exact record_ok pre pre.shared place arg num
      · exact outside pre pre.shared place (Fact.encoded true w)⟩
  | none => forget q _

def save (q : Context) : (e : Expr) → Saved q e
  | .apply "overlay" [] [.buffer,a,.apply "pack_bytes" [.uint 256] [b]] => single q false a b
  | .apply "overlay" [] [.buffer,a,.apply "pack_bytes" [.uint 8] [b]] => single q true a b
  | .apply "abi.packed_store" fs (.buffer::xs) =>
    match writes? q q.sources xs with
    | none => forget q _
    | some writes =>
      if valid : PackedWindow.valid fs then
        ⟨writes.result,by
          intro m x bytes h hit
          unfold fetch at hit
          rw [readTerm,readTerms,readTerm] at hit
          cases tail : readTerms (some (.bytes m.data.toList)) x xs <;> simp [tail] at hit
          obtain ⟨args,out,ok,eq⟩ := Fact.packedResult (m := m) valid hit
          have same := Scalar.bytes.inj eq
          subst bytes
          simp
          refine writes.valid (base := m) (prev := []) h tail ?_ rfl h.shared ?_
          · intro x mem
            have found := List.mem_map_of_mem (f := ScalarKind) mem
            rw [args] at found
            exact (List.mem_replicate.mp found).2
          · simpa using ok⟩
      else forget q _
  | e => forget q e

/-- Literal stores consume no source slot. Both physical widths preserve
    every disjoint fixed source, including one right up to the boundary. -/
private theorem save_bounded_literal {n lo hi} (bounds : q.get n = .bounded lo hi)
    (narrow : Bool) (w : UInt256) (addr k : Nat) :
    let data := Expr.apply "pack_bytes" [.uint (if narrow then 8 else 256)] [.literal (.uint w)]
    (.const addr,k) ∈ (save q (.apply "overlay" [] [.buffer,.var n,data])).sources ↔
      (.const addr,k) ∈ q.sources ∧ (addr+32 ≤ lo ∨ hi+(if narrow then 1 else 32) ≤ addr) := by
  have interval : (q.get n).interval? = some (lo,hi) := by rw [bounds]; rfl
  have kept := (avoid_bounded_retains (key := .var n) (q := q) interval
    q.sources (if narrow then 1 else 32) addr k n).1
  cases narrow <;> simpa [save,single,position?,bounds,record,
    show (Info.bounded lo hi).isUnsigned = true from rfl] using kept

/-- A store through a bounded name still supplies the next load at the
    same name, even when the stored binding is itself only bounded. -/
private theorem save_bounded_source {n k lo hi} (bounds : q.get n = .bounded lo hi)
    (typed : (q.get k).isUnsigned = true) :
    (save q (.apply "overlay" [] [.buffer,.var n,.apply "pack_bytes" [.uint 256] [.var k]])).sources =
      (.var n,k)::(avoid q q.sources (.var n) 32).take 3 := by
  simp [save,single,position?,bounds,record,typed,needsSource,
    show (Info.bounded lo hi).isUnsigned = true from rfl]

private def word (a : Expr) :=
  Expr.apply "unpack_bytes" [.uint 256]
    [.apply "slice_zero_padded" [] [.buffer,a,.literal (.uint 32)]]

private theorem observed {a v} (h : q.holds m x) (pos : Position q a)
    (hit : fetch m x (word a) = some v) :
    ∃ p, pos.key.resolve x = some p ∧ v = .uint (MachineState.readWord m p) := by
  obtain ⟨_,read,answer⟩ := Fact.one hit
  obtain ⟨_,_,_,left,right,width,sliced⟩ := Fact.three read
  cases left
  cases width
  obtain ⟨p,rfl,whereAt⟩ := pos.found h right
  have cut := (Fact.window m p 32).symm.trans sliced
  cases cut
  rw [show (32 : UInt256).toNat = 32 from rfl,oneValue,Bytes.unpackWord_value _ (Proof.Memory.read_size _ _ 32)] at answer
  exact ⟨_,whereAt,(Option.some.inj answer).symm⟩

/-- Consult the live binding at each load so a guard can tighten its bounds
    between reads. Only interval facts change the usual unsigned result. -/
@[inline] private def forwarded (i : Info) : Info :=
  match i with
  | .bounded .. => i
  | _ => .unsigned

private theorem forwarded_matches {i : Info} {w : UInt256} (known : i.matches (.uint w)) :
    (forwarded i).matches (.uint w) := by
  cases i with
  | bounded => exact known
  | _ => exact ⟨w,rfl⟩

private def values (q : Context) (addr : Operand) (info : Info) : Post := fun m x vs =>
  q.holds m x ∧ ∃ p, addr.resolve x = some p ∧ vs = [.uint (MachineState.readWord m p)] ∧
    info.matches (.uint (MachineState.readWord m p))

private def remember (q : Context) (addr : Operand) (n : Nat) (info : Info) : Context :=
  let q' := q.push n info
  -- A hot reload refreshes its own slot without evicting an
  -- unrelated live word. Shadowed names have already been removed.
  {q' with sources := (addr,n)::(q'.sources.filter fun source => decide (source.1 ≠ addr)).take 3}

private theorem learned {addr n vs info} (fresh : addr ≠ Operand.var n) (held : values q addr info m x vs) :
    ∃ v, vs = [v] ∧ (remember q addr n info).holds m ((n,v)::x) := by
  obtain ⟨pre,p,atPos,same,known⟩ := held
  have h := Context.add pre n known
  refine ⟨_,same,h.contents,h.definitions,?_,h.initial⟩
  intro a k mem
  rcases List.mem_cons.mp mem with eq | tail
  · cases eq; exact ⟨p,(Sources.unshadowed fresh _ x).trans atPos,by simp⟩
  · exact h.shared _ _ (List.mem_filter.mp (List.mem_of_mem_take tail)).1

structure Read (q : Context) (n : Nat) (e : Expr) where
  next : Context
  output : Expr
  edits : Nat
  valid : ∀ {dead u v}, Tail dead next.holds u v →
    Tail dead q.holds (.bind false [some n] e u) (.bind false [some n] output v)

private def result (q : Context) (n : Nat) (p : Operand) (fresh : p ≠ .var n) (fees : List Fee)
    {src dst : Expr} (edits : Nat) (info : Info) (ok : Prefix q.holds src dst (values q p info)) :
    Read q n (.meter fees src) :=
  ⟨remember q p n info,.meter (q.adjustFees false fees) dst,edits,
    fun tail => Tail.bind (Prefix.priced (fees := fees) false ok) (learned fresh) tail⟩

/-- A later load may reuse an earlier load or a value supplied by MSTORE.
    Always pay the second load at its own site. A first unknown load
    teaches the environment its result without changing the expression. -/
def read? (q : Context) (n : Nat) : (e : Expr) → Option (Read q n e)
  | .meter fees (.apply "unpack_bytes" [.uint 256]
      [.apply "slice_zero_padded" [] [.buffer,a,.literal (.uint size)]]) => do
    guard (!q.pristine)
    let pos ← position? q a
    if let .const p := pos.key then guard (readCells q.buffer p).isNone
    if width : size = 32 then
      if ok : admissible true limit (word a) ∧ pos.key ≠ .var n then
        let found := q.sources.find? (fun link => link.1 == pos.key)
        match eq : found with
        | some (addr,k) =>
          have present := List.mem_of_find?_eq_some eq
          have equal := List.find?_some eq
          have same : addr = pos.key := eq_of_beq equal
          return width.symm ▸ result q n pos.key ok.2 fees 1 (forwarded (q.get k)) (dst := .var k)
            (Prefix.pure (v := .var k) ok.1 (limit' := k+1) (decide_eq_true (Nat.lt_succ_self k)) (by
              intro m x v h hit
              obtain ⟨p,whereAt,rfl⟩ := observed h pos hit
              obtain ⟨t,other,get⟩ := h.shared pos.key k (same ▸ present)
              cases whereAt.symm.trans other
              exact ⟨get,h,p,whereAt,rfl,forwarded_matches (h.definitions.1 k _ get)⟩))
        | none =>
          return width.symm ▸ result q n pos.key ok.2 fees 0 .unsigned
            (Prefix.pure ok.1 ok.1 (by
              intro m x v h hit
              obtain ⟨p,whereAt,eq⟩ := observed h pos hit
              exact ⟨hit,h,p,whereAt,by rw [eq],_,rfl⟩))
      else none
    else none
  | _ => none

/-- At a fixed address the next read will consult the new name, including
    any refinement of its bounds that preserves the source list. -/
private theorem read_source {k} (n : Nat) (p : UInt256) (fees : List Fee)
    (active : q.pristine = false) (miss : readCells q.buffer p.toNat = none)
    (source : q.sources.find? (fun link => link.1 == .const p.toNat) = some (.const p.toNat,k)) :
    ∃ r, read? q n (.meter fees (word (.literal (.uint p)))) = some r ∧
      r.output = .meter (q.adjustFees false fees) (.var k) ∧ r.edits = 1 ∧
      r.next.get n = (match q.get k with | .bounded lo hi => .bounded lo hi | _ => .unsigned) ∧
      r.next.sources.find? (fun link => link.1 == .const p.toNat) = some (.const p.toNat,n) ∧
      r.next.sources.length ≤ 4 := by
  have ok : admissible true limit (word (.literal (.uint p))) = true := by rfl
  unfold word
  simp [read?,position?,active,miss,guard,ok]
  split <;> rename_i hit <;> cases source.symm.trans hit
  refine ⟨_,rfl,rfl,rfl,?_,?_,?_⟩
  · change (q.push n (forwarded (q.get k))).get n = _
    rw [Context.get_push,ite_eq_left rfl]
    cases q.get k <;> rfl
  · simp [result,remember]
  · exact Nat.succ_le_succ (List.length_take_le ..)

end Sources
end Decompiler.High.Track
