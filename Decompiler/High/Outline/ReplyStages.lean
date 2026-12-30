import Decompiler.High.Outline.ReplyCells
import Decompiler.High.Outline.ReplyCopy
import Decompiler.High.Outline.ReplyFees

/-!
Match one complete nonempty reply. The size from the initial sample
can be reused exactly while the physical return data remains unchanged.
The source image can change at each of the three original writes.
-/
namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured

variable {s t : State} {x y : Locals} {n p : UInt256} {i j : Nat}
  {e f : EvmLang.High.Expr} {fs gs : List Fee} {Q T : Result}

private theorem weaken (h : Together s x y e f Q)
    (more : ∀ {t vs ws}, Q t vs ws → T t vs ws) : Together s x y e f T := by
  intro d d' buf pc a b R live top next
  exact h live top (fun active clear facts => next active clear (more facts))

private theorem pay (bills : Bills x y fs gs)
    (run : ∀ {t : State}, t.memory = s.memory → t.returnData = s.returnData → Together t x y e f Q) :
    Together s x y (.meter fs e) (.meter gs f) Q := by
  intro d d' buf pc a b R live top next
  exact bills.enter live top (fun active clear mem data => run mem data active clear next)

private def Reads (s : State) (v : UInt256) :=
  Word fun t w => t.memory = s.memory ∧ t.returnData = s.returnData ∧ w = .uint v

private theorem readPaid (bills : Bills x y fs gs) {val : UInt256}
    (read : ∀ {t : State}, t.memory = s.memory →
      Together t x y e f (Word fun z w => z = t ∧ w = .uint val)) :
    Together s x y (.meter fs e) (.meter gs f) (Reads s val) := by
  apply pay bills
  intro t mem reply
  apply weaken (read mem)
  rintro _ _ _ ⟨w,rfl,rfl,rfl,rfl⟩
  exact ⟨_,rfl,rfl,mem,reply,rfl⟩

private theorem firstRead (c : Costs) (len : UInt256.ofNat s.returnData.size = n)
    (arg : y.lookup 0 = some (.uint n)) :
    Together s x y (.meter (fixed c.first) size) (.meter (fixed c.first ++ [.fixed 2]) (.var 0))
      (Reads s n) := by
  intro d d' buf pc a b R live top next
  apply Bills.prepend (more := [.fixed 2]) (.fixed c.first) live top
  intro t active clear mem data
  have same : UInt256.ofNat t.returnData.size = n := by rw [data,len]
  apply sizeLocal same arg active clear
  rintro z _ _ h k ⟨w,rfl,rfl,kept,reply,rfl⟩
  exact next h k ⟨_,rfl,rfl,kept.trans mem,reply.trans data,rfl⟩

private theorem savePaid (bills : Bills x y fs gs)
    (save : ∀ {t : State}, t.memory = s.memory →
      Together t x y e f (Image fun z => z.returnData = t.returnData)) :
    Together s x y (.meter fs e) (.meter gs f) (Image fun t => t.returnData = s.returnData) := by
  apply pay bills
  intro t mem data
  apply weaken (save mem)
  rintro z vs ws ⟨left,right,ok⟩
  exact ⟨left,right,ok.trans data⟩

private theorem keep {v w : Scalar} (diff : i ≠ j) (h : x.lookup i = some v) :
    ((j,w)::x).lookup i = some v := by simp [List.lookup,beq_eq_false_iff_ne.mpr diff,h]

private theorem newest (i : Nat) (v : Scalar) (tail : Locals) :
    ((i,v)::tail).lookup i = some v := by simp [List.lookup]

/-- The original length and cursor stay in scope on both sides. No
    claim about the current buffer survives an intervening assignment. -/
private structure Frame (i : Nat) (n p : UInt256) (s : State) (x y : Locals) : Prop where
  len : UInt256.ofNat s.returnData.size = n
  source : x.lookup i = some (.uint n)
  fromAddr : x.lookup (i+3) = some (.uint p)
  arg : y.lookup 0 = some (.uint n)
  data : y.lookup 2 = some (contents s.returnData)
  toAddr : y.lookup 3 = some (.uint p)

private theorem Frame.push {k : Nat} {w : Scalar} (h : Frame i n p s x y) (reply : t.returnData = s.returnData)
    (left : i+3 < j) (right : 3 < k) :
    Frame i n p t ((j,w)::x) ((k,w)::y) :=
  ⟨by rw [reply,h.len],keep (by omega) h.source,keep (by omega) h.fromAddr,
    keep (by omega) h.arg,keep (by omega) (by rw [reply,h.data]),keep (by omega) h.toAddr⟩

private theorem Frame.commit {k : Nat} (h : Frame i n p s x y) (reply : t.returnData = s.returnData)
    (right : 3 < k) : Frame i n p t x ((k,contents t.memory)::y) :=
  ⟨by rw [reply,h.len],h.source,h.fromAddr,keep (by omega) h.arg,
    keep (by omega) (by rw [reply,h.data]),keep (by omega) h.toAddr⟩

/-- Finish with the same two results and the newly installed byte image. -/
abbrev Deliver := ∀ {s : State} {x y : Locals} {i j : Nat} {n p : UInt256},
  x.lookup i = some (.uint n) → x.lookup j = some (.uint p) →
  y.lookup 0 = some (.uint n) → y.lookup 3 = some (.uint p) → y.lookup 10 = some (contents s.memory) →
  Together s x y (.tuple [.var i,.var j]) (.tuple [.var 0,.var 3,.var 10]) (Done n p)

private def sourceEnd (i : Nat) (c : Costs) :=
  commit [copyFee (i+10) (i+9)] (copy .buffer dataRead (i+10) (i+9)) <|
  .meter (fixed c.finish) (.tuple [.var i,.var (i+3)])

private def targetEnd (c : Costs) :=
  localBind 10 (.meter [copyFee 9 8] (copy (.var 7) (.var 2) 9 8)) <|
  .meter (fixed c.finish) (.tuple [.var 0,.var 3,.var 10])

private theorem copyLast (c : Costs) (deliver : Deliver) (h : Frame i n p s x y)
    (base : y.lookup 7 = some (contents s.memory))
    (source : x.lookup (i+9) = some (.uint n)) (actual : y.lookup 8 = some (.uint n))
    (addr : x.lookup (i+10) = some (.uint (p+32))) (dst : y.lookup 9 = some (.uint (p+32))) :
    Together s x y (sourceEnd i c) (targetEnd c) (Done n p) := by
  unfold sourceEnd targetEnd
  apply Together.store (P := fun _ => True)
  · apply pay (.copy addr dst source actual)
    intro t mem reply
    exact copyImage addr source dst actual (by rw [reply,h.data]) (by rw [mem,base])
  · intro t _
    apply pay (.fixed c.finish)
    intro z mem _
    exact deliver (y := (10,contents t.memory)::y) h.source h.fromAddr h.arg h.toAddr
      (by rw [mem]; exact newest ..)

private def sourceData (i : Nat) (c : Costs) :=
  localBind (i+9) lengthRead <|
  localBind (i+10) (.meter (fixed c.offset) (nextWord (i+3))) (sourceEnd i c)

private def targetData (c : Costs) :=
  localBind 8 (.meter [.fixed 2] (.var 0)) <|
  localBind 9 (.meter (fixed c.offset) (nextWord 3)) (targetEnd c)

private theorem writeData (c : Costs) (deliver : Deliver) (h : Frame i n p s x y)
    (base : y.lookup 7 = some (contents s.memory)) :
    Together s x y (sourceData i c) (targetData c) (Done n p) := by
  unfold sourceData targetData
  apply Together.bind (sizeLocal h.len h.arg)
  rintro t _ ⟨mem,reply,rfl⟩
  have k := h.push (w := .uint n) (k := 8) (j := i+9) reply (by omega) (by decide)
  apply Together.bind (readPaid (.fixed c.offset) (val := p+32)
    (fun _ => offset k.fromAddr k.toAddr))
  rintro z _ ⟨same,data,rfl⟩
  have more := k.push (w := .uint (p+32)) (k := 9) (j := i+10) data (by omega) (by decide)
  apply copyLast c deliver more
  · rw [same,mem]; exact base
  · exact keep (by omega) (newest ..)
  · rfl
  · exact newest ..
  · rfl

private def sourceHeader (i : Nat) (c : Costs) :=
  localBind (i+8) lengthRead <|
  commit (fixed c.header ++ [storeFee (i+3)]) (header .buffer (i+3) (i+8)) (sourceData i c)

private def targetHeader (c : Costs) :=
  localBind 6 (.meter [.fixed 2] (.var 0)) <|
  localBind 7 (.meter (fixed c.header ++ [storeFee 3]) (header (.var 5) 3 6)) (targetData c)

private theorem writeHeader (c : Costs) (deliver : Deliver) (h : Frame i n p s x y)
    (base : y.lookup 5 = some (contents s.memory)) :
    Together s x y (sourceHeader i c) (targetHeader c) (Done n p) := by
  unfold sourceHeader targetHeader
  apply Together.bind (sizeLocal h.len h.arg)
  rintro t _ ⟨mem,reply,rfl⟩
  have k := h.push (w := .uint n) (k := 6) (j := i+8) reply (by omega) (by decide)
  apply Together.store
  · apply savePaid (.header c.header k.fromAddr k.toAddr)
    intro z same
    exact headerImage (n := n) (by rw [same,mem]; exact base) k.fromAddr k.toAddr (newest ..) rfl
  · intro z data
    exact writeData c deliver (k.commit data (by decide)) (newest ..)

/-- Complete nonempty assembly. The number in each header is derived
    from the current frame, not from a guess at a successful call. -/
theorem produce (i : Nat) (c : Costs) (deliver : Deliver)
    (len : UInt256.ofNat s.returnData.size = n) (source : x.lookup i = some (.uint n))
    (arg : y.lookup 0 = some (.uint n)) (base : y.lookup 1 = some (contents s.memory))
    (reply : y.lookup 2 = some (contents s.returnData)) :
    Together s x y (payload i c) (build c) (Done n (cursor s)) := by
  unfold payload build
  apply Together.bind (readPaid (.cursor c.cursor) (val := cursor s) (by
    intro t mem
    have ptr : cursor s = cursor t := by simp [cursor,mem]
    rw [ptr]
    intro d d' buf pc a b R live top after
    exact readCursor (s := t) (x := x) (y := y) (by rw [mem,base]) live top after))
  rintro t _ ⟨same,data,rfl⟩
  have h : Frame i n (cursor s) t ((i+3,.uint (cursor s))::x) ((3,.uint (cursor s))::y) :=
    ⟨by rw [data,len],keep (by omega) source,newest ..,arg,by rw [data]; exact reply,rfl⟩
  apply Together.bind (firstRead c h.len h.arg)
  rintro z _ ⟨mem,returned,rfl⟩
  have k := h.push (w := .uint n) (k := 4) (j := i+4) returned (by omega) (by decide)
  apply Together.store
  · apply savePaid (.cursor c.allocate)
    intro more original
    exact allocateImage (n := n) (by rw [original,mem,same]; exact base)
      k.fromAddr k.toAddr (newest ..) rfl
  · intro final out
    exact writeHeader c deliver (k.commit out (by decide)) (newest ..)

end Decompiler.High.Outline.ReplyBuffer
