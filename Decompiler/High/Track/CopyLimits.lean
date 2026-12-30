import Decompiler.High.Track.Values

/-!
Forward memory facts through successful external copies. The operands
have inclusive word bounds. All endpoints of the physical write and
the 32-byte reads are computed in natural byte offsets.
-/
namespace Decompiler.High.Track.CopyLimits
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

@[inline] private def outside (first : Nat) (past : Option Nat) (lo hi : Nat) : Bool :=
  hi+32 ≤ first || past.any (· ≤ lo)

/-- Compute the exclusive end once. An unknown length still allows
    reads wholly before the first possible destination. Check variable
    keys against their current bounds, including guard refinements. -/
def after (q : Context) (dst len : Info) : Context :=
  let width := len.interval?
  let empty := width.any (·.2 == 0)
  let kept :=
    if empty then (q.buffer,q.sources) else
    match dst.interval? with
    | none => ([],[])
    | some (first,last) =>
      let past := width.map (fun w => last+w.2)
      (q.buffer.filter fun (a,_) => outside first past a a,
       q.sources.filter fun (key,_) => match key with
        | .const a => outside first past a a
        | .var i => (q.get i).interval?.any (fun (lo,hi) => outside first past lo hi))
  {q with buffer := kept.1, sources := kept.2, pristine := q.pristine && empty}

/-- An exact or bounded zero length preserves the whole context,
    even with no information about the destination. -/
theorem after_zero (q : Context) (dst : Info) {len : Info} {w : Nat × Nat}
    (hit : len.interval? = some w) (zero : w.2 = 0) : after q dst len = q := by
  simp [after,hit,zero]

/-- Every word starting in `[lo,hi]` misses the possible write. -/
def Apart (dst len : Info) (lo hi : Nat) : Prop :=
  ∃ d, dst.interval? = some d ∧
    (hi+32 ≤ d.1 ∨ ∃ w, len.interval? = some w ∧ d.2+w.2 ≤ lo)

/-- Exact membership for both kinds of source and every fixed word.
    A zero upper bound also preserves sources with no known address. -/
theorem retained (q : Context) (dst len : Info) :
    let next := after q dst len
    let empty := ∃ w, len.interval? = some w ∧ w.2 = 0
    (∀ a v, (a,v) ∈ next.buffer ↔ (a,v) ∈ q.buffer ∧ (empty ∨ Apart dst len a a)) ∧
    (∀ a k, (.const a,k) ∈ next.sources ↔
      (.const a,k) ∈ q.sources ∧ (empty ∨ Apart dst len a a)) ∧
    (∀ i k, (.var i,k) ∈ next.sources ↔ (.var i,k) ∈ q.sources ∧
      (empty ∨ ∃ r, (q.get i).interval? = some r ∧ Apart dst len r.1 r.2)) ∧
    (next.pristine = true ↔ q.pristine = true ∧ empty) := by
  cases hd : dst.interval? <;> cases hw : len.interval? <;>
    simp [after,hd,hw,outside,Apart,Option.any_eq_true]
  all_goals
    rename_i w
    by_cases zero : w.2 = 0 <;> simp [zero,Option.any_eq_true]

private theorem bounds {i : Info} {p : UInt256} {r : Nat × Nat}
    (h : i.matches (.uint p)) (hit : i.interval? = some r) :
    r.1 ≤ p.toNat ∧ p.toNat ≤ r.2 := by
  obtain ⟨_,eq,inside⟩ := Info.interval h hit
  cases eq
  exact inside

theorem ok {q : Context} {dst len : Info} {m : ByteArray} {x : Locals} {data : ByteArray}
    {p n : UInt256} (pre : q.holds m x) (pos : dst.matches (.uint p))
    (width : len.matches (.uint n)) (size : data.size = n.toNat) :
    (after q dst len).holds (MachineState.writeBytes m data p.toNat) x := by
  by_cases empty : ∃ w, len.interval? = some w ∧ w.2 = 0
  · obtain ⟨w,hit,zero⟩ := empty
    have small := (bounds width hit).2
    have noBytes : data.size = 0 := by omega
    rw [after_zero q dst hit zero,MachineState.writeBytes,ite_eq_left noBytes]
    exact pre
  have same {lo hi a : Nat} (lower : lo ≤ a) (upper : a ≤ hi) (apart : Apart dst len lo hi) :
      MachineState.readWord (MachineState.writeBytes m data p.toNat) a =
        MachineState.readWord m a := by
    obtain ⟨d,hit,gap⟩ := apart
    have place := bounds pos hit
    rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ ?_]
    · rfl
    rcases gap with left | ⟨w,known,right⟩
    · omega
    · have count := (bounds width known).2
      omega
  obtain ⟨cells,fixed,dynamic,initial⟩ := retained q dst len
  simp only [empty,false_or,and_false] at cells fixed dynamic initial
  refine ⟨?_,pre.definitions,?_,fun h => False.elim (initial.mp h)⟩
  · intro a v mem
    obtain ⟨old,apart⟩ := (cells a v).mp mem
    rw [same (Nat.le_refl _) (Nat.le_refl _) apart]
    exact pre.contents a v old
  · intro key k mem
    cases key with
    | const a =>
      obtain ⟨old,apart⟩ := (fixed a k).mp mem
      obtain ⟨p,atPos,word⟩ := pre.shared _ _ old
      cases atPos
      refine ⟨a,rfl,?_⟩
      rw [same (Nat.le_refl _) (Nat.le_refl _) apart]
      exact word
    | var i =>
      obtain ⟨old,r,hit,apart⟩ := (dynamic i k).mp mem
      obtain ⟨a,atPos,word⟩ := pre.shared _ _ old
      refine ⟨a,atPos,?_⟩
      rw [Operand.resolve] at atPos
      cases get : x.lookup i with
      | none => rw [get] at atPos; contradiction
      | some v =>
        obtain ⟨w,rfl,lo,hi⟩ := Info.interval (pre.definitions.1 i v get) hit
        rw [get] at atPos
        cases atPos
        rw [same lo hi apart]
        exact word

private theorem index {q : Context} {m x e p} (pre : q.holds m x) (fact : Fact q e)
    (hit : (fetch m x e).bind Scalar.numeric = some p) : fact.info.matches (.uint p) := by
  obtain ⟨v,read,num⟩ := Option.bind_eq_some_iff.mp hit
  have known := fact.sound pre read
  cases v <;> cases num
  · exact known
  · cases kind : fact.info <;> rw [kind] at known <;> simp [Info.matches,Bytes.snapshot] at known ⊢

/-- Successful slice and overlay indices can be signed. A signed
    scalar can only match unknown information. -/
theorem ok_of_fetch {q : Context} {m x a b p n} {data : ByteArray}
    (pre : q.holds m x) (dst : Fact q a) (len : Fact q b)
    (pos : (fetch m x a).bind Scalar.numeric = some p)
    (width : (fetch m x b).bind Scalar.numeric = some n) (size : data.size = n.toNat) :
    (after q dst.info len.info).holds (MachineState.writeBytes m data p.toNat) x :=
  ok pre (index pre dst pos) (index pre len width) size

end Decompiler.High.Track.CopyLimits
