import Decompiler.High.Track.Params
import Decompiler.High.Track.Reads

/-!
Read and write footprints of the two final operands of a message.
They are computed from the expressions actually evaluated by the
primitive. A zero length is useful even when the address is unknown.
-/
namespace Decompiler.High.Track.Transfer
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Erase Simplify
open private Decompiler.High.Track.Fact.two from Decompiler.High.Track.Values

structure Range where
  pos : Option UInt256 := none
  len : Option UInt256 := none

def Range.fits (r : Range) (p n : UInt256) : Prop :=
  (∀ v, r.pos = some v → p = v) ∧ (∀ v, r.len = some v → n = v)

def Range.demand (r : Range) : Need :=
  match r.len with
  | none => .full
  | some n => if n.toNat = 0 then .free else r.pos.elim .full (window · n)

theorem Range.read {r : Range} {m k : ByteArray} {p n : UInt256} (ok : r.fits p n)
    (h : r.demand.holds m k) :
    MachineState.readPadded m p.toNat n.toNat = MachineState.readPadded k p.toNat n.toNat := by
  unfold demand at h
  cases size : r.len with
  | none => rw [size] at h; change m = k at h; rw [h]
  | some len =>
    rw [size] at h
    dsimp only at h
    rw [ok.2 len size]
    split at h
    next zero =>
      apply Need.read
      exact fun i lo hi => by dsimp only at lo hi; omega
    cases place : r.pos with
    | none => rw [place] at h; change m = k at h; rw [h]
    | some i =>
      rw [place] at h
      rw [ok.1 i place]
      exact Need.read h

private def Range.safe (r : Range) (addr : Nat) : Bool :=
  match r.pos,r.len with
  | _,some n => n.toNat == 0 || r.pos.any fun p => addr+32 ≤ p.toNat || p.toNat+n.toNat ≤ addr
  | some p,none => addr+32 ≤ p.toNat
  | none,none => false

def Range.keep (r : Range) (cells : Track.Cells) := cells.filter (fun c => r.safe c.1)

private theorem Range.gap {r : Range} {p n : UInt256} (ok : r.fits p n) {addr}
    (h : r.safe addr = true) :
    addr+32 ≤ p.toNat ∨ p.toNat+n.toNat ≤ addr ∨ n.toNat = 0 := by
  unfold safe at h
  cases pos : r.pos <;> cases len : r.len <;> simp [pos,len] at h
  all_goals
    try rw [ok.1 _ pos]
    try rw [ok.2 _ len]
    omega

theorem Range.returned {r : Range} {p n : UInt256} {m cells} (ok : r.fits p n)
    (known : represents m cells) (out : ByteArray) :
    represents (State.writeReturn m out p.toNat n.toNat) (r.keep cells) := by
  intro addr v mem
  obtain ⟨found,safe⟩ := List.mem_filter.mp mem
  have away := Range.gap (addr := addr) ok safe
  unfold State.writeReturn
  dsimp only
  split
  · exact known _ _ found
  rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (by rw [ByteArray.size_extract]; omega)]
  exact known _ _ found

def Range.retained (r : Range) (ls : Sources) := ls.filter fun (a,_) => match a with
  | .const p => r.safe p
  | .var _ => r.len.any (·.toNat == 0)

theorem Range.returned_sources {r : Range} {p n : UInt256} {m x ls} (ok : r.fits p n)
    (known : sourcesHold m x ls) (out : ByteArray) :
    sourcesHold (State.writeReturn m out p.toNat n.toNat) x (r.retained ls) := by
  intro key k mem
  obtain ⟨found,safe⟩ := List.mem_filter.mp mem
  obtain ⟨addr,atPos,word⟩ := known _ _ found
  refine ⟨addr,atPos,?_⟩
  have away : addr+32 ≤ p.toNat ∨ p.toNat+n.toNat ≤ addr ∨ n.toNat = 0 := by
    cases key with
    | const pos =>
      cases atPos
      exact Range.gap ok safe
    | var id =>
      right; right
      change r.len.any (·.toNat == 0) = true at safe
      cases size : r.len with
      | none => rw [size] at safe; contradiction
      | some count => rw [ok.2 count size]; simpa [size] using safe
  unfold State.writeReturn
  dsimp only
  split
  · exact word
  rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (by rw [ByteArray.size_extract]; omega)]
  exact word

def estimate (q : Context) : EvmLang.High.Expr → Range
  | .apply "buffer.view" [] [p,n] => ⟨(Fact.atom q p).info.word?,(Fact.atom q n).info.word?⟩
  | _ => {}

private theorem viewValue {a b : Scalar} {p n}
    (h : oneValue "buffer.view" [] [a,b] = some (.view p n)) :
    a.numeric = some p ∧ b.numeric = some n := by
  cases a <;> cases b <;> try contradiction
  all_goals cases h; exact ⟨rfl,rfl⟩

private theorem fits {q : Context} {m x p n} (pre : q.holds m x) (e : EvmLang.High.Expr)
    (hit : fetch m x e = some (.view p n)) : (estimate q e).fits p n := by
  unfold estimate
  split
  · rename_i a b
    obtain ⟨u,v,first,last,result⟩ := Decompiler.High.Track.Fact.two hit
    obtain ⟨pos,len⟩ := viewValue result
    constructor
    · intro w found
      rw [Info.known ((Fact.atom q a).sound pre first) found] at pos
      exact (Option.some.inj pos).symm
    · intro w found
      rw [Info.known ((Fact.atom q b).sound pre last) found] at len
      exact (Option.some.inj len).symm
  · simp [Range.fits]

def ranges (q : Context) (args : List EvmLang.High.Expr) : Range × Range :=
  match args.reverse with
  | output::input::_ => (estimate q input,estimate q output)
  | _ => ({},{})

private theorem suffix {m x vs input output} (xs : List EvmLang.High.Expr)
    (hit : readArgs m x (xs ++ [input,output]) = some vs) :
    ∃ a b, fetch m x input = some a ∧ fetch m x output = some b ∧ vs.reverse.take 2 = [b,a] := by
  induction xs generalizing vs with
  | nil =>
    unfold readArgs at hit
    cases a : readTerm (some (.bytes m.data.toList)) x input <;>
      cases b : readTerm (some (.bytes m.data.toList)) x output <;> simp [readTerms,a,b] at hit
    subst vs; exact ⟨_,_,a,b,rfl⟩
  | cons e es ih =>
    unfold readArgs at hit
    cases h : readTerm (some (.bytes m.data.toList)) x e <;>
      cases rest : readTerms (some (.bytes m.data.toList)) x (es ++ [input,output]) <;>
        simp [readTerms,h,rest] at hit
    subst vs
    obtain ⟨a,b,first,last,eq⟩ := ih rest
    refine ⟨a,b,first,last,?_⟩
    rw [List.reverse_cons,List.take_append_of_le_length]
    · exact eq
    have len := congrArg List.length eq
    rw [List.length_take] at len
    simp only [List.length_cons,List.length_nil] at len
    omega

theorem ranges_ok {q : Context} {m x vs args} {p : Params} (pre : q.holds m x)
    (hit : readArgs m x args = some vs) (endAt : p.views vs) :
    (ranges q args).1.fits p.i p.n ∧ (ranges q args).2.fits p.o p.size := by
  unfold ranges
  split
  · rename_i output input rest eq
    have path : args = rest.reverse ++ [input,output] := by
      rw [← List.reverse_reverse args,eq]; simp
    rw [path] at hit
    obtain ⟨a,b,first,last,pair⟩ := suffix _ hit
    unfold Params.views at endAt
    cases pair.symm.trans endAt
    exact ⟨fits pre _ first,fits pre _ last⟩
  · exact ⟨by simp [Range.fits],by simp [Range.fits]⟩

end Decompiler.High.Track.Transfer
