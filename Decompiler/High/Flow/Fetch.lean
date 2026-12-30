import Decompiler.Proof.Bytes
import DecompilerBase.Formal.Step

/-!
Share the 256 byte classifications between the abstract walk and the
certificate builder. A push reads directly from the supplied code.
Truncation and instructions beyond its end follow the reference decoder.
-/
namespace Decompiler.High.Flow.Fetch
open EvmSemantics EVM
open DecompilerBase.Formal (Imm)

@[inline] private def step (n : Nat) (b : UInt8) := n * 256 + b.toNat

private def read (src : ByteArray) (p value : Nat) : Nat → Nat
  | 0 => value
  | n+1 => if h : p < src.size then read src (p+1) (step value src[p]) n else value

private theorem one (src : ByteArray) (p : Nat) (ok : p < src.size) :
    (src.extract p (p+1)).data.toList = [src[p]] := by
  apply List.ext_getElem
  · simp only [Array.length_toList,ByteArray.size_data,ByteArray.size_extract,List.length_singleton]
    omega
  · intro i hi h
    have : i = 0 := by simp at h; omega
    subst i
    rw [Array.getElem_toList]
    exact ByteArray.getElem_extract ..

private theorem read_eq (src : ByteArray) (p value n : Nat) :
    read src p value n = (src.extract p (p+n)).data.toList.foldl step value := by
  induction n generalizing p value with
  | zero => simp [read]
  | succ n ih =>
    rw [read]
    split
    · rename_i ok
      rw [ByteArray.extract_eq_extract_append_extract (p+1) (by omega) (by omega),
        ByteArray.data_append, Array.toList_append,one src p ok,List.singleton_append,List.foldl_cons,
        ih,show p+1+n=p+(n+1) by omega]
    · rw [ByteArray.extract_eq_empty_iff.mpr (by omega)]
      rfl

/-- Extending a partial word by at most `n` bytes adds at most `n` bytes
    to its width, even when the source ends early. -/
private theorem read_lt (src : ByteArray) (p v k n : Nat) (hv : v < 256^k) :
    read src p v n < 256^(k+n) := by
  induction n generalizing p v k with
  | zero => exact hv
  | succ n ih =>
    rw [read]
    split
    · rename_i h
      rw [show k+(n+1) = k+1+n by omega]
      apply ih
      rw [Nat.pow_succ,step]
      have := src[p].toNat_lt
      omega
    · rw [← Nat.add_assoc,Nat.pow_succ]
      have := Nat.pow_le_pow_right (by decide : 0 < 256) (Nat.le_add_right k n)
      omega

private theorem fitsWord (src : ByteArray) (start n : Nat) (width : n < 33) :
    read src start 0 n < UInt256.size := by
  have lt := read_lt src start 0 0 n (by decide)
  rw [Nat.zero_add] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0 < 256)
    (show n ≤ 32 from Nat.le_of_lt_succ width))

/-- Assemble six bytes at a time so each intermediate group fits in
    a small natural on 64-bit hosts. Read two- and four-byte tails with
    one bounds check. The bytewise reader handles truncated groups. -/
private def readGroups (src : ByteArray) (p v : Nat) : Nat → Nat
  | n+6 =>
    if h : p+5 < src.size then
      let a := src[p]'(by omega)
      let b := src[p+1]'(by omega)
      let c := src[p+2]'(by omega)
      let d := src[p+3]'(by omega)
      let e := src[p+4]'(by omega)
      let f := src[p+5]
      let block := step (step (step (step (step a.toNat b) c) d) e) f
      readGroups src (p+6) ((v <<< 48) + block) n
    else read src p v (n+6)
  | 4 =>
    if h : p+3 < src.size then
      let a := src[p]'(by omega)
      let b := src[p+1]'(by omega)
      let c := src[p+2]'(by omega)
      let d := src[p+3]
      (v <<< 32) + step (step (step a.toNat b) c) d
    else read src p v 4
  | 2 =>
    if h : p+1 < src.size then
      (v <<< 16) + step (src[p]'(by omega)).toNat src[p+1]
    else read src p v 2
  | n => read src p v n

private theorem groups_eq (src : ByteArray) (p v : Nat) :
    ∀ n, readGroups src p v n = read src p v n
  | 0 => rfl
  | 1 => rfl
  | 2 => by
    rw [readGroups]
    split
    · rename_i h
      rw [read,dite_eq_left (by omega),read,dite_eq_left h,read]
      simp only [step,Nat.shiftLeft_eq,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
    · rfl
  | 3 => rfl
  | 4 => by
    rw [readGroups]
    split
    · rename_i h
      rw [read,dite_eq_left (by omega),read,dite_eq_left (by omega),
        read,dite_eq_left (by omega),read,dite_eq_left h,read]
      simp only [step,Nat.shiftLeft_eq,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
    · rfl
  | 5 => rfl
  | n+6 => by
    rw [readGroups]
    split
    · rename_i h
      rw [read,dite_eq_left (by omega),read,dite_eq_left (by omega),
        read,dite_eq_left (by omega),read,dite_eq_left (by omega),
        read,dite_eq_left (by omega),read,dite_eq_left h,groups_eq src _ _ n]
      simp only [step,Nat.shiftLeft_eq,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
    · rfl

private def single := Array.ofFn fun i : Fin 256 =>
  some (Operation.Push ⟨1⟩,some (UInt256.ofNat i.val,1))

private def pushes := Array.ofFn fun i : Fin 33 => Operation.Push ⟨i⟩

private def push (src : ByteArray) (start : Nat) (p : Operation.PushOp) :
    Option (Operation × Imm) :=
  some (.Push p,some (UInt256.ofNat (read src start 0 p.width.val),p.width.val))

/-- PUSH0 and PUSH1 have only 257 possible results. Share the complete
    decoded pair, retaining the pinned zero value for a truncated PUSH1. -/
@[inline] private def readPush (src : ByteArray) (start : Nat) (p : Operation.PushOp) :
    Option (Operation × Imm) :=
  let n := p.width.val
  if n = 0 then some (.Push ⟨0⟩, some (0,0))
  else if n = 1 then
    let b := if h : start < src.size then src[start] else 0
    single[b.toNat]'(by simpa [single] using b.toNat_lt)
  else
    have ok : readGroups src start 0 n < UInt256.size := by
      rw [groups_eq]
      exact fitsWord src start n p.width.isLt
    let v : UInt256 := ⟨⟨readGroups src start 0 n,ok⟩⟩
    some (pushes[n]'(by simpa only [pushes,Array.size_ofFn] using p.width.isLt),some (v,n))

@[csimp] private theorem push_eq : push = readPush := by
  funext src start p
  rcases p with ⟨⟨n,lt⟩⟩
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      simp only [push,readPush,Nat.succ_ne_zero,ite_false,ite_true,single,Array.getElem_ofFn]
      by_cases ok : start < src.size <;> simp [read,ok,step]
    | succ n =>
      have below := fitsWord src start (n+2) lt
      simp [push,readPush,pushes,groups_eq,UInt256.ofNat,Fin.ofNat,Nat.mod_eq_of_lt below]

private inductive Class where
  | ready (result : Option (Operation × Imm))
  | push (op : Operation.PushOp)
  | extended

private def classify : Option Operation → Class
  | none => .ready none
  | some (.Push p) => .push p
  | some (.DupN _) | some (.SwapN _) | some (.Exchange _) => .extended
  | some op => .ready (if op.availableInFork .Osaka then some (op,none) else none)

private def table := Array.ofFn fun i : Fin 256 => classify (Decode.opcodeOf (UInt8.ofNat i))

@[inline] private def kind (b : UInt8) := table[b.toNat]'(by simpa [table] using b.toNat_lt)

private theorem kind_eq (b : UInt8) : kind b = classify (Decode.opcodeOf b) := by
  simp [kind,table]

def decode (src : ByteArray) (pc : Nat) : Option (Operation × Imm) :=
  if h : pc < src.size then
    match kind src[pc] with
    | .ready result => result
    | .extended => DecompilerBase.Formal.decode src pc
    | .push p => push src (pc+1) p
  else some (.STOP,none)

theorem decode_eq (src : ByteArray) (pc : Nat) :
    decode src pc = DecompilerBase.Formal.decode src pc := by
  unfold decode
  split
  · rename_i ok
    rw [kind_eq]
    cases op : Decode.opcodeOf src[pc] with
    | none => simp [classify,DecompilerBase.Formal.decode,Decode.decodeAt,ok,op]
    | some op' =>
      cases op' <;> try rfl
      all_goals simp only [classify,DecompilerBase.Formal.decode,Decode.decodeAt,dite_eq_left ok,op,
        bind,Option.bind, pure]
      all_goals try rfl
      case Push p =>
        have yes : (Operation.Push p).availableInFork .Osaka = true := by
          simp only [Operation.availableInFork]
          split <;> decide
        rw [ite_eq_left yes,push,read_eq,Data.Bytes.bytesToBigEndianNat,Proof.Memory.list_eq]; rfl
  · rename_i past
    unfold DecompilerBase.Formal.decode Decode.decodeAt
    rw [dite_eq_right past]
    rfl

end Decompiler.High.Flow.Fetch
