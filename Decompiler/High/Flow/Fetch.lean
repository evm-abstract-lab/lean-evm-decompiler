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

private def step (n : Nat) (b : UInt8) := n * 256 + b.toNat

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

private def kind (b : UInt8) := table[b.toNat]'(by simpa [table] using b.toNat_lt)

private theorem kind_eq (b : UInt8) : kind b = classify (Decode.opcodeOf b) := by
  simp [kind,table]

def decode (src : ByteArray) (pc : Nat) : Option (Operation × Imm) :=
  if h : pc < src.size then
    match kind src[pc] with
    | .ready result => result
    | .extended => DecompilerBase.Formal.decode src pc
    | .push p =>
      let n := p.width.val
      some (.Push p,some (UInt256.ofNat (read src (pc+1) 0 n),n))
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
        rw [ite_eq_left yes,read_eq,Data.Bytes.bytesToBigEndianNat,Proof.Memory.list_eq]; rfl
  · rename_i past
    unfold DecompilerBase.Formal.decode Decode.decodeAt
    rw [dite_eq_right past]
    rfl

end Decompiler.High.Flow.Fetch
