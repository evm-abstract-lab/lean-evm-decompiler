import Decompiler.High.Flow.Relative.Steps
import Decompiler.High.WordAlignment
import Decompiler.Memory.Range

/-!
An allocator can install a provisional cursor before the decoder checks
the signed length. Refine that read only on the passing edge and only
after verifying the equations for the current SSA names.
-/
namespace Decompiler.High.Flow.Relative
open EvmSemantics EVM Decompiler.MemoryRange
open Immutable (Holds)

private theorem land_comm (x y : UInt256) : x.land y = y.land x := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (x.toNat &&& y.toNat) % UInt256.size = (y.toNat &&& x.toNat) % UInt256.size
  rw [Nat.and_comm]

private theorem cancel (base n : UInt256) : (base.add n).sub base = n := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (UInt256.size-base.toNat+(base.toNat+n.toNat)%UInt256.size)%UInt256.size = n.toNat
  have baseLt : base.toNat < UInt256.size := base.val.isLt
  have nLt : n.toNat < UInt256.size := n.val.isLt
  rw [Nat.add_mod_mod,← Nat.add_assoc,Nat.sub_add_cancel (Nat.le_of_lt baseLt),Nat.add_mod_left,Nat.mod_eq_of_lt nLt]

/-- The successful arm of a signed return-length check. -/
def passes (base n : UInt256) : Prop :=
  (((base.add n).sub base).slt 32).isZero.toNat ≠ 0

/-- The provisional cursor is installed before the check. Use the
    following facts only on its successful arm. -/
def cursor (base n : UInt256) : UInt256 :=
  base.add ((n.add 31).land (UInt256.lnot 31))

theorem guard_range {base n : UInt256} (test : passes base n) :
    32 ≤ n.toNat ∧ n.toNat < 2^255 := by
  unfold passes at test
  rw [cancel] at test
  have large : ¬n.toSignedNat < (32 : UInt256).toSignedNat := by
    intro lt
    rw [UInt256.slt,ite_eq_left lt] at test
    exact test rfl
  rw [show (32 : UInt256).toSignedNat = 32 by rfl] at large
  have top : n.toNat < UInt256.size := n.val.isLt
  unfold UInt256.toSignedNat at large
  change ¬((if n.toNat < 2^255 then (n.toNat : Int) else (n.toNat : Int) - (2^256 : Nat)) < 32) at large
  change n.toNat < 2^256 at top
  split at large <;> omega

theorem cursor_range {base n : UInt256} (test : passes base n) (small : base.toNat ≤ 2^254) :
    (cursor base n).toNat = base.toNat + roundUp32 n.toNat ∧
    base.toNat + 32 ≤ (cursor base n).toNat ∧ (cursor base n).toNat + 192 < UInt256.size := by
  obtain ⟨lo,hi⟩ := guard_range test
  have max : n.toNat ≤ 2^255-1 := by omega
  obtain ⟨lower,upper⟩ := roundUp32_bounds max
  have clear : ((n.add 31).land (UInt256.lnot 31)).toNat = roundUp32 n.toNat := by
    rw [land_comm,WordAlignment.clearLowFive]
    exact rounded_word_value n max
  have room : base.toNat + roundUp32 n.toNat + 192 < UInt256.size := by
    change _ < 2^256
    omega
  have exactValue : (cursor base n).toNat = base.toNat + roundUp32 n.toNat := by
    change (base.toNat + ((n.add 31).land (UInt256.lnot 31)).toNat) % UInt256.size = _
    rw [clear,Nat.mod_eq_of_lt (by omega)]
  exact ⟨exactValue,by omega,by omega⟩

private def Known (i : Facts) (op : IR.Binary) (p a b : Arg) : Prop :=
  ∀ {src base env}, Holds src base env i.image base →
    ∃ x y, a.word env = some x ∧ b.word env = some y ∧ p.word env = some (op.apply x y)

private def equation? (op : IR.Binary) (p : Arg) :
    (i : Facts) → Option ((a : Arg) × (b : Arg) × PLift (Known i op p a b))
  | .empty => none
  | .word old _ _ => do
    let ⟨a,b,ok⟩ ← equation? op p old
    return ⟨a,b,⟨by intro src base env h; cases h with | read prev _ _ => exact ok.down prev⟩⟩
  | .binary old f a b r => do
    if eq : f = op ∧ r = p then
      return ⟨a,b,⟨by
        obtain ⟨rfl,rfl⟩ := eq
        intro src base env h
        cases h with | arithmetic _ lhs rhs result => exact ⟨_,_,lhs,rhs,result⟩⟩⟩
    let ⟨left,right,ok⟩ ← equation? op p old
    return ⟨left,right,⟨by
      intro src base env h
      cases h with | arithmetic prior _ _ _ => exact ok.down prior⟩⟩

private theorem value {i op p a b} (ok : Known i op p a b) {src base env x y}
    (h : Holds src base env i.image base) (left : a.word env = some x) (right : b.word env = some y) :
    p.word env = some (op.apply x y) := by
  obtain ⟨u,v,l,r,result⟩ := ok h
  cases l.symm.trans left
  cases r.symm.trans right
  exact result

private def saved? : (i : Facts) → Option ((slot : UInt256) × (id : Nat) ×
    PLift (∀ {src base env}, Holds src base env i.image base →
      Arg.word env (.local id) = some (MachineState.readWord base slot.toNat)))
  | .binary old .. => do
    let ⟨slot,id,ok⟩ ← saved? old
    return ⟨slot,id,⟨by
      intro src base env h
      cases h with | arithmetic prior _ _ _ => exact ok.down prior⟩⟩
  | .word _ (.literal slot) (.local id) =>
    some ⟨slot,id,⟨by
      intro src base env h
      cases h with | read _ pos got => cases pos; exact got⟩⟩
  | _ => none

def guarded? (i : Facts) (c : Arg) : Option (Assumption i c) := do
  let ⟨slot,id,atSlot⟩ ← saved? i
  let ⟨flag,z,test⟩ ← equation? .eq c i
  let ⟨length,k,cmp⟩ ← equation? .slt flag i
  let ⟨limit,base,delta⟩ ← equation? .sub length i
  let ⟨root,n,extent⟩ ← equation? .add limit i
  let ⟨entry,rounded,assign⟩ ← equation? .add (.local id) i
  let ⟨inc,mask,clear⟩ ← equation? .and rounded i
  let ⟨r,align,add⟩ ← equation? .add inc i
  let .literal b := entry | none
  if good : entry = .literal b ∧ z = .literal 0 ∧ k = .literal 32 ∧ base = .literal b ∧ root = .literal b ∧
      n = r ∧ mask = .literal (UInt256.lnot 31) ∧ align = .literal 31 ∧ b.toNat ≤ 2^254 then
    return ⟨.word .empty (.literal slot) (.bounded id (b.toNat+32) (b.toNat+2^255+1)),by
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,small⟩ := good
      intro src mem env v h branch taken
      obtain ⟨x,y,rx,ry,_⟩ := add.down h
      cases ry
      have limitWord := value extent.down h rfl rx
      have rangeWord := value delta.down h limitWord rfl
      have cmpWord := value cmp.down h rangeWord rfl
      have result := value test.down h cmpWord rfl
      have eq := Option.some.inj (branch.symm.trans result)
      subst v
      have passed : passes b x := taken
      have roundedWord := value clear.down h (value add.down h rx rfl) rfl
      have installed : Arg.word env (.local id) = some (cursor b x) := value assign.down h rfl roundedWord
      have bound := cursor_range passed small
      have upper := (roundUp32_bounds (n := x.toNat) (by have := guard_range passed; omega)).2
      refine Holds.read .initial rfl ?_
      rw [← Option.some.inj (installed.symm.trans (atSlot.down h))]
      exact Arg.bounded_word.mpr ⟨lookup_local installed, bound.2.1, by omega⟩⟩
  else none

end Decompiler.High.Flow.Relative
