import Decompiler.High.Flow.Immutable
import Decompiler.High.Flow.Bounds
import Decompiler.Reading.WordLayout
import Decompiler.IR.Mask

/-!
Keep the original argument names and attach a proved equation to each
pure binary result. All aliases below denote words already evaluated in
the current scope. In particular a match never repeats an environmental
read, discards a fee or assumes two reads of the same address agree.
-/
namespace Decompiler.High.Flow.Algebra
open EvmSemantics EvmLang.High
open Immutable (Holds Image)
open Reading.WordLayout

private theorem ext {a b : UInt256} (eq : a.toNat = b.toNat) : a = b := by
  cases a; cases b; exact congrArg UInt256.mk (Fin.ext eq)

private theorem and_comm (x y : UInt256) : UInt256.land x y = UInt256.land y x := by
  apply ext
  change (x.toNat &&& y.toNat) % UInt256.size = (y.toNat &&& x.toNat) % UInt256.size
  rw [Nat.and_comm]

private theorem mul_comm (x y : UInt256) : UInt256.mul x y = UInt256.mul y x := by
  apply ext
  change (x.toNat * y.toNat) % UInt256.size = (y.toNat * x.toNat) % UInt256.size
  rw [Nat.mul_comm]

private theorem sub_self (x : UInt256) : UInt256.sub x x = 0 := by
  apply ext
  change (UInt256.size-x.toNat+x.toNat) % UInt256.size = 0
  have inside : x.toNat ≤ UInt256.size := Nat.le_of_lt x.val.isLt
  rw [Nat.sub_add_cancel inside,Nat.mod_self]

private theorem and_all (x : UInt256) : UInt256.land x (UInt256.ofNat (UInt256.size-1)) = x := by
  apply ext
  change (x.toNat &&& ((UInt256.size-1)%UInt256.size))%UInt256.size = x.toNat
  have mask : x.toNat &&& (UInt256.size-1) = x.toNat :=
    MemoryRange.Range.and_lowMask (Nat.le_sub_one_of_lt x.val.isLt) (by decide)
  rw [Nat.mod_eq_of_lt (by decide : UInt256.size-1 < UInt256.size),mask]
  exact Nat.mod_eq_of_lt x.val.isLt

/-- A left shift introduces zeroes into the entire low gap. Dropping
    this mask is valid for arbitrary high bits of the original word. -/
private def highMask (k : Nat) := UInt256.ofNat ((2^(256-k)-1) <<< k)

private theorem and_shift (x shift : UInt256) (ok : shift.toNat < 256) :
    UInt256.land (UInt256.shiftLeft x shift) (highMask shift.toNat) = UInt256.shiftLeft x shift := by
  let k := shift.toNat
  have shifted : (UInt256.shiftLeft x shift).toNat = (x.toNat <<< k) % 2^256 := by
    simp only [UInt256.shiftLeft,if_neg (Nat.not_le.mpr ok)]
    change _ % _ % _ = _
    rw [Nat.mod_mod]; rfl
  apply ext
  change ((UInt256.shiftLeft x shift).toNat &&& (((2^(256-k)-1) <<< k) % 2^256)) % 2^256 = _
  rw [shifted]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases top : i < 256
  · by_cases bot : k ≤ i
    · have kept : i-k < 256-k := by omega
      simp [top,bot,kept]
    · simp [top,bot]
  · simp [top]

private def commutes : (op : IR.Binary) → Option (PLift (∀ x y, op.apply x y = op.apply y x))
  | .add => some ⟨add_comm⟩
  | .mul => some ⟨mul_comm⟩
  | .and => some ⟨and_comm⟩
  | .or => some ⟨by
    intro x y
    apply ext
    change (x.toNat ||| y.toNat) % UInt256.size = (y.toNat ||| x.toNat) % UInt256.size
    rw [Nat.or_comm]⟩
  | .xor => some ⟨by
    intro x y
    apply ext
    change (x.toNat ^^^ y.toNat) % UInt256.size = (y.toNat ^^^ x.toNat) % UInt256.size
    rw [Nat.xor_comm]⟩
  | .eq => some ⟨by intro x y; simp only [IR.Binary.apply,UInt256.eq,eq_comm]⟩
  | _ => none

private abbrev Reuse (fact : Locals → Prop) (op : IR.Binary) (a b : Arg) :=
  {v : Arg // ∀ {env x y}, fact env → a.word env = some x → b.word env = some y →
    v.word env = some (op.apply x y)}

private def swap? {fact op a b} (s : Unit → Option (Reuse fact op b a)) :
    Option (Reuse fact op a b) := do
  let eq ← commutes op
  let r ← s ()
  return ⟨r.val,by
    intro env x y h ax by'
    rw [eq.down]
    exact r.property h by' ax⟩

private def same? (fact : Locals → Prop) (op : IR.Binary) (a : Arg) :
    Option (Reuse fact op a a) :=
  match (generalizing := true) op with
  | .sub => some ⟨.literal 0, by
      intro env x y _ ax ay
      have eq := Option.some.inj (ax.symm.trans ay)
      subst y
      exact congrArg some (sub_self x).symm⟩
  | .eq => some ⟨.literal 1, by
      intro env x y _ ax ay
      have eq := Option.some.inj (ax.symm.trans ay)
      subst y
      simp only [IR.Binary.apply,UInt256.eq,if_true]
      rfl⟩
  | .and => some ⟨a, by
      intro env x y _ ax ay
      have eq := Option.some.inj (ax.symm.trans ay)
      subst y
      rw [ax]
      apply congrArg some
      apply ext
      change x.toNat = (x.toNat &&& x.toNat) % UInt256.size
      rw [Nat.and_self,Nat.mod_eq_of_lt (show x.toNat < UInt256.size from x.val.isLt)]⟩
  | .or => some ⟨a, by
      intro env x y _ ax ay
      have eq := Option.some.inj (ax.symm.trans ay)
      subst y
      rw [ax]
      apply congrArg some
      apply ext
      change x.toNat = (x.toNat ||| x.toNat) % UInt256.size
      rw [Nat.or_self,Nat.mod_eq_of_lt (show x.toNat < UInt256.size from x.val.isLt)]⟩
  | .xor => some ⟨.literal 0, by
      intro env x y _ ax ay
      have eq := Option.some.inj (ax.symm.trans ay)
      subst y
      apply congrArg some
      apply ext
      change 0 = (x.toNat ^^^ x.toNat) % UInt256.size
      rw [Nat.xor_self,Nat.zero_mod]⟩
  | _ => none

private def unitRight (op : IR.Binary) (n : UInt256) :
    Option (PLift (∀ x, op.apply x n = x)) :=
  match (generalizing := true) op with
  | .add =>
    if eq : n = 0 then some ⟨by subst n; intro x; cases x; exact congrArg UInt256.mk (by change _ + (0 : Fin UInt256.size) = _; simp)⟩
    else none
  | .sub =>
    if eq : n = 0 then some ⟨by
      subst n
      intro x
      apply ext
      change (UInt256.size-0+x.toNat) % UInt256.size = x.toNat
      rw [Nat.sub_zero,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (show x.toNat < UInt256.size from x.val.isLt)]⟩
    else none
  | .mul =>
    if eq : n = 1 then some ⟨by
      subst n
      intro x
      apply ext
      change (x.toNat*1) % UInt256.size = x.toNat
      rw [Nat.mul_one,Nat.mod_eq_of_lt (show x.toNat < UInt256.size from x.val.isLt)]⟩
    else none
  | .div =>
    if eq : n = 1 then some ⟨by
      subst n
      intro x
      apply ext
      change x.toNat / 1 = x.toNat
      exact Nat.div_one _⟩
    else none
  | .and =>
    if eq : n = UInt256.ofNat (UInt256.size-1) then some ⟨by subst n; exact and_all⟩
    else none
  | .or =>
    if eq : n = 0 then some ⟨by
      subst n
      intro x
      apply ext
      change (x.toNat ||| 0) % UInt256.size = x.toNat
      rw [Nat.or_zero,Nat.mod_eq_of_lt (show x.toNat < UInt256.size from x.val.isLt)]⟩
    else none
  | .xor =>
    if eq : n = 0 then some ⟨by
      subst n
      intro x
      apply ext
      change (x.toNat ^^^ 0) % UInt256.size = x.toNat
      rw [Nat.xor_zero,Nat.mod_eq_of_lt (show x.toNat < UInt256.size from x.val.isLt)]⟩
    else none
  | _ => none

private def zeroRight (op : IR.Binary) : Option (PLift (∀ x, op.apply x 0 = 0)) :=
  match (generalizing := true) op with
  | .mul => some ⟨by
      intro x
      apply ext
      change (x.toNat*0) % UInt256.size = 0
      rw [Nat.mul_zero,Nat.zero_mod]⟩
  | .and => some ⟨by
      intro x
      apply ext
      change (x.toNat &&& 0) % UInt256.size = 0
      rw [Nat.and_zero,Nat.zero_mod]⟩
  | .div | .sdiv | .mod | .smod => some ⟨fun _ => rfl⟩
  | _ => none

private def shift? (fact : Locals → Prop) (op : IR.Binary) (n : UInt256) (b : Arg) :
    Option (Reuse fact op (.literal n) b) :=
  if zero : n.toNat = 0 then
    match (generalizing := true) op with
    | .shl => some ⟨b,by
        intro env x y _ hx hy
        cases hx
        rw [hy]
        apply congrArg some
        apply ext
        simp only [IR.Binary.apply, UInt256.shiftLeft,zero,if_neg (by decide : ¬ 0 ≥ 256),Nat.shiftLeft_zero]
        change y.toNat = y.toNat % UInt256.size % UInt256.size
        rw [Nat.mod_mod,Nat.mod_eq_of_lt (show y.toNat < UInt256.size from y.val.isLt)]⟩
    | .shr => some ⟨b,by
        intro env x y _ hx hy
        cases hx
        rw [hy]
        apply congrArg some
        apply ext
        simp only [IR.Binary.apply,UInt256.shiftRight,zero,if_neg (by decide : ¬ 0 ≥ 256)]
        change y.toNat = (y.toNat >>> n.toNat) % UInt256.size
        rw [zero,Nat.shiftRight_zero,Nat.mod_eq_of_lt (show y.toNat < UInt256.size from y.val.isLt)]⟩
    | _ => none
  else if large : n.toNat ≥ 256 then
    match (generalizing := true) op with
    | .shl => some ⟨.literal 0,by intro env x y _ hx _; cases hx; simp only [IR.Binary.apply,UInt256.shiftLeft,if_pos large]; rfl⟩
    | .shr => some ⟨.literal 0,by intro env x y _ hx _; cases hx; simp only [IR.Binary.apply,UInt256.shiftRight,if_pos large]; rfl⟩
    | _ => none
  else none

private def literals? (fact : Locals → Prop) (op : IR.Binary) (a b : Arg) :
    Option (Reuse fact op a b) :=
  match (generalizing := true) a,b with
  | .literal x,.literal y =>
    some ⟨.literal (op.apply x y), by intro env _ _ _ hx hy; cases hx; cases hy; rfl⟩
  | a,.literal n => Id.run do
    if op == .and then
      let width := n.toNat.log2 + 1
      if ok : op = .and ∧ n.toNat = 2^width-1 ∧ (Bounds.interval a).2 ≤ n.toNat+1 then
        return some ⟨a,by
          intro env x y _ value mask
          cases mask
          have small := (Bounds.within value).2
          rw [ok.1,IR.Binary.apply,Bounds.masked _ _ width ok.2.1 (by omega)]
          exact value⟩
    return if let some unit := unitRight op n then some ⟨a, by
      intro env x y _ ax hy
      cases hy
      rw [unit.down]
      exact ax⟩
    else if zero : n = 0 then (zeroRight op).map fun z => ⟨.literal 0, by
      intro env x y _ _ hy
      cases hy
      rw [zero,z.down]
      rfl⟩
    else none
  | .literal n,b => shift? fact op n b
  | _,_ => none

private def Equation (f : IR.Binary) (p q v : Arg) (env : Locals) : Prop :=
  ∃ x y, p.word env = some x ∧ q.word env = some y ∧ v.word env = some (f.apply x y)

/-- An input may be the result of a previous operation. Cancel a shared
    operand in word arithmetic, never in natural address arithmetic. -/
private def compose? (f : IR.Binary) (p q v : Arg) (op : IR.Binary) (b : Arg) :
    Option (Reuse (Equation f p q v) op v b) :=
  match (generalizing := true) f,op with
  | .add,.sub =>
    if eq : b = p then some ⟨q,by
      subst b
      rintro env x y ⟨u,w,first,second,result⟩ vx py
      have hw := Option.some.inj (vx.symm.trans result)
      have hu := Option.some.inj (py.symm.trans first)
      rw [hw,hu,second]
      exact congrArg some (add_sub_left_cancel u w).symm⟩
    else if eq : b = q then some ⟨p,by
      subst b
      rintro env x y ⟨u,w,first,second,result⟩ vx qy
      rw [Option.some.inj (vx.symm.trans result),Option.some.inj (qy.symm.trans second),first]
      exact congrArg some (add_sub_cancel u w).symm⟩
    else none
  | .sub,.add =>
    if eq : b = q then some ⟨p,by
      subst b
      rintro env x y ⟨u,w,first,second,result⟩ vx qy
      rw [Option.some.inj (vx.symm.trans result),Option.some.inj (qy.symm.trans second),first]
      exact congrArg some (sub_add_cancel u w).symm⟩
    else none
  | .and,.and =>
    if eq : b = p ∨ b = q then some ⟨v,by
      rintro env x y ⟨u,w,first,second,result⟩ vx by'
      rw [vx,Option.some.inj (vx.symm.trans result)]
      simp only [IR.Binary.apply]
      rcases eq with rfl|rfl
      · rw [Option.some.inj (by'.symm.trans first),and_comm _ u,Decompiler.Expr.land_idempotent]
      · rw [Option.some.inj (by'.symm.trans second),and_comm u w,and_comm _ w,
          Decompiler.Expr.land_idempotent]⟩
    else none
  | .shl,.and =>
    match (generalizing := true) p,b with
    | .literal k,.literal mask =>
      if ok : k.toNat < 256 ∧ mask = highMask k.toNat then some ⟨v,by
        rintro env x y ⟨u,w,first,_,result⟩ vx by'
        cases first; cases by'
        rw [vx,Option.some.inj (vx.symm.trans result),ok.2]
        exact congrArg some (and_shift w k ok.1).symm⟩
      else none
    | _,_ => none
  | _,_ => none

private def fromOne? (f : IR.Binary) (p q v : Arg) (op : IR.Binary) (a b : Arg) :
    Option (Reuse (Equation f p q v) op a b) :=
  if eq : op = f ∧ a = p ∧ b = q then some ⟨v,by
    obtain ⟨rfl,rfl,rfl⟩ := eq
    rintro env x y ⟨u,w,first,second,result⟩ ax by'
    rw [Option.some.inj (ax.symm.trans first),Option.some.inj (by'.symm.trans second)]
    exact result⟩
  else if eq : a = v then eq.symm ▸ compose? f p q v op b
  else none

private def available (i : Image) (env : Locals) : Prop :=
  ∃ src base mem, Holds src base env i mem

private def earlier (op : IR.Binary) (a b : Arg) : (i : Image) →
    Option (Reuse (available i) op a b)
  | .arithmetic prev f p q v => do
    if let some hit := fromOne? f p q v op a b <|> swap? (fun _ => fromOne? f p q v op b a) then
      return ⟨hit.val,by
        rintro env x y ⟨src,base,mem,h⟩ ax by'
        cases h with
        | arithmetic _ left right result => exact hit.property ⟨_,_,left,right,result⟩ ax by'⟩
    let hit ← earlier op a b prev
    return ⟨hit.val,by
      rintro env x y ⟨src,base,mem,h⟩ ax by'
      cases h with
      | arithmetic prior _ _ _ => exact hit.property ⟨_,_,_,prior⟩ ax by'⟩
  | .store prev _ _ => do
    let hit ← earlier op a b prev
    return ⟨hit.val,by
      rintro env x y ⟨src,base,mem,h⟩ ax by'
      cases h with
      | store prior _ _ => exact hit.property ⟨_,_,_,prior⟩ ax by'⟩
  | _ => none

/-- Every positive answer resolves to an already bound word or a literal.
    The hypothesis tracks names and producer equations across all intervening
    stack permutations and lexical extensions. -/
def reuse? (i : Image) (op : IR.Binary) (a b : Arg) :
    Option {v : Arg // ∀ {src base env mem x y}, Holds src base env i mem →
      a.word env = some x → b.word env = some y → v.word env = some (op.apply x y)} := do
  let same : Option (Reuse (available i) op a b) :=
    if eq : a = b then by subst b; exact same? (available i) op a else none
  let hit ← literals? (available i) op a b <|>
    swap? (fun _ => literals? (available i) op b a) <|>
    same <|>
    earlier op a b i
  return ⟨hit.val,fun h x y => hit.property ⟨_,_,_,h⟩ x y⟩

private def unchanged : Image → Bool
  | .initial => true
  | .arithmetic before .. | .read before .. => unchanged before
  | _ => false

/-- Only a prefix containing no memory effects can resume without a commit. -/
def finish? {src pc slots} (i : Image) :
    Option (∀ {port}, Region src pc slots port → Immutable.Suffix src pc slots i (.resume port)) := do
  if ok : unchanged i then
    return fun {_} tail => {
      body := tail.body
      closes := by
        intro port d s env ks vs mem r vals h sc ready
        obtain ⟨rfl,valid⟩ := ready
        have same : mem = s.memory := by
          clear tail
          induction h with
          | initial => rfl
          | arithmetic _ _ _ _ ih | read _ _ _ ih => exact ih ok
          | _ => contradiction
        subst mem
        exact tail.closes d s env ks vs r vals sc valid }
  else none

end Decompiler.High.Flow.Algebra
