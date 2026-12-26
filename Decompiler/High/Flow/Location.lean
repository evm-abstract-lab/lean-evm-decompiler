import Decompiler.High.Flow.Immutable

/-!
Word addresses are modular, byte intervals after address evaluation are
natural. A common base can witness equality or disjointness on *both*
sides of the wrap. Every displacement comes from the current SSA image.
-/
namespace Decompiler.High.Flow.Immutable
open EvmSemantics EVM EvmLang.High

private structure Offset (op : IR.Binary) (a b : Arg) where
  input : Arg
  delta : Nat
  step : ∀ {env x y}, Arg.word env a = some x → Arg.word env b = some y →
    ∃ z, input.word env = some z ∧
      (op.apply x y).toNat = (z.toNat + delta) % UInt256.size

private def offset? : (op : IR.Binary) → (a b : Arg) → Option (Offset op a b)
  | .add, a, .literal k => some ⟨a,k.toNat,by
    intro env x y hx hy
    cases hy
    exact ⟨x,hx,rfl⟩⟩
  | .add, .literal k, b => some ⟨b,k.toNat,by
    intro env x y hx hy
    cases hx
    refine ⟨y,hy,?_⟩
    change (k.toNat + y.toNat) % UInt256.size = _
    rw [Nat.add_comm]⟩
  | .sub, a, .literal k => some ⟨a,UInt256.size-k.toNat,by
    intro env x y hx hy
    cases hy
    refine ⟨x,hx,?_⟩
    change (UInt256.size-k.toNat+x.toNat) % UInt256.size = _
    rw [Nat.add_comm]⟩
  | _,_,_ => none

private structure Location (i : Image) (p : Arg) where
  base : Arg
  delta : Nat
  valid : ∀ {src orig env mem addr}, Holds src orig env i mem → Arg.word env p = some addr →
    ∃ x, base.word env = some x ∧ addr.toNat = (x.toNat + delta) % UInt256.size

private def Location.self (i : Image) (p : Arg) : Location i p :=
  ⟨p,0,by
    intro src orig env mem addr _ hp
    exact ⟨addr,hp,by rw [Nat.add_zero,Nat.mod_eq_of_lt (show addr.toNat < UInt256.size from addr.val.isLt)]⟩⟩

private def Location.lift {i p} (a : Location i p) (j : Image)
    (prev : ∀ {src orig env mem}, Holds src orig env j mem → ∃ m, Holds src orig env i m) :
    Location j p :=
  ⟨a.base,a.delta,by
    intro src orig env mem addr h hp
    obtain ⟨_,old⟩ := prev h
    exact a.valid old hp⟩

private def locate (p : Arg) : (i : Image) → Location i p
  | .arithmetic prev op a b v =>
    if eq : p = v then
      match offset? op a b with
      | none => .self _ _
      | some d =>
        let r := locate d.input prev
        ⟨r.base,(r.delta+d.delta)%UInt256.size,by
          subst p
          intro src orig env mem addr h hp
          cases h with
          | arithmetic before left right result =>
            cases result.symm.trans hp
            obtain ⟨_,source,step⟩ := d.step left right
            obtain ⟨z,base,same⟩ := r.valid before source
            refine ⟨z,base,?_⟩
            rw [step,same,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]⟩
    else (locate p prev).lift _ (by intro src orig env mem h; cases h; exact ⟨_,by assumption⟩)
  | .read prev .. => (locate p prev).lift _ (by intro src orig env mem h; cases h; exact ⟨_,by assumption⟩)
  | .store prev .. => (locate p prev).lift _ (by intro src orig env mem h; cases h; exact ⟨_,by assumption⟩)
  | .copy prev .. => (locate p prev).lift _ (by intro src orig env mem h; cases h; exact ⟨_,by assumption⟩)
  | .initial | .saved _ => .self _ _

/-- A nonzero modular gap must leave room for a complete word in both
    directions. A difference of 31, or minus 31, is still an alias. -/
private theorem separated (a b x : Nat)
    (gap : a+32 ≤ b ∧ b+32 ≤ a+UInt256.size) :
    (x+a)%UInt256.size + 32 ≤ (x+b)%UInt256.size ∨
    (x+b)%UInt256.size + 32 ≤ (x+a)%UInt256.size := by
  unfold UInt256.size at *
  omega

private inductive Comparison (ctx : Image) (p q : Arg) where
  | same (checked : ∀ {src base env m x y}, Holds src base env ctx m →
      p.word env = some x → q.word env = some y → x = y)
  | apart (checked : ∀ {src base env m x y}, Holds src base env ctx m →
      p.word env = some x → q.word env = some y →
        x.toNat+32 ≤ y.toNat ∨ y.toNat+32 ≤ x.toNat)
  | unknown

private def compareAt (ctx : Image) (p q : Arg) : Comparison ctx p q := Id.run do
  if same : p = q then
    return .same (by
      subst p
      intro src base env mem x y _ a b
      exact Option.some.inj (a.symm.trans b))
  if away : (Bounds.interval p).2+31 ≤ (Bounds.interval q).1 ∨
      (Bounds.interval q).2+31 ≤ (Bounds.interval p).1 then
    return .apart (by
      intro src base env mem x y _ a b
      have := Bounds.within a
      have := Bounds.within b
      omega)
  let a := locate p ctx
  let b := locate q ctx
  if eq : a.base = b.base then
    if same : a.delta = b.delta then
      return .same (by
        intro src base env mem x y h u v
        obtain ⟨m,hm,hx⟩ := a.valid h u
        obtain ⟨n,hn,hy⟩ := b.valid h v
        rw [eq] at hm
        cases hm.symm.trans hn
        rw [same,← hy] at hx
        cases x; cases y; exact congrArg UInt256.mk (Fin.ext hx))
    if gap : (a.delta+32 ≤ b.delta ∧ b.delta+32 ≤ a.delta+UInt256.size) ∨
        (b.delta+32 ≤ a.delta ∧ a.delta+32 ≤ b.delta+UInt256.size) then
      return .apart (by
        intro src base env mem x y h u v
        obtain ⟨m,hm,hx⟩ := a.valid h u
        obtain ⟨n,hn,hy⟩ := b.valid h v
        rw [eq] at hm
        cases hm.symm.trans hn
        rw [hx,hy]
        rcases gap with left|right
        · exact separated _ _ _ left
        · exact Or.symm (separated _ _ _ right))
  return .unknown

/-- `ctx` retains equations for addresses computed after the write under
    consideration. Only the second image is unwound during the lookup. -/
private structure Known (ctx : Image) (p : Arg) (i : Image) where
  value : Arg
  read : ∀ {src base env current mem off}, Holds src base env ctx current →
    Holds src base env i mem → Arg.word env p = some off →
    value.word env = some (MachineState.readWord mem off.toNat)

private def previous? (ctx : Image) (p : Arg) : (i : Image) → Option (Known ctx p i)
  | .arithmetic prev .. => do
    let old ← previous? ctx p prev
    return ⟨old.value,by
      intro src base env current mem off now h pos
      cases h with | arithmetic before _ _ _ => exact old.read now before pos⟩
  | .read prev q v => do
    if let .same same := compareAt ctx p q then
      return ⟨v,by
        intro src base env current mem off now h pos
        cases h with
        | read _ place value => cases same now pos place; exact value⟩
    let old ← previous? ctx p prev
    return ⟨old.value,by
      intro src base env current mem off now h pos
      cases h with | read before _ _ => exact old.read now before pos⟩
  | .store prev q v => do
    match compareAt ctx p q with
    | .same same =>
      return ⟨v,by
        intro src base env current mem off now h pos
        cases h with
        | store _ place value =>
          cases same now pos place
          rw [MachineState.readWord,Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _)
            (by simp),Nat.sub_self,Bytes.wholeWord,Proof.Memory.decode_be32]
          exact value⟩
    | .apart away =>
      let old ← previous? ctx p prev
      return ⟨old.value,by
        intro src base env current mem off now h pos
        cases h with
        | store before place _ =>
          have gap := away now pos place
          rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (by rw [Proof.Memory.be32_size]; omega)]
          exact old.read now before pos⟩
    | .unknown => none
  | .copy prev q _ n => do
    if away : (Bounds.interval n).2 ≤ 1 ∨ (Bounds.interval p).2+31 ≤ (Bounds.interval q).1 ∨
        (Bounds.interval q).2 + (Bounds.interval n).2 ≤ (Bounds.interval p).1+2 then
      let old ← previous? ctx p prev
      return ⟨old.value,by
        intro src base env current mem off now h pos
        cases h with
        | copy before place _ count =>
          have := Bounds.within pos
          have := Bounds.within place
          have := Bounds.within count
          rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (by rw [Proof.Memory.read_size]; omega)]
          exact old.read now before pos⟩
    else none
  | _ => none

def forward? (p : Arg) (i : Image) : Option (Forward i p) := do
  let old ← previous? i p i
  return ⟨old.value,fun h pos => old.read h h pos⟩

end Decompiler.High.Flow.Immutable
