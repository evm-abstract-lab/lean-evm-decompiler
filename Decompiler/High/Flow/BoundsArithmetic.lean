import Decompiler.High.Flow.Intervals

namespace Decompiler.High.Flow.Bounds
open EvmSemantics EVM
open Dispatcher (Valid)

private theorem divided (x n : UInt256) (pos : 0 < n.toNat) :
    (x.div n).toNat = x.toNat / n.toNat := by
  rw [UInt256.div,ite_eq_right (show n.val.val ≠ 0 from Nat.ne_of_gt pos)]
  rfl

/-- Compilers predating SHR divide the first calldata word by 2^224.
    Keep the DIV site, its cost and its stack order. Only the expression
    for the quotient is written as a shift. -/
private def divideByPower (a : Arg) (n k : UInt256)
    (power : n.toNat = 2^k.toNat) (small : k.toNat < 256) : Operator :=
  { binaryRule .div with
    expr := fun args => if args = [a,.literal n] then (binaryRule .shr).expr [.literal k,a]
      else (binaryRule .div).expr args
    high := by
      intro src d s env ks args xs r read arity
      split
      · subst args
        rw [arguments_cons,arguments_cons] at read
        cases av : a.word env <;> simp [av,arguments,show Arg.word env (.literal n) = some n from rfl] at read
        rename_i x
        subst xs
        have same : x.div n = x.shiftRight k := by
          apply congrArg UInt256.mk
          apply Fin.ext
          change (x.div n).toNat = (x.shiftRight k).toNat
          rw [divided x n (power.symm ▸ Nat.pow_pos (by decide)),power,shift x small]
        have input : arguments env [.literal k,a] = some [k,x] := by
          rw [arguments_cons,arguments_cons,av]; rfl
        change Silent d _ (machine s env ks (.values [.uint (x.div n)]))
        rw [same]
        exact (binaryRule .shr).high d s env ks _ _ r input rfl
      · exact (binaryRule .div).high d s env ks _ _ r read arity }

private def rangeStep {src pc port} (o : Operator) (a b : Arg) (rest : List Arg)
    (site : Valid src pc o.op none) (arity : o.op.popArity = 2) (push : o.op.pushArity = 1)
    (cap : rest.length+1 ≤ 1024) (fresh : Nat) (free : Fresh fresh rest) (safe : floor port ≤ fresh)
    (hi : Nat) (bound : ∀ {env x y}, a.word env = some x → b.word env = some y →
      (o.value [x,y]).toNat < hi) : Step src pc (a::b::rest) port :=
  ⟨.bounded fresh 0 hi::rest,true,fun tail =>
    calculationAs o.metered site [a,b] rest arity.symm
      (by simp only [Operator.metered,List.length_append,List.length_cons,List.length_nil,push,arity]; omega)
      fresh free safe (.bounded fresh 0 hi) (by
        intro env xs read
        rw [arguments_cons,arguments_cons] at read
        cases av : a.word env <;> simp [av] at read
        cases bv : b.word env <;> simp [bv,arguments] at read
        subst xs
        exact Arg.bounded_word.mpr ⟨by simp [List.lookup],Nat.zero_le _,bound av bv⟩) tail⟩

/-- Retain the range of an index before a shift. Comparisons always
    yield a bit. A bitwise conjunction cannot exceed either input,
    including a success word returned by a previous call. -/
def indexWord? {src pc op port} (slots : List Arg) (site : Valid src pc op none)
    (fresh : Nat) (safe : floor port ≤ fresh) : Option (Step src pc slots port) := do
  guard (op == .GT || op == .AND)
  guard (src[pc.toNat+1]? == some 0x60 && src[pc.toNat+3]? == some 0x1b)
  match hs : slots with
  | a::b::rest =>
    guard (a.binding.isSome || b.binding.isSome)
    if ok : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
      match ho : op with
      | .CompBit .GT =>
        return hs ▸ rangeStep (binaryRule .gt) a b rest (by rw [ho] at site; exact site)
          rfl rfl ok.1 fresh ok.2 safe 2 (by
            intro env x y _ _
            change (x.gt y).toNat < 2
            unfold UInt256.gt
            split <;> decide)
      | .CompBit .AND =>
        -- Leave literal masks to the ordinary mask rule.
        guard (a.binding.isSome && b.binding.isSome && min (interval a).2 (interval b).2 ≤ 256)
        return hs ▸ rangeStep (binaryRule .and) a b rest (by rw [ho] at site; exact site)
          rfl rfl ok.1 fresh ok.2 safe (min (interval a).2 (interval b).2) (by
            intro env x y ax by'
            change (x.toNat &&& y.toNat) % UInt256.size < _
            exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.lt_min.mpr
              ⟨Nat.lt_of_le_of_lt Nat.and_le_left (within ax).2,
                Nat.lt_of_le_of_lt Nat.and_le_right (within by').2⟩))
      | _ => none
    else none
  | _ => none

private def upper (n : Nat) := (UInt256.size-1) / n + 1

private theorem belowUpper (v : UInt256) (n : Nat) : v.toNat / n < upper n :=
  Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_sub_one_of_lt v.val.isLt))

/-- Carry short unsigned ranges through shuffles and intervening effects.
    A later mask can be omitted only when it preserves *every* such word.
    Literal pairs and table fragments are handled by their exact rules. -/
def arithmetic? {src pc op port} (slots : List Arg) (site : Valid src pc op none)
    (fresh : Nat) (safe : floor port ≤ fresh) : Option (Step src pc slots port) := do
  match ho : op with
  | .StopArith .DIV =>
    match hs : slots with
    | a::.literal n::rest =>
      guard a.binding.isSome
      if ok : 1 < n.toNat ∧ rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
        let k := UInt256.ofNat n.toNat.log2
        if pow : n.toNat = 2^k.toNat ∧ k.toNat < 256 ∧ 8 ≤ k.toNat then
          return hs ▸ rangeStep (divideByPower a n k pow.1 pow.2.1) a (.literal n) rest (by rw [ho] at site; exact site)
            rfl rfl ok.2.1 fresh ok.2.2 safe (upper n.toNat) (by
              intro env x y _ val
              have eq : n = y := Option.some.inj val
              subst y
              change (x.div n).toNat < _
              rw [divided _ _ (by omega)]
              exact belowUpper x _)
        else none
      else none
    | _ => none
  | .CompBit .SHR =>
    match hs : slots with
    | .literal k::b::rest =>
      guard b.binding.isSome
      if ok : 0 < k.toNat ∧ k.toNat < 256 ∧ rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
        return hs ▸ rangeStep (binaryRule .shr) (.literal k) b rest (by rw [ho] at site; exact site)
          rfl rfl ok.2.2.1 fresh ok.2.2.2 safe (upper (2^k.toNat)) (by
            intro env x y val _
            have eq : k = x := Option.some.inj val
            subst x
            change (y.shiftRight k).toNat < _
            rw [shift y ok.2.1]
            exact belowUpper y _)
      else none
    | _ => none
  | .StopArith .MOD =>
    match hs : slots with
    | a::.literal n::rest =>
      guard a.binding.isSome
      if ok : 1 < n.toNat ∧ rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
        return hs ▸ rangeStep (binaryRule .mod) a (.literal n) rest (by rw [ho] at site; exact site)
          rfl rfl ok.2.1 fresh ok.2.2 safe n.toNat (by
            intro env x y _ val
            have eq : n = y := Option.some.inj val
            subst y
            change (x.mod n).toNat < _
            rw [UInt256.mod,ite_eq_right (show n.val.val ≠ 0 from Nat.ne_of_gt (show 0 < n.toNat by omega))]
            exact Nat.mod_lt _ (show 0 < n.toNat by omega))
      else none
    | _ => none
  | .CompBit .BYTE =>
    match hs : slots with
    | a::b::rest =>
      guard (a.binding.isSome || b.binding.isSome)
      if ok : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
        return hs ▸ rangeStep (binaryRule .byte) a b rest (by rw [ho] at site; exact site)
          rfl rfl ok.1 fresh ok.2 safe 256 (by
            intro env x y _ _
            change (UInt256.byteAt x y).toNat < 256
            rw [UInt256.byteAt]
            split
            · decide
            · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.mod_le ..) Nat.and_le_right))
      else none
    | _ => none
  | _ => propagated? slots site fresh safe

private structure Known (f : UInt256 → UInt256 → UInt256) (a b : Arg) where
  value : UInt256
  valid : ∀ {env x y}, a.word env = some x → b.word env = some y → f x y = value

private def Known.swap {f a b} (q : Known f a b) : Known (fun x y => f y x) b a :=
  ⟨q.value,fun x y => q.valid y x⟩

private def equality? (a b : Arg) : Option (Known UInt256.eq a b) := do
  if same : a = b then
    return ⟨1,by
      intro env x y first second
      subst b
      have eq := Option.some.inj (first.symm.trans second)
      subst y
      simp [UInt256.eq]; rfl⟩
  let left := interval a
  let right := interval b
  if separate : left.2 ≤ right.1 ∨ right.2 ≤ left.1 then
    return ⟨0,by
      intro env x y first second
      have ax := within first
      have by' := within second
      have ne : x.toNat ≠ y.toNat := by unfold left right at separate; omega
      rw [UInt256.eq,ite_eq_right ne]; rfl⟩
  if fixed : left.1 = right.1 ∧ left.2 ≤ left.1+1 ∧ right.2 ≤ right.1+1 then
    return ⟨1,by
      intro env x y first second
      have ax := within first
      have by' := within second
      have same : x.toNat = y.toNat := by unfold left right at fixed; omega
      rw [UInt256.eq,ite_eq_left same]; rfl⟩
  none

/-- Signed comparisons move the high half below zero. A range
    straddling the sign bit may contain both signed extrema, so its
    signed hull must include that entire domain. -/
private def orderRange (signed : Bool) (a : Arg) : Int × Int :=
  let (lo,hi) := interval a
  if !signed || hi ≤ half then (lo,hi)
  else if half ≤ lo then ((lo : Int) - UInt256.size, (hi : Int) - UInt256.size)
  else (-(half : Int),half)

private def rank (signed : Bool) (x : UInt256) : Int :=
  if signed then x.toSignedNat else x.toNat

private theorem ordered {env a x} (signed : Bool) (read : Arg.word env a = some x) :
    (orderRange signed a).1 ≤ rank signed x ∧ rank signed x < (orderRange signed a).2 := by
  have h := within read
  have size : x.toNat < UInt256.size := x.val.isLt
  have width : UInt256.size = half+half := by decide
  cases signed
  · simpa [orderRange,rank] using h
  · simp only [orderRange,rank,UInt256.toSignedNat,show UInt256.size / 2 = half from rfl,
      Bool.not_true,Bool.false_or,decide_eq_true_eq,ite_true]
    split <;> split <;> try split
    all_goals dsimp only <;> omega

/-- For a strict comparison a single shared endpoint can already
    preclude one outcome. It does not establish equality or the
    opposite strict inequality. -/
private def less? (signed : Bool) (a b : Arg) :
    Option (Known (if signed then UInt256.slt else UInt256.lt) a b) := do
  if same : a = b then
    return ⟨0,by
      intro env x y first second
      subst b
      have eq := Option.some.inj (first.symm.trans second)
      subst y
      cases signed <;> simp [UInt256.lt,UInt256.slt] <;> rfl⟩
  let left := orderRange signed a
  let right := orderRange signed b
  if lt : left.2 ≤ right.1 then
    return ⟨1,by
      intro env x y first second
      have h := Int.lt_of_lt_of_le (ordered signed first).2 (Int.le_trans lt (ordered signed second).1)
      cases signed
      · have ok : x.toNat < y.toNat := by simpa [rank] using h
        exact ite_eq_left ok
      · have ok : x.toSignedNat < y.toSignedNat := h
        exact ite_eq_left ok⟩
  if ge : right.2 ≤ left.1 + 1 then
    return ⟨0,by
      intro env x y first second
      have lower := (ordered signed first).1
      have upper := (ordered signed second).2
      have h : ¬ rank signed x < rank signed y := by unfold left right at ge; omega
      cases signed
      · have ok : ¬ x.toNat < y.toNat := by simpa [rank] using h
        exact ite_eq_right ok
      · have ok : ¬ x.toSignedNat < y.toSignedNat := h
        exact ite_eq_right ok⟩
  none

private def constantBit {src pc port} (o : Operator) (a b : Arg) (rest : List Arg)
    (site : Valid src pc o.op none) (arity : o.op.popArity = 2) (push : o.op.pushArity = 1)
    (room : rest.length+1 ≤ 1024) (q : Known (fun x y => o.value [x,y]) a b) :
    Step src pc (a::b::rest) port :=
  ⟨.literal q.value::rest,false,fun t =>
    reuse o site a b (.literal q.value) rest arity push room
      (fun x y => congrArg some (q.valid x y).symm) t⟩

/-- Eliminate a second test only if every word in the incoming range
    gives the same bit. Charge ISZERO even when the bit is constant. -/
private def knownZero? {src pc port} (slots : List Arg) (site : Valid src pc .ISZERO none) :
    Option (Step src pc slots port) := do
  match hs : slots with
  | [] => none
  | a::rest => do
    guard a.binding.isSome
    let value : UInt256 := if (interval a).1 > 0 then 0 else 1
    if safe : ((interval a).1 > 0 ∨ (interval a).2 ≤ 1) ∧ rest.length+1 ≤ 1024 then
      return ⟨.literal value::rest,false,fun tail => by
        rw [hs]
        refine wiring site (by change rest.length+1+1 ≤ 1024+1; omega) (fun _ _ => rfl) ?_ tail
        intro s env vs _ vals _
        rw [arguments_cons] at vals
        cases av : a.word env <;> simp [av] at vals
        cases more : arguments env rest <;> simp [more] at vals
        rename_i v ws
        subst vs
        have facts := within av
        have fixed : v.isZero = value := by
          by_cases pos : (interval a).1 > 0
          · simp only [value,UInt256.isZero,ite_eq_left pos,ite_eq_right (show v.toNat ≠ 0 by omega)]; rfl
          · simp only [value,UInt256.isZero,ite_eq_right pos,ite_eq_left (show v.toNat = 0 by omega)]; rfl
        refine ⟨v.isZero::ws,?_,rfl⟩
        rw [arguments_cons,fixed,more]; rfl⟩
    else none

def fixedComparison? {src pc op port} (slots : List Arg) (site : Valid src pc op none) :
    Option (Step src pc slots port) := do
  if hz : op = .ISZERO then return ← knownZero? slots (hz ▸ site)
  guard (op == .EQ || op == .LT || op == .GT || op == .SLT || op == .SGT)
  match hs : slots with
  | a::b::rest =>
    guard (a.binding.isSome || b.binding.isSome)
    if room : rest.length+1 ≤ 1024 then
      match ho : op with
      | .CompBit .EQ =>
        let q ← equality? a b
        return hs ▸ constantBit (binaryRule .eq) a b rest (by rw [ho] at site; exact site) rfl rfl room q
      | .CompBit .LT =>
        let q ← less? false a b
        return hs ▸ constantBit (binaryRule .lt) a b rest (by rw [ho] at site; exact site) rfl rfl room q
      | .CompBit .GT =>
        let q ← less? false b a
        return hs ▸ constantBit (binaryRule .gt) a b rest (by rw [ho] at site; exact site) rfl rfl room q.swap
      | .CompBit .SLT =>
        -- The signed helper also restores the caller's ordinary names
        -- when the nonnegative operand is tested against zero.
        if let (.signed _ false,.literal z) := (a,b) then guard (z != 0)
        let q ← less? true a b
        return hs ▸ constantBit (binaryRule .slt) a b rest (by rw [ho] at site; exact site) rfl rfl room q
      | .CompBit .SGT =>
        let q ← less? true b a
        return hs ▸ constantBit (binaryRule .sgt) a b rest (by rw [ho] at site; exact site) rfl rfl room q.swap
      | _ => none
    else none
  | _ => none

end Decompiler.High.Flow.Bounds
