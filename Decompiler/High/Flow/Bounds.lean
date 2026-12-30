import Decompiler.High.Flow.IndexCases
import Decompiler.High.Flow.Branch

/-!
Path facts for scalar words. All interval bounds are natural numbers,
with an inclusive lower and exclusive upper endpoint. An alias can use
a tighter interval only after the tested word has been read in the same
environment. The solver never derives a fact just from an opcode pattern.
-/
namespace Decompiler.High.Flow.Bounds
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

structure Fact where
  id : Nat
  lo : Nat
  hi : Nat

def Holds (env : Locals) : Option Fact → Prop
  | none => True
  | some f => ∃ v, env.lookup f.id = some (.uint v) ∧ f.lo ≤ v.toNat ∧ v.toNat < f.hi

def sharpen (f : Fact) (a : Arg) : Arg :=
  if a.binding == some f.id then .bounded f.id f.lo f.hi else a

def refineArgs (args : List Arg) : Option Fact → List Arg
  | none => args
  | some f => args.map (sharpen f)

private theorem binding {env a v id} (ok : Arg.word env a = some v) (key : a.binding = some id) :
    env.lookup id = some (.uint v) := by
  cases a with
  | literal => contradiction
  | signed n neg => cases key; exact (Arg.signed_word.mp ok).1
  | bounded n lo hi => cases key; exact (Arg.bounded_word.mp ok).1
  | choices n labels => cases key; exact (Arg.choices_word.mp ok).1
  | fragment n bits low => cases key; exact (Arg.fragment_word.mp ok).1
  | «local» n =>
    cases key
    cases val : env.lookup id with
    | none => simp [Arg.word,val] at ok
    | some x => cases x <;> simp [Arg.word,val] at ok; simp [ok]

theorem read_refined {env f args ws} (known : Holds env f) (read : arguments env args = some ws) :
    arguments env (refineArgs args f) = some ws := by
  cases f with
  | none => exact read
  | some f =>
    obtain ⟨v,found,lo,hi⟩ := known
    induction args generalizing ws with
    | nil => exact read
    | cons a args ih =>
      rw [arguments_cons] at read
      cases av : a.word env <;> simp [av] at read
      cases more : arguments env args <;> simp [more] at read
      rename_i x vs
      subst ws
      have same : (sharpen f a).word env = some x := by
        unfold sharpen
        split
        · rename_i key
          have eq := Option.some.inj ((binding av (eq_of_beq key)).symm.trans found)
          cases eq
          exact Arg.bounded_word.mpr ⟨found,lo,hi⟩
        · exact av
      change arguments env (sharpen f a :: refineArgs args (some f)) = _
      rw [arguments_cons,same,ih more]; rfl

/-- A comparison or high-bit extraction yields either zero or one.
    Branch at that computation and specialize all retained aliases. -/
structure Test (o : Operator) (a b : Arg) where
  zero : Option Fact
  one : Option Fact
  cases : ∀ {env x y}, a.word env = some x → b.word env = some y →
    let value := o.value [x,y]
    (value = 0 ∧ Holds env zero) ∨ (value = 1 ∧ Holds env one)

def decideAt {src pc} (o : Operator) (site : Valid src pc o.op none) (a b : Arg) (rest : List Arg)
    (arity : o.op.popArity = 2) (room : rest.length + 1 ≤ 1024)
    (push : o.op.pushArity = 1) (test : Test o a b) :
    Decision src pc (a::b::rest) where
  addr := pc+1
  jumpPC := pc
  yesArgs := .literal 0 :: refineArgs rest test.zero
  noArgs := .literal 1 :: refineArgs rest test.one
  header yes no := prependFee (.fixed (Gas.baseCost .Osaka o.op))
    (.branch (IndexCases.test (o.expr [a,b]) 0) yes no)
  opens := by
    intro d s env ks vs cut ready read yes no taken fall
    rw [arguments_cons,arguments_cons] at read
    cases va : a.word env <;> simp [va] at read
    cases vb : b.word env <;> simp [vb] at read
    cases vr : arguments env rest <;> simp [vr] at read
    rename_i x y ws
    subst vs
    have fits : ws.length+1 ≤ 1024 := argLength vr ▸ room
    let v := o.value [x,y]
    let t := deduct s (Gas.baseCost .Osaka o.op)
    have live : Ready src t := ready.deduct _
    have args : arguments env [a,b] = some [x,y] := by rw [arguments_cons,arguments_cons,va,vb]; rfl
    have len : [x,y].length = o.op.popArity := arity.symm
    have value : Bytes.Eval d t env (o.expr [a,b]) (.uint v) :=
      fun stack => o.high d t env stack _ _ live args len
    refine ZeroBranch.advance ready site (by simp only [List.length_cons,arity,push]; omega)
      o.quiet (pc+1) (v::ws) (o.source s pc [x,y] ws len _)
      (IndexCases.select live value 0 yes no) ?_
    rcases test.cases va vb with ⟨eq,h⟩ | ⟨eq,h⟩
    · change v = 0 at eq
      rw [eq,ite_eq_left rfl]
      exact taken _ _ live (by rw [arguments_cons,read_refined h vr]; rfl)
    · change v = 1 at eq
      rw [eq,ite_eq_right (show (1 : UInt256) ≠ 0 by decide)]
      exact fall _ _ live (by rw [arguments_cons,read_refined h vr]; rfl)


def half := UInt256.size / 2

/-- A positive signed integer is also a nonzero unsigned integer with
    its high bit clear. No signed-to-unsigned implication holds without
    the sign condition. -/
def positive (a : Arg) (id : Nat) (name : a.binding = some id) :
    Test (binaryRule .sgt) a (.literal 0) where
  zero := none
  one := some ⟨id,max 1 (interval a).1,min half (interval a).2⟩
  cases := by
    intro env x y first second
    have z : 0 = y := Option.some.inj second
    subst y
    change (x.sgt 0 = 0 ∧ True) ∨ (x.sgt 0 = 1 ∧ ∃ v, _)
    have found := binding first name
    have prior := within first
    have bound := show x.toNat < UInt256.size from x.val.isLt
    rw [UInt256.sgt,show UInt256.toSignedNat 0 = 0 from rfl,UInt256.toSignedNat]
    dsimp only
    by_cases small : x.toNat < UInt256.size / 2
    · rw [ite_eq_left small]
      split
      · have below : x.toNat < half := small
        exact .inr ⟨rfl, x, found, by omega, by omega⟩
      · exact .inl ⟨rfl,trivial⟩
    · rw [ite_eq_right small, ite_eq_right (by omega)]
      exact .inl ⟨rfl,trivial⟩

def unsignedBelow (a : Arg) (id : Nat) (name : a.binding = some id) (n : UInt256) :
    Test (binaryRule .lt) a (.literal n) where
  zero := none
  one := some ⟨id,(interval a).1,min n.toNat (interval a).2⟩
  cases := by
    intro env x y first second
    have eq : n = y := Option.some.inj second
    subst y
    change (x.lt n = 0 ∧ True) ∨ (x.lt n = 1 ∧ ∃ v, _)
    rw [UInt256.lt]
    split
    · have prior := within first
      exact .inr ⟨rfl,x,binding first name,prior.1,by simp; omega⟩
    · exact .inl ⟨rfl,trivial⟩

private theorem word_eq {x y : UInt256} (h : x.toNat = y.toNat) : x = y :=
  congrArg UInt256.mk (Fin.ext h)

theorem shift {n : UInt256} (y : UInt256) (small : n.toNat < 256) :
    (y.shiftRight n).toNat = y.toNat / 2^n.toNat := by
  rw [UInt256.shiftRight,ite_eq_right (Nat.not_le.mpr small)]
  change (y.val >>> n.val).val = _
  rw [Fin.shiftRight_val,Nat.shiftRight_eq_div_pow]
  rfl

def highBit (a : Arg) (id : Nat) (name : a.binding = some id) :
    Test (binaryRule .shr) (.literal 255) a where
  zero := some ⟨id,(interval a).1,min half (interval a).2⟩
  one := none
  cases := by
    intro env x y first second
    have eq : 255 = x := Option.some.inj first
    subst x
    have bound : y.toNat < half+half := y.val.isLt
    have h : (y.shiftRight 255).toNat = y.toNat / half :=
      shift (n := 255) y (by decide)
    change (y.shiftRight 255 = 0 ∧ ∃ v, _) ∨ (y.shiftRight 255 = 1 ∧ True)
    by_cases small : y.toNat < half
    · rw [Nat.div_eq_of_lt small] at h
      have prior := within second
      exact .inl ⟨word_eq h,y,binding second name,prior.1,by simp; omega⟩
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)] at h
      exact .inr ⟨word_eq h,trivial⟩

def below (id lo hi : Nat) (n : UInt256) (small : hi ≤ half) (pos : n.toNat < half) :
    Test (binaryRule .slt) (.bounded id lo hi) (.literal n) where
  zero := some ⟨id,n.toNat,hi⟩
  one := some ⟨id,lo,n.toNat⟩
  cases := by
    intro env x y first second
    have eq : n = y := Option.some.inj second
    subst y
    obtain ⟨known,lower,upper⟩ := Arg.bounded_word.mp first
    change (x.slt n = 0 ∧ ∃ v, _) ∨ (x.slt n = 1 ∧ ∃ v, _)
    unfold half at small pos
    simp only [UInt256.slt,UInt256.toSignedNat,ite_eq_left (Nat.lt_of_lt_of_le upper small),ite_eq_left pos]
    split
    · exact .inr ⟨rfl,x,known,lower,show x.toNat < n.toNat by omega⟩
    · exact .inl ⟨rfl,x,known,show n.toNat ≤ x.toNat by omega,upper⟩

private theorem sdiv_nat {a b : UInt256} (pos : 0 < b.toNat) (x : a.toNat < half)
    (y : b.toNat < half) : (a.sdiv b).toNat = a.toNat / b.toNat := by
  have fits : a.toNat / b.toNat < UInt256.size :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.val.isLt
  unfold half at x y
  simp only [UInt256.sdiv,ite_eq_right (Nat.ne_of_gt pos),UInt256.toSignedNat,ite_eq_left x,ite_eq_left y,
    ← Int.ofNat_tdiv,UInt256.ofSignedInt,Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (show (↑(a.toNat/b.toNat) : Int) < UInt256.size by omega),Int.toNat_natCast]
  exact Nat.mod_eq_of_lt fits

/-- On nonnegative signed inputs with a strictly positive divisor,
    SDIV is monotone in its numerator and antitone in its denominator.
    Use the inclusive last word of each half-open interval. -/
def divisionRange (a b : Arg) : Nat × Nat :=
  ((interval a).1 / ((interval b).2-1), ((interval a).2-1) / (interval b).1 + 1)

/-- Keep the original SDIV binding and checkpoint. A bounded quotient
    can rule out a second small-input branch after a reciprocal call. -/
def quotient {src pc port} (a b : Arg) (rest : List Arg)
    (site : Valid src pc .SDIV none) (cap : rest.length+1 ≤ 1024)
    (small : (interval a).2 ≤ half) (positive : 0 < (interval b).1) (upper : (interval b).2 ≤ half)
    (fresh : Nat) (free : Fresh fresh rest) (safe : floor port ≤ fresh)
    (tail : Region src (pc+1) (.bounded fresh (divisionRange a b).1 (divisionRange a b).2::rest) port) :
    Region src pc (a::b::rest) port :=
  calculationAs (binaryRule .sdiv).metered site [a,b] rest rfl
    (by change rest.length+1+1+1 ≤ 1024+2; omega) fresh free safe
    (.bounded fresh (divisionRange a b).1 (divisionRange a b).2) (by
      intro env xs read
      rw [arguments_cons,arguments_cons] at read
      cases av : a.word env <;> simp [av] at read
      cases bv : b.word env <;> simp [bv,arguments] at read
      rename_i x y
      subst xs
      obtain ⟨xl,xh⟩ := within av
      obtain ⟨yl,yh⟩ := within bv
      have pos := Nat.lt_of_lt_of_le positive yl
      apply Arg.bounded_word.mpr
      refine ⟨by simp [List.lookup],?_⟩
      change (divisionRange a b).1 ≤ (x.sdiv y).toNat ∧ (x.sdiv y).toNat < (divisionRange a b).2
      rw [sdiv_nat pos (Nat.lt_of_lt_of_le xh small) (Nat.lt_of_lt_of_le yh upper)]
      exact ⟨Nat.le_trans (Nat.div_le_div_right xl) (Nat.div_le_div_left (Nat.le_sub_one_of_lt yh) pos),
        Nat.lt_succ_of_le (Nat.le_trans (Nat.div_le_div_right (Nat.le_sub_one_of_lt xh))
          (Nat.div_le_div_left yl positive))⟩) tail

/-- Replace an arithmetic result by another operand only when its value
    is determined in every environment in which the two inputs exist. -/
def reuse {src pc port} (o : Operator) (site : Valid src pc o.op none)
    (a b value : Arg) (rest : List Arg) (arity : o.op.popArity = 2)
    (push : o.op.pushArity = 1) (cap : rest.length + 1 ≤ 1024)
    (ok : ∀ {env x y}, a.word env = some x → b.word env = some y →
      value.word env = some (o.value [x,y]))
    (tail : Region src (pc+1) (value::rest) port) : Region src pc (a::b::rest) port :=
  wiring site (by simp only [List.length_cons,arity,push]; omega) o.quiet
    (fun s env vs _ read paid => by
      rw [arguments_cons,arguments_cons] at read
      cases va : a.word env <;> simp [va] at read
      cases vb : b.word env <;> simp [vb] at read
      cases vr : arguments env rest <;> simp [vr] at read
      rename_i x y ws
      subst vs
      refine ⟨o.value [x,y]::ws,?_,o.source s pc [x,y] ws arity.symm _ paid⟩
      rw [arguments_cons,ok va vb,vr]; rfl) tail

/-- A contiguous low-bit mask is the identity on a value already known
    to fit. The upper bound of a fresh AND is valid for any mask. -/
theorem masked (x mask : UInt256) (k : Nat) (width : mask.toNat = 2^k-1)
    (small : x.toNat ≤ mask.toNat) : x.land mask = x := by
  apply word_eq
  change (x.toNat &&& mask.toNat) % UInt256.size = x.toNat
  have lt : x.toNat < 2^k := by
    have pos := Nat.pow_pos (by decide : 0 < 2) (n := k)
    omega
  rw [width,Nat.and_two_pow_sub_one_of_lt_two_pow lt,Nat.mod_eq_of_lt (show x.toNat < UInt256.size from x.val.isLt)]

private theorem land_comm (x y : UInt256) : x.land y = y.land x := by
  apply word_eq
  change (x.toNat &&& y.toNat) % UInt256.size = (y.toNat &&& x.toNat) % UInt256.size
  rw [Nat.and_comm]

def maskArgs (left : Bool) (mask : UInt256) (arg : Arg) : Arg × Arg :=
  if left then (.literal mask,arg) else (arg,.literal mask)

def dropMask {src pc port} (left : Bool) (mask : UInt256) (arg : Arg) (k : Nat) (rest : List Arg)
    (site : Valid src pc .AND none) (cap : rest.length+1 ≤ 1024)
    (width : mask.toNat = 2^k-1)
    (small : ∀ {env v}, arg.word env = some v → v.toNat ≤ mask.toNat)
    (tail : Region src (pc+1) (arg::rest) port) :
    let ab := maskArgs left mask arg
    Region src pc (ab.1::ab.2::rest) port :=
  let ab := maskArgs left mask arg
  reuse (binaryRule .and) site ab.1 ab.2 arg rest rfl rfl cap (by
    intro env x y first second
    change _ = some (x.land y)
    cases left
    · have eq : mask = y := Option.some.inj second
      subst y
      rw [masked x _ k width (small first)]
      exact first
    · have eq : mask = x := Option.some.inj first
      subst x
      rw [land_comm,masked y _ k width (small second)]
      exact second) tail

def recordMask {src pc port} (left : Bool) (mask : UInt256) (arg : Arg) (rest : List Arg)
    (site : Valid src pc .AND none) (cap : rest.length+1 ≤ 1024)
    (fresh : Nat) (free : Fresh fresh rest) (safe : floor port ≤ fresh)
    (tail : Region src (pc+1) (.bounded fresh 0 (mask.toNat+1)::rest) port) :
    let ab := maskArgs left mask arg
    Region src pc (ab.1::ab.2::rest) port :=
  let ab := maskArgs left mask arg
  calculationAs (binaryRule .and).metered site [ab.1,ab.2] rest rfl
    (by change rest.length+1+1+1 ≤ 1024+2; omega) fresh free safe
    (.bounded fresh 0 (mask.toNat+1)) (by
      intro env xs read
      rw [arguments_cons,arguments_cons] at read
      cases ax : ab.1.word env <;> simp [ax] at read
      cases by' : ab.2.word env <;> simp [by',arguments] at read
      rename_i x y
      subst xs
      apply Arg.bounded_word.mpr
      refine ⟨by simp [List.lookup],Nat.zero_le _,?_⟩
      change (x.toNat &&& y.toNat) % UInt256.size < mask.toNat+1
      apply Nat.lt_succ_of_le
      apply Nat.le_trans (Nat.mod_le ..)
      cases left
      · have eq : mask = y := Option.some.inj by'
        rw [eq]
        exact Nat.and_le_right
      · have eq : mask = x := Option.some.inj ax
        rw [eq,Nat.and_comm]
        exact Nat.and_le_right) tail

end Decompiler.High.Flow.Bounds
