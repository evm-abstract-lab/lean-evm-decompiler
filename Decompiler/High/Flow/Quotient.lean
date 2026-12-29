import Batteries.Tactic.OpenPrivate
import Decompiler.High.Flow.Engine

/-!
Checked quotient bounds for a short arithmetic window. An unsigned
quotient can be zero, small or large. Each input belongs to one case,
and every case must give the same executable expression. A signed
division can instead require a real branch on the resulting sign.
-/
namespace Decompiler.High.Flow.Routes.Quotient
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)
open private rangeStep from Decompiler.High.Flow.BoundsArithmetic

/-- A nonzero guard alone permits a fixed point on the small-input
    branch. This is an arithmetic counterexample, with no reachability
    assumption about an invocation of the contract. -/
theorem negative_reciprocal :
    let scale := UInt256.ofNat (10^18)
    let x := 0 - scale
    x ≠ 0 ∧ x.slt scale = 1 ∧ (scale * scale).sdiv x = x := by decide

/-- A divisor of one would preserve the exceptional negative value. -/
theorem unit_divisor :
    let x := SignedBranch.minimum
    x.slt 0 = 1 ∧ x.sdiv 1 = x ∧ 0 - x = x := by decide

/-- A positive signed divisor of at least two rules out the one value
    whose modular negation would still be negative. -/
theorem quotient_not_minimum (x n : UInt256)
    (lo : 2 ≤ n.toNat) (hi : n.toNat < UInt256.size/2) :
    (x.sdiv n).toNat ≠ UInt256.size/2 := by
  let q := x.toSignedNat.tdiv n.toSignedNat
  have even : UInt256.size = 2 * (UInt256.size/2) := by decide
  have pos : 0 < UInt256.size/2 := by decide
  have mag : x.toSignedNat.natAbs ≤ UInt256.size/2 := by
    have h : x.toNat < UInt256.size := x.val.isLt
    simp only [UInt256.toSignedNat]
    split <;> omega
  have small : q.natAbs < UInt256.size/2 := by
    have denom : n.toSignedNat = n.toNat := by simp [UInt256.toSignedNat,hi]
    unfold q
    rw [Int.natAbs_tdiv,denom,Int.natAbs_natCast]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ lo))
  rw [UInt256.sdiv,ite_eq_right (show n.toNat ≠ 0 by omega)]
  change (q % (UInt256.size : Int)).toNat % UInt256.size ≠ UInt256.size/2
  by_cases nonneg : 0 ≤ q
  · rw [Int.emod_eq_of_lt nonneg (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [← Int.add_mul_emod_self_right q 1 (UInt256.size : Int),Int.one_mul,Int.emod_eq_of_lt (by omega) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega

private def signTest (id : Nat) (yes no : Expr) : Expr :=
  .branch (IndexCases.test ((binaryRule .slt).expr [.local id,.literal 0]) 0) yes no

/-- Bind the metered SDIV once, then pass its checked sign to the ordinary
    successor compiler. The sign test is silent and no fee is skipped. -/
def signedDiv {src pc port} (a : Arg) (n : UInt256) (rest : List Arg)
    (site : Valid src pc .SDIV none) (room : rest.length+1 ≤ 1024)
    (lo : 2 ≤ n.toNat) (hi : n.toNat < UInt256.size/2)
    (id : Nat) (free : Fresh id rest) (safe : floor port ≤ id)
    (yes : Region src (pc+1) (.signed id false::rest) port)
    (neg : Region src (pc+1) (.signed id true::rest) port) :
    Region src pc (a::.literal n::rest) port where
  body := meterFirst (.fixed (Gas.baseCost .Osaka .SDIV))
    (.bind false [some id] ((binaryRule .sdiv).expr [a,.literal n]) (signTest id yes.body neg.body))
  closes := by
    intro d s env ks vs r vals sc inside
    rw [arguments_cons,arguments_cons] at vals
    cases av : a.word env <;> simp [av,show Arg.word env (.literal n) = some n from rfl] at vals
    cases tail : arguments env rest <;> simp [tail] at vals
    rename_i x ws
    subst vs
    let v := x.sdiv n
    let t := deduct s (Gas.baseCost .Osaka .SDIV)
    let live : Ready src t := r.deduct _
    let e := signTest id yes.body neg.body
    let rhs := (binaryRule .sdiv).expr [a,.literal n]
    let env' := (id,Scalar.uint v)::env
    let k := Kont.bind [some id] e
    have sz := argLength tail
    refine enterWireAt (next := pc+1) (vs := x::n::ws) site
      (by change ws.length+1+1+1 ≤ 1024+2; omega) (fun _ _ => rfl) s.memory r sc
      (.bind false [some id] rhs e) ?_
    intro paid
    refine ⟨v::ws,rfl,?_⟩
    have read : arguments env [a,.literal n] = some [x,n] := by rw [arguments_cons,av]; rfl
    have m := (live.raw (pc+1) (v::ws)).live
    have enter : d.step (machine t env ks (.eval (.bind false [some id] rhs e))) =
        some (machine t env (k::ks) (.eval rhs),[]) := liveStep live rfl
    have computed := (binaryRule .sdiv).high d t env (k::ks) _ _ live read rfl
    have bind : d.step (machine t env (k::ks) (.values [.uint v])) =
        some (machine t env' (.pop 1::ks) (.eval e),[]) := liveStep live rfl
    apply Open.before m enter
    apply Loops.prepend m computed
    apply Open.before m bind
    have cmp : Bytes.Eval d t env' ((binaryRule .slt).expr [.local id,.literal 0]) (.uint (v.slt 0)) :=
      fun stack => (binaryRule .slt).high d t env' stack _ [v,0] live
        (show arguments env' [.local id,.literal 0] = some [v,0] by simp [arguments,Arg.word,env',List.lookup]) rfl
    apply Loops.prepend m (IndexCases.select live cmp 0 yes.body neg.body)
    have known : env'.lookup id = some (.uint v) := by simp [env',List.lookup]
    have saved : arguments env' rest = some ws := (arguments_extend free).trans tail
    have active := sc.push (.uint v) inside safe
    by_cases pos : v.toNat < UInt256.size/2
    · have eq : v.slt 0 = 0 := by
        rw [UInt256.slt,show UInt256.toSignedNat 0 = 0 from rfl]
        simp [UInt256.toSignedNat,pos]
        rfl
      rw [ite_eq_left eq]
      exact yes.closes _ _ _ _ _ live (by
        rw [arguments_cons,(Arg.signed_word (n := id) (neg := false)).mpr ⟨known,by simpa [Arg.inRange] using pos⟩,saved]
        rfl) sc active
    · have bound : v.toNat < UInt256.size := v.val.isLt
      have lt : v.toSignedNat < 0 := by simp only [UInt256.toSignedNat,ite_eq_right pos]; omega
      have ne : v.slt 0 ≠ 0 := by
        rw [UInt256.slt,show UInt256.toSignedNat 0 = 0 from rfl,ite_eq_left lt]
        decide
      have neq : v.toNat ≠ UInt256.size/2 := quotient_not_minimum x n lo hi
      rw [ite_eq_right ne]
      exact neg.closes _ _ _ _ _ live (by
        rw [arguments_cons,(Arg.signed_word (n := id) (neg := true)).mpr ⟨known,by simp [Arg.inRange]; omega⟩,saved]
        rfl) sc active

open Bounds (interval within)

/-- Unsigned division also covers a zero denominator, which produces
    zero. The positive denominator path uses its actual lower bound. -/
def upper (a b : Arg) : Nat := ((interval a).2-1) / max 1 (interval b).1 + 1

private theorem upper_ok {a b : Arg} {env x y} (vx : a.word env = some x) (vy : b.word env = some y) :
    (x.div y).toNat < upper a b := by
  unfold upper
  by_cases zero : y.toNat = 0
  · rw [UInt256.div,ite_eq_left (show y.val.val = 0 from zero)]
    exact Nat.zero_lt_succ _
  · rw [UInt256.div,ite_eq_right (show y.val.val ≠ 0 from zero)]
    have lower : max 1 (interval b).1 ≤ y.toNat := by have := (within vy).1; omega
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.div_le_div_right (Nat.le_sub_one_of_lt (within vx).2))
      (Nat.div_le_div_left lower (by omega)))

private def flagLo (a : Arg) := if (interval a).2 ≤ 1 then 1 else 0
private def flagHi (a : Arg) := if 0 < (interval a).1 then 1 else 2

/-- Keep the same visible operation on both sides of a proof split. -/
def zeroStep {src pc port} (a : Arg) (rest : List Arg)
    (site : Valid src pc .ISZERO none) (room : rest.length+1 ≤ 1024)
    (id : Nat) (free : Fresh id rest) (safe : floor port ≤ id) :
    Bounds.Step src pc (a::rest) port :=
  let out := Arg.bounded id (flagLo a) (flagHi a)
  ⟨out::rest,true,fun tail => calculationAs (unaryRule .isZero).metered site [a] rest rfl
    (by change rest.length+1+1 ≤ 1024+1; omega) id free safe out (by
      intro env xs read
      rw [arguments_cons] at read
      cases av : a.word env <;> simp [av,arguments] at read
      rename_i x
      subst xs
      apply Arg.bounded_word.mpr
      refine ⟨by simp [List.lookup],?_⟩
      have fact := within av
      change flagLo a ≤ x.isZero.toNat ∧ x.isZero.toNat < flagHi a
      by_cases h : x.toNat = 0
      · have eq : x.isZero.toNat = 1 := by rw [UInt256.isZero,ite_eq_left h]; rfl
        rw [eq]
        unfold flagLo flagHi
        split <;> split <;> omega
      · have eq : x.isZero.toNat = 0 := by rw [UInt256.isZero,ite_eq_right h]; rfl
        rw [eq]
        unfold flagLo flagHi
        split <;> split <;> omega) tail⟩

def unsignedStep {src pc port} (a b : Arg) (rest : List Arg)
    (site : Valid src pc .DIV none) (room : rest.length+1 ≤ 1024)
    (id : Nat) (free : Fresh id rest) (safe : floor port ≤ id) :
    Bounds.Step src pc (a::b::rest) port :=
  rangeStep (binaryRule .div) a b rest site rfl rfl room id free safe (upper a b) upper_ok

/-- At the final multiplication, one factor can be zero even when a
    previous addition has wrapped. Check the product of inclusive maxima. -/
def finishStep {src pc port} (a b : Arg) (rest : List Arg)
    (site : Valid src pc .MUL none) (room : rest.length+1 ≤ 1024)
    (id : Nat) (free : Fresh id rest) (safe : floor port ≤ id)
    (small : ((interval a).2-1) * ((interval b).2-1) < Bounds.half) :
    Bounds.Step src pc (a::b::rest) port :=
  rangeStep (binaryRule .mul) a b rest site rfl rfl room id free safe Bounds.half (by
    intro env x y vx vy
    change (x.toNat*y.toNat)%UInt256.size < _
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul
      (Nat.le_sub_one_of_lt (within vx).2) (Nat.le_sub_one_of_lt (within vy).2))) small)

/-- A proof-only case split. Agreement of the emitted expressions is
    checked before publishing any one of them. -/
def cover {src pc port} (id hi : Nat) (rest : List Arg)
    (zero : Region src pc (.bounded id 0 1::rest) port)
    (few : Region src pc (.bounded id 1 3::rest) port)
    (many : Region src pc (.bounded id 3 hi::rest) port)
    (same : zero.body = few.body ∧ zero.body = many.body) :
    Region src pc (.bounded id 0 hi::rest) port where
  body := zero.body
  closes := by
    intro d s env ks vs r vals sc inside
    rw [arguments_cons] at vals
    cases av : Arg.word env (.bounded id 0 hi) <;> simp [av] at vals
    cases tail : arguments env rest <;> simp [tail] at vals
    rename_i x ws
    subst vs
    obtain ⟨read,_,limit⟩ := Arg.bounded_word.mp av
    have input (lo last : Nat) (h : lo ≤ x.toNat ∧ x.toNat < last) :
        arguments env (.bounded id lo last::rest) = some (x::ws) := by
      have found : Arg.word env (.bounded id lo last) = some x := Arg.bounded_word.mpr ⟨read,h⟩
      rw [arguments_cons,found,tail]; rfl
    by_cases z : x.toNat = 0
    · exact zero.closes _ _ _ _ _ r (input 0 1 (by omega)) sc inside
    by_cases small : x.toNat < 3
    · rw [same.1]
      exact few.closes _ _ _ _ _ r (input 1 3 (by omega)) sc inside
    rw [same.2]
    exact many.closes _ _ _ _ _ r (input 3 hi (by omega)) sc inside

end Decompiler.High.Flow.Routes.Quotient
