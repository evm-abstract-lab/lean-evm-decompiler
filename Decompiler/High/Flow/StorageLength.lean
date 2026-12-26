import Decompiler.High.Flow.ZeroBranch
import Decompiler.High.Flow.ByteValues
import Decompiler.Reading.ScalarViews

/-!
Legacy Solidity bytes and string headers and ABI payload sizes. The candidate starts with a
sampled word, independent of the key that was read. Each arithmetic and
stack operation has its own checked source site and gas checkpoint.
-/
namespace Decompiler.High.Flow.StorageLength

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Row)
open Dispatcher (Valid)

private def chargeEach (rows : List Row) (e : Expr) :=
  rows.foldr (fun row body => prependFee (.fixed row.cost) body) e

/-- A short sequence acting on one input above an untouched stack.
    The maximum live height of this decoder is four words plus that stack. -/
private structure Chain (src : ByteArray) (pc : UInt256) (out : UInt256 → List UInt256) where
  next : UInt256
  rows : List Row
  run : ∀ {d s env ks body cut} (v : UInt256) (ws : List UInt256),
    Ready src s → ws.length+4 ≤ 1024 →
    (∀ {t}, Ready src t → Open d cut (raw t next (out v ++ ws)) (machine t env ks (.eval body))) →
    Open d cut (raw s pc (v::ws)) (machine s env ks (.eval (chargeEach rows body)))

private def start (src : ByteArray) (pc : UInt256) : Chain src pc (fun v => [v]) :=
  ⟨pc,[],fun _ _ r _ tail => tail r⟩

private def extend {src pc before op imm} (c : Chain src pc before)
    (site : Valid src c.next op imm) (next : UInt256) (out : UInt256 → List UInt256)
    (limit : ∀ v, (before v).length+op.pushArity ≤ 4+op.popArity)
    (quiet : ∀ x y, operationEvents op x y = [])
    (execute : ∀ s v ws, ∀ h : Gas.baseCost .Osaka op ≤ s.gasAvailable,
      let lo := raw s c.next (before v ++ ws)
      callOperation op lo (lo.consumeGas _ h) imm =
        .ok (raw (deduct s (Gas.baseCost .Osaka op)) next (out v ++ ws))) : Chain src pc out where
  next := next
  rows := c.rows ++ [sourceRow src c.next op]
  run := by
    intro d s env ks body cut v ws r room tail
    unfold chargeEach
    rw [List.foldr_append]
    apply c.run v ws r room
    intro t live
    have cap : (before v ++ ws).length+op.pushArity ≤ 1024+op.popArity := by
      have := limit v
      rw [List.length_append]; omega
    exact ZeroBranch.advance live site cap quiet next (out v ++ ws) (execute t v ws)
      ⟨0,.nil _⟩ (tail (live.deduct _))

private def push? {src pc before} (c : Chain src pc before) (value : UInt256)
    (room : ∀ v, (before v).length+1 ≤ 4) : Option (Chain src pc (fun v => value::before v)) := do
  let (.Push op,imm) ← DecompilerBase.Formal.decode src c.next.toNat | none
  let ⟨(x,width),encoding⟩ ← pushInput? op imm
  if valid : x = value ∧ Valid src c.next (.Push op) imm then
    return extend c valid.2 (c.next+UInt256.ofNat width) _ room (fun _ _ => rfl)
      (fun s _ _ h => paidPush op imm value width (valid.1 ▸ encoding) s c.next _ h)
  else none

private def step? {src pc before} (c : Chain src pc before) (op : Operation)
    (out : UInt256 → List UInt256)
    (limit : ∀ v, (before v).length+op.pushArity ≤ 4+op.popArity)
    (quiet : ∀ x y, operationEvents op x y = [])
    (execute : ∀ s v ws, ∀ h : Gas.baseCost .Osaka op ≤ s.gasAvailable,
      let lo := raw s c.next (before v ++ ws)
      callOperation op lo (lo.consumeGas _ h) none =
        .ok (raw (deduct s (Gas.baseCost .Osaka op)) (c.next+1) (out v ++ ws))) :
    Option (Chain src pc out) := do
  if valid : Valid src c.next op none then
    return extend c valid (c.next+1) out limit quiet execute
  else none

private def flag (v : UInt256) := UInt256.isZero (UInt256.land 1 v)
private def mask (v : UInt256) := UInt256.sub (UInt256.mul 256 (flag v)) 1
private def payload (v : UInt256) := UInt256.land (mask v) v

/-- No slot or program counter is fixed. The immediates may be encoded
    at any valid PUSH width. Only the final division binds a value. -/
private def sequence? (src : ByteArray) (pc : UInt256) :
    Option (Chain src pc (fun v => [UInt256.div (payload v) 2])) := do
  let c ← push? (start src pc) 1 (by intro v; simp)
  let c ← step? c (.Dup ⟨1⟩) (fun v => [v,1,v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  let c ← push? c 1 (by intro v; simp)
  let c ← step? c .AND (fun v => [UInt256.land 1 v,1,v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  let c ← step? c .ISZERO (fun v => [flag v,1,v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  let c ← push? c 256 (by intro v; simp)
  let c ← step? c .MUL (fun v => [UInt256.mul 256 (flag v),1,v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  let c ← step? c .SUB (fun v => [mask v,v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  let c ← step? c .AND (fun v => [payload v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  let c ← push? c 2 (by intro v; simp)
  let c ← step? c (.Swap ⟨0⟩) (fun v => [payload v,2])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  step? c .DIV (fun v => [UInt256.div (payload v) 2])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)

/-- The modular mask is all ones for an odd header. No hypothesis
    about the validity or length of the underlying bytes is needed. -/
theorem value (v : UInt256) :
    pureValues "storage.bytes_length" [] [.uint v] = some [.uint (UInt256.div (payload v) 2)] := by
  unfold payload mask flag
  rw [Reading.ScalarViews.packedLength_arithmetic]
  rfl

private def increment (v : UInt256) : UInt256 := UInt256.add 31 v
private def quotient (v : UInt256) : UInt256 := UInt256.div (increment v) 32

private theorem clearLowFive (x : UInt256) :
    UInt256.land (UInt256.lnot 31) x = UInt256.mul (UInt256.div x 32) 32 := by
  let mask := (UInt256.lnot 31).toNat
  have lower : (mask &&& x.toNat) % 2^5 = 0 := by
    rw [Nat.and_mod_two_pow,show mask % 2^5 = 0 by decide,Nat.zero_and]
  have upper : (mask &&& x.toNat) / 2^5 = x.toNat / 32 := by
    rw [Nat.and_div_two_pow,show mask / 2^5 = 2^251-1 by decide,Nat.and_comm,
      Nat.and_two_pow_sub_one_of_lt_two_pow]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^5)).mpr x.val.isLt
  have shape : mask &&& x.toNat = x.toNat / 32 * 32 := by
    have split := Nat.mod_add_div (mask &&& x.toNat) (2^5)
    rw [lower,upper,Nat.zero_add,Nat.mul_comm] at split
    exact split.symm
  apply congrArg UInt256.mk
  apply Fin.ext
  change (mask &&& x.toNat)%UInt256.size = (x.toNat / 32 * 32)%UInt256.size
  rw [shape]

/-- The mask may be a pushed word or computed using NOT. Restrict the
    otherwise equivalent arithmetic to a single observed input. -/
private def mask? {src pc} (c : Chain src pc (fun v => [increment v])) :
    Option (Chain src pc (fun v => [ceil32Word v]) × List Nat) := do
  let (mask,heights) ← (show Option (Chain src pc (fun v => [UInt256.lnot 31,increment v]) × List Nat) from do
    if let some small := push? c 31 (by intro v; simp) then
      let inverse ← step? small .NOT (fun v => [UInt256.lnot 31,increment v])
        (by intro v; simp only [List.length_cons,List.length_nil]; decide)
        (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      return (inverse,[2,1,2,2])
    let full ← push? c (UInt256.lnot 31) (by intro v; simp)
    return (full,[2,1,2]))
  let result ← step? mask .AND (fun v => [ceil32Word v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (by
      intro s v ws h
      have eq : UInt256.land (UInt256.lnot 31) (increment v) = ceil32Word v := clearLowFive _
      dsimp only
      rw [← eq]; rfl)
  return (result,heights)

/-- The legacy sequence rounds with word ADD, unsigned DIV and MUL.
    The aligned value may be observed on its own or followed by one
    extra length word. No bound on the input is used. -/
private def aligned? (src : ByteArray) (pc : UInt256) :
    Option (Chain src pc (fun v => [ceil32Word v]) × List Nat) := do
  let c ← push? (start src pc) 31 (by intro v; simp)
  let c ← step? c .ADD (fun v => [increment v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  if let some masked := mask? c then return masked
  let c ← push? c 32 (by intro v; simp)
  let c ← step? c (.Dup ⟨0⟩) (fun v => [32,32,increment v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  let c ← step? c (.Swap ⟨1⟩) (fun v => [increment v,32,32])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  let c ← step? c .DIV (fun v => [quotient v,32])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  let c ← step? c .MUL (fun v => [ceil32Word v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  return (c,[2,1,2,3,3,2])

private def withLength? {src pc} (c : Chain src pc (fun v => [ceil32Word v])) :
    Option (Chain src pc (fun v => [dynamicByteSize v])) := do
  let c ← push? c 32 (by intro v; simp)
  step? c .ADD (fun v => [dynamicByteSize v])
    (by intro v; simp only [List.length_cons,List.length_nil]; decide)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)

private theorem before {d cut x a b} (live : State.isDone x = false)
    (steps : Silent d a b) (after : Open d cut x b) : Open d cut x a := by
  rcases Open.aligned _ _ after with (⟨n,z,t,arrived⟩|done)|⟨es,l,h,lo,hi,rest⟩
  · obtain ⟨m,joined⟩ := steps.then (show Silent d _ _ from ⟨n,t⟩)
    exact Open.boundary ⟨m,z,joined,arrived⟩
  · exact (Bool.false_ne_true (live.symm.trans done.1)).elim
  · exact Open.join lo (steps.finish hi) rest

private def lower {src pc port id} (name : String) (result : UInt256 → UInt256)
    (c : Chain src pc (fun v => [result v]))
    (exactValue : ∀ v, pureValues name [] [.uint v] = some [.uint (result v)])
    (head : Arg) (rest : List Arg) (room : rest.length+4 ≤ 1024) (fresh : Fresh id rest) (safe : floor port ≤ id)
    (tail : Region src c.next (.local id::rest) port) : Region src pc (head::rest) port where
  body := .bind false [some id] (chargeEach c.rows (.apply name [] [head.expr])) tail.body
  closes := by
    intro d s env ks vs r vals sc inside
    rw [arguments_cons] at vals
    cases word : head.word env <;> simp [word] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i v ws
    subst vs
    have space : ws.length+4 ≤ 1024 := argLength kept ▸ room
    let k := Kont.bind [some id] tail.body
    let body := chargeEach c.rows (.apply name [] [head.expr])
    have enter : d.step (machine s env ks (.eval (.bind false [some id] body tail.body))) =
        some (machine s env (k::ks) (.eval body),[]) := liveStep r rfl
    apply Open.before (r.raw pc _).live enter
    apply c.run v ws r space
    intro t live
    have get := Bytes.unary (d := d) live (Bytes.word live word) (exactValue v)
    have bind : d.step (machine t env (k::ks) (.values [.uint (result v)])) =
        some (machine t ((id,.uint (result v))::env) (.pop 1::ks) (.eval tail.body),[]) :=
      liveStep live rfl
    exact before (live.raw c.next _).live ((get _).then (Silent.one bind))
      (tail.closes d t _ _ _ live (pushLocal fresh kept) sc (sc.push (.uint (result v)) inside safe))

structure Plan (src : ByteArray) (pc : UInt256) (slots : List Arg) (id : Nat) where
  next : UInt256
  rest : List Arg
  leading : List Row
  last : Row
  heights : List Nat
  lift : ∀ {port}, floor port ≤ id → Region src next (.local id::rest) port → Region src pc slots port

private def plan? {src pc id} (name : String) (result : UInt256 → UInt256)
    (c : Chain src pc (fun v => [result v]))
    (exactValue : ∀ v, pureValues name [] [.uint v] = some [.uint (result v)])
    (head : Arg) (rest : List Arg) (room : rest.length+4 ≤ 1024) (fresh : Fresh id rest)
    (heights : List Nat) : Option (Plan src pc (head::rest) id) := do
  let last::rev := c.rows.reverse | none
  return ⟨c.next,rest,rev.reverse,last,heights,lower name result c exactValue head rest room fresh⟩

/-- Filter unrelated constants by the byte after the initial PUSH. The
    complete checked walk still validates the first PUSH and its width.
    The heights account for every subsequent physical checkpoint. -/
def recognize (src : ByteArray) (pc first : UInt256) (width : Nat) (slots : List Arg) (id : Nat) :
    Option (Plan src pc slots id) := do
  let next := src[pc.toNat+width]?
  guard ((first == 1 && next == some 0x81) || (first == 31 && next == some 0x01))
  match hs : slots with
  | [] => none
  | head::rest =>
    guard head.binding.isSome
    if ok : rest.length+4 ≤ 1024 ∧ Fresh id rest then
      if first == 1 then
        let c ← sequence? src pc
        let plan ← plan? "storage.bytes_length" (fun v => UInt256.div (payload v) 2) c value
          head rest ok.1 ok.2 [2,3,4,3,3,4,3,2,1,2,2]
        return hs ▸ plan
      let (c,heights) ← aligned? src pc
      if let some full := withLength? c then
        let plan ← plan? "abi.dynamic_size" dynamicByteSize full (fun _ => rfl)
          head rest ok.1 ok.2 (heights ++ [1,2])
        return hs ▸ plan
      let plan ← plan? "abi.ceil32" ceil32Word c (fun _ => rfl) head rest ok.1 ok.2 heights
      return hs ▸ plan
    else none

end Decompiler.High.Flow.StorageLength
