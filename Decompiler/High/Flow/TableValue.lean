import Decompiler.High.Flow.CodeTable
import Decompiler.High.Flow.BoundsCompile

/-!
Indexed code records. A record ending at byte 32 supplies a known suffix
of MLOAD(0). Other bytes of that word are data, not assumed padding. SHR
can shorten the suffix and an AND that only reads known bits is exact.
-/
namespace Decompiler.High.Flow.TableValue
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)
open DecompilerBase.Formal (Row)

private def value (src : ByteArray) (offset len : UInt256) : Nat :=
  Data.Bytes.bytesToBigEndianNat (MachineState.readPadded src offset.toNat len.toNat) % 2^(8*len.toNat)

private def loaded (src : ByteArray) (offset len : UInt256) (n : Nat) :=
  Arg.fragment n (8*len.toNat) (value src offset len)

/-- A very short straight-line continuation can use the actual copy
    result. Its hypothesis is discharged at the preceding CODECOPY. -/
private structure Following (src : ByteArray) (dst offset len pc : UInt256)
    (args : List Arg) (port : Option Port) where
  body : Expr
  closes : ∀ d s env ks vs, Ready src s → arguments env args = some vs →
    ∀ old, s.memory = MachineState.writeBytes old (MachineState.readPadded src offset.toNat len.toNat) dst.toNat →
    ∀ sc : Scope src port d, sc.valid env ks →
      Open d sc.cut (raw s pc vs) (machine s env ks (.eval body))

private def read {src pc port} (dst offset len : UInt256) (aligned : dst.toNat+len.toNat = 32)
    (site : Valid src pc .MLOAD none) (rest : List Arg) (room : rest.length+1 ≤ 1024)
    (n : Nat) (free : Fresh n rest) (safe : floor port ≤ n)
    (tail : Region src (pc+1) (loaded src offset len n::rest) port) :
    Following src dst offset len pc (.literal 0::rest) port where
  body := .bind false [some n] (.meter [.memory 3 (.const 0) (.const 32) 0]
    (Bytes.unpackWord (Bytes.slice .buffer (.literal 0) (.literal 32)))) tail.body
  closes := by
    intro d s env ks vs live vals old written sc inside
    rw [arguments_cons] at vals
    cases keep : arguments env rest <;> simp [keep,Arg.word] at vals
    rename_i ws
    subst vs
    have cap : ws.length+1 ≤ 1024 := argLength keep ▸ room
    have low := (instruction live site (vs := 0::ws) (Nat.add_le_add_right cap 1)).trans
      (Bytes.sourceLoad s pc 0 ws)
    have pos : Arg.word env (.literal 0) = some 0 := rfl
    have size : Arg.word env (.literal 32) = some 32 := rfl
    refine Bytes.bindRead tail free safe live site (fun _ _ => rfl) keep
      (Bytes.quoteRead s 3 0 pos size) low (Bytes.load_eval (Bytes.paidReady live _ _) pos) ?_ sc inside
    apply Arg.fragment_word.mpr
    refine ⟨by simp [List.lookup],?_⟩
    rw [written]
    have lowBits := CodeTable.read_suffix old (MachineState.readPadded src offset.toNat len.toNat)
      dst.toNat (by rw [Proof.Memory.read_size]; exact aligned)
    rw [Proof.Memory.read_size] at lowBits
    exact lowBits

private def zero {src dst offset len pc rest port}
    (ins : PushStep src pc 0) (room : List.length rest+1 ≤ 1024)
    (tail : Following src dst offset len (pc+UInt256.ofNat ins.width) (.literal 0::rest) port) :
    Following src dst offset len pc rest port where
  body := meterFirst (.fixed ins.cost) tail.body
  closes := by
    intro d s env ks vs live vals old written sc inside
    exact enterWiring (after := .literal 0::rest) ins.site room (fun _ _ => rfl)
      (fun u _ ws _ ok paid => ⟨0::ws,by rw [arguments_cons,ok]; rfl,paidPush _ _ _ _ ins.encoding u pc ws paid⟩)
      s.memory live vals sc tail.body (fun ws eq =>
        tail.closes d _ env ks ws (live.deduct _) eq old written sc inside)

private def discard {src dst offset len pc a rest port}
    (site : Valid src pc .POP none) (room : List.length rest+1 ≤ 1024)
    (tail : Following src dst offset len (pc+1) rest port) :
    Following src dst offset len pc (a::rest) port where
  body := meterFirst (.fixed 2) tail.body
  closes := by
    intro d s env ks vs live vals old written sc inside
    exact enterWiring site (Nat.le.step room) (fun _ _ => rfl) popStep
      s.memory live vals sc tail.body (fun ws eq =>
        tail.closes d _ env ks ws (live.deduct _) eq old written sc inside)

structure Plan (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port) where
  atLoad : UInt256
  leading : List Row
  args : List Arg
  lift : Region src (atLoad+1) args port → Region src pc slots port

def recognize {src pc port} (site : Valid src pc .CODECOPY none) (slots : List Arg)
    (n : Nat) (safe : floor port ≤ n) : Option (Plan src pc slots port) := do
  let drop := src[(pc+1).toNat]? == some 0x50
  match eq : slots with
  | .literal dst::.literal offset::.literal len::rest =>
    if ok : dst.toNat+len.toNat = 32 ∧ 0 < len.toNat ∧ rest.length+1 ≤ 1024 then
      match drop,hr : rest with
      | true,a::remaining =>
        let step ← pushZero? src (pc+1+1)
        let atLoad := pc+1+1+UInt256.ofNat step.width
        if sites : Valid src (pc+1) .POP none ∧ Valid src atLoad .MLOAD none ∧
            Fresh n remaining ∧ remaining.length+1 ≤ 1024 then
          return ⟨atLoad,[sourceRow src (pc+1) .POP,sourceRow src (pc+1+1) (.Push step.op)],
            loaded src offset len n::remaining,fun tail =>
              let r := read dst offset len ok.1 sites.2.1 remaining sites.2.2.2 n sites.2.2.1 safe tail
              let body := discard (a := a) sites.1 sites.2.2.2 (zero step sites.2.2.2 r)
              by rw [eq,hr]; exact Transfers.codeThen dst offset len (a::remaining) site sites.2.2.2 body.body body.closes⟩
        else none
      | false,_ =>
        let step ← pushZero? src (pc+1)
        let atLoad := pc+1+UInt256.ofNat step.width
        if sites : Valid src atLoad .MLOAD none ∧ Fresh n rest then
          return ⟨atLoad,[sourceRow src (pc+1) (.Push step.op)],loaded src offset len n::rest,fun tail =>
            let r := read dst offset len ok.1 sites.1 rest ok.2.2 n sites.2 safe tail
            let body := zero step ok.2.2 r
            eq ▸ Transfers.codeThen dst offset len rest site (by omega) body.body body.closes⟩
        else none
      | _,_ => none
    else none
  | _ => none

private theorem shifted {k : UInt256} {bits low : Nat} {v : UInt256}
    (known : v.toNat % 2^bits = low) (fits : k.toNat < bits) (small : bits ≤ 256) :
    (v.shiftRight k).toNat % 2^(bits-k.toNat) = low / 2^k.toNat := by
  rw [Bounds.shift v (by omega),← Nat.mod_mul_right_div_self,← Nat.pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt fits),known]

private theorem maskValue {mask v : UInt256} {bits low : Nat}
    (within : mask.toNat < 2^bits) (known : v.toNat % 2^bits = low) :
    mask.land v = UInt256.ofNat (mask.toNat &&& low) := by
  have h : mask.toNat &&& v.toNat < 2^bits := Nat.lt_of_le_of_lt Nat.and_le_left within
  have raw := Nat.and_mod_two_pow (a := mask.toNat) (b := v.toNat) (n := bits)
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt within,known] at raw
  rw [← raw]
  rfl

/-- If the only use of a shifted table record is a mask within the
    known part, the temporary has no remaining consumer. Retain all
    three distinct payments and no new local. -/
private def extract {src pc port} (k mask : UInt256) (id bits low : Nat) (rest : List Arg)
    (shift : Valid src pc .SHR none) (cap : rest.length+2 ≤ 1024)
    (fits : k.toNat < bits) (small : bits ≤ 256) (within : mask.toNat < 2^(bits-k.toNat))
    (p : Operation.PushOp) (width : Nat) (positive : p.width.val ≠ 0)
    (push : Valid src (pc+1) (.Push p) (some (mask,width)))
    (band : Valid src (pc+1+UInt256.ofNat (width+1)) .AND none)
    (tail : Region src (pc+1+UInt256.ofNat (width+1)+1)
      (.literal (.ofNat (mask.toNat &&& (low/2^k.toNat)))::rest) port) :
    Region src pc (.literal k::.fragment id bits low::rest) port where
  body := meterFirst (.fixed 3) (meterFirst (.fixed (Gas.baseCost .Osaka (.Push p)))
    (meterFirst (.fixed 3) tail.body))
  closes := by
    intro doc s env ks vs r vals sc inside
    rw [arguments_cons,arguments_cons] at vals
    cases av : Arg.word env (.fragment id bits low) <;>
      simp [av,show Arg.word env (.literal k) = some k from rfl] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v ws
    subst vs
    have room : ws.length+2 ≤ 1024 := argLength rv ▸ cap
    let paid := (r.deduct 3).deduct (Gas.baseCost .Osaka (.Push p))
    let atAnd := pc+1+UInt256.ofNat (width+1)
    refine enterValues r sc shift (by change ws.length+1+1+1 ≤ 1024+2; omega)
      (fun _ _ => rfl) (pc+1) (v.shiftRight k::ws) (fun _ _ => rfl) ?_
    refine enterValues (r.deduct 3) sc push room (fun _ _ => rfl)
      atAnd (mask::v.shiftRight k::ws)
      (fun t => paidPush p _ mask (width+1) (by simp [positive]) t (pc+1) _) ?_
    refine enterValues paid sc band (by change ws.length+1+1+1 ≤ 1024+2; omega)
      (fun _ _ => rfl) (atAnd+1) (mask.land (v.shiftRight k)::ws)
      (fun _ _ => rfl) ?_
    apply tail.closes doc _ env ks _ (paid.deduct 3) _ sc inside
    rw [arguments_cons,rv,maskValue within (shifted (Arg.fragment_word.mp av).2 fits small)]
    rfl

structure Field (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port) where
  literal : Row
  atAnd : UInt256
  args : List Arg
  lift : Region src (atAnd+1) args port → Region src pc slots port

def field? {src pc port} (slots : List Arg) (site : Valid src pc .SHR none) :
    Option (Field src pc slots port) := do
  match h : slots with
  | .literal k::.fragment id bits low::rest =>
    let (.Push p,some (m,w)) ← DecompilerBase.Formal.decode src (pc+1).toNat | none
    let atAnd := pc+1+UInt256.ofNat (w+1)
    if ok : rest.length+2 ≤ 1024 ∧ k.toNat < bits ∧ bits ≤ 256 ∧ m.toNat < 2^(bits-k.toNat) ∧
        p.width.val ≠ 0 ∧ Valid src (pc+1) (.Push p) (some (m,w)) ∧ Valid src atAnd .AND none then
      return ⟨sourceRow src (pc+1) (.Push p), atAnd,
        .literal (.ofNat (m.toNat &&& (low/2^k.toNat)))::rest, fun t => by
          rw [h]
          exact extract k m id bits low rest site ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 p w
            ok.2.2.2.2.1 ok.2.2.2.2.2.1 ok.2.2.2.2.2.2 t⟩
    else none
  | _ => none

/-- Shifting a word right discards that many of its known low bits. -/
private def shift {src pc port} (k : UInt256) (id bits low : Nat) (rest : List Arg)
    (site : Valid src pc .SHR none) (cap : rest.length+1 ≤ 1024)
    (fits : k.toNat < bits) (small : bits ≤ 256)
    (fresh : Nat) (free : Fresh fresh rest) (safe : floor port ≤ fresh)
    (tail : Region src (pc+1) (.fragment fresh (bits-k.toNat) (low/2^k.toNat)::rest) port) :
    Region src pc (.literal k::.fragment id bits low::rest) port :=
  calculationAs (binaryRule .shr).metered site [.literal k,.fragment id bits low] rest rfl
    (by change rest.length+1+1+1 ≤ 1024+2; omega) fresh free safe
    (.fragment fresh (bits-k.toNat) (low/2^k.toNat)) (by
      intro env xs read
      rw [arguments_cons,arguments_cons] at read
      cases h : Arg.word env (.fragment id bits low) <;>
        simp [h,show Arg.word env (.literal k) = some k from rfl,arguments] at read
      rename_i x
      subst xs
      apply Arg.fragment_word.mpr
      refine ⟨by simp [List.lookup],?_⟩
      change (x.shiftRight k).toNat % 2^(bits-k.toNat) = low / 2^k.toNat
      exact shifted (Arg.fragment_word.mp h).2 fits small) tail

private def masked {src pc port} (mask : UInt256) (id bits low : Nat) (rest : List Arg)
    (site : Valid src pc .AND none) (cap : rest.length+1 ≤ 1024)
    (within : mask.toNat < 2^bits)
    (tail : Region src (pc+1) (.literal (.ofNat (mask.toNat &&& low))::rest) port) :
    Region src pc (.literal mask::.fragment id bits low::rest) port :=
  Bounds.reuse (binaryRule .and) site (.literal mask) (.fragment id bits low)
    (.literal (.ofNat (mask.toNat &&& low))) rest rfl rfl cap (by
      intro env x y first second
      have eq : mask = x := Option.some.inj first
      subst x
      exact congrArg some (maskValue within (Arg.fragment_word.mp second).2).symm) tail

def arithmetic? {src pc port op} (slots : List Arg) (site : Valid src pc op none)
    (fresh : Nat) (safe : floor port ≤ fresh) : Option (Bounds.Step src pc slots port) := do
  match h : slots with
  | .literal n::.fragment id bits low::rest =>
    if room : rest.length+1 ≤ 1024 ∧ bits ≤ 256 then
      if ok : op = .SHR ∧ n.toNat < bits ∧ Fresh fresh rest then
        return ⟨.fragment fresh (bits-n.toNat) (low/2^n.toNat)::rest,true,fun t => by
          rw [h]
          exact shift n id bits low rest (ok.1 ▸ site) room.1 ok.2.1 room.2 fresh ok.2.2 safe t⟩
      if ok : op = .AND ∧ n.toNat < 2^bits then
        return ⟨.literal (.ofNat (n.toNat &&& low))::rest,false,fun t => by
          rw [h]
          exact masked n id bits low rest (ok.1 ▸ site) room.1 ok.2 t⟩
    none
  | _ => none

end Decompiler.High.Flow.TableValue
