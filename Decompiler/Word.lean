import EvmSemantics.Data.UInt256

namespace Decompiler.Word

open EvmSemantics

/-- EVM word operations in stack-pop order. Both abstract folding and the
    expression reader use the same Osaka word definitions as the reference. -/
def unary (op : UInt8) : Option (UInt256 → UInt256) :=
  match op with
  | 0x15 => some UInt256.isZero
  | 0x19 => some UInt256.lnot
  | 0x1e => some UInt256.clz
  | _ => none

def binary (op : UInt8) : Option (UInt256 → UInt256 → UInt256) :=
  match op with
  | 0x01 => some UInt256.add
  | 0x02 => some UInt256.mul
  | 0x03 => some UInt256.sub
  | 0x04 => some UInt256.div
  | 0x05 => some UInt256.sdiv
  | 0x06 => some UInt256.mod
  | 0x07 => some UInt256.smod
  | 0x0a => some UInt256.expFast
  | 0x0b => some UInt256.signExtend
  | 0x10 => some UInt256.lt
  | 0x11 => some UInt256.gt
  | 0x12 => some UInt256.slt
  | 0x13 => some UInt256.sgt
  | 0x14 => some UInt256.eq
  | 0x16 => some UInt256.land
  | 0x17 => some UInt256.lor
  | 0x18 => some UInt256.xor
  | 0x1a => some UInt256.byteAt
  | 0x1b => some fun shift v => UInt256.shiftLeft v shift
  | 0x1c => some fun shift v => UInt256.shiftRight v shift
  | 0x1d => some fun shift v => UInt256.sar v shift
  | _ => none

def eval (op : UInt8) : List UInt256 → Option UInt256
  | [a] => (unary op).map (· a)
  | [a,b] => (binary op).map (· a b)
  | [a,b,m] => if op == 0x08 then some (UInt256.addMod a b m)
    else if op == 0x09 then some (UInt256.mulMod a b m) else none
  | _ => none

end Decompiler.Word

namespace Decompiler.Graph

open EvmSemantics

inductive Words where
  | any
  | finite (values : List Nat)
  | interval (lo hi : Nat)
  | bits (zeros ones : Nat)
  | congruent (modulus residue : Nat)
  deriving BEq, DecidableEq, Inhabited, Repr

namespace Words

def contains : Words → Nat → Prop
  | .any, _ => True
  | .finite vs, n => n ∈ vs
  | .interval lo hi, n => lo ≤ n ∧ n ≤ hi
  | .bits zeros ones, n => n &&& zeros = 0 ∧ n &&& ones = ones
  | .congruent m r, n => n % m = r

def bounded (vs : List Nat) : Words :=
  let xs := vs.eraseDups.mergeSort
  if xs.length ≤ 8 then .finite xs else .any

theorem bounded_sound {x : Nat} {vs : List Nat} (h : x ∈ vs) : (bounded vs).contains x := by
  by_cases small : vs.eraseDups.length ≤ 8
  · simpa [bounded, small, contains] using h
  · simp [bounded, small, contains]

def one (v : Nat) : Words := .finite [v]

def exactly : Words → Option Nat
  | .finite [v] => some v
  | .interval lo hi => if lo == hi then some lo else none
  | _ => none

def bounds : Words → Nat × Nat
  | .finite (x :: xs) => (xs.foldl min x, xs.foldl max x)
  | .interval lo hi => (lo,hi)
  | .bits zeros ones => (ones,(UInt256.size-1) ^^^ zeros)
  | .congruent _ r => (r,UInt256.size-1)
  | _ => (0,UInt256.size-1)

def join : Words → Words → Words
  | .finite xs, .finite ys => bounded (xs++ys)
  | .interval a b, .interval c d => .interval (min a c) (max b d)
  | _, _ => .any

theorem join_sound (a b : Words) (x : Nat) (h : a.contains x ∨ b.contains x) :
    (a.join b).contains x := by
  cases a <;> cases b <;> simp_all [join, contains]
  · apply bounded_sound
    simpa using h
  · omega

/-- A changing component at a repeatedly visited back edge may widen to top.
    Stable components retain their information. -/
def widen (a b : Words) : Words := if a = b then a else .any

theorem widen_sound (a b : Words) (x : Nat) (h : a.contains x ∨ b.contains x) :
    (widen a b).contains x := by
  by_cases e : a = b
  · subst b
    simpa [widen] using h
  · simp [widen,e,contains]

def mayZero (a : Words) : Bool :=
  match a with
  | .finite xs => xs.contains 0
  | .interval lo _ => lo == 0
  | .bits _ ones => ones == 0
  | .congruent _ r => r == 0
  | .any => true

def mayNonzero (a : Words) : Bool :=
  match a with
  | .finite xs => xs.any (· != 0)
  | .interval _ hi => hi != 0
  | .bits zeros _ => zeros != UInt256.size-1
  | _ => true

private def knownBits : Words → Nat × Nat
  | .bits z o => (z,o)
  | .finite (x :: xs) =>
    let mask := UInt256.size-1
    (xs.foldl (fun z n => z &&& (mask ^^^ n)) (mask ^^^ x),xs.foldl (· &&& ·) x)
  | .congruent m r =>
    let mask := Nat.gcd m UInt256.size - 1
    (mask ^^^ (r &&& mask),r &&& mask)
  | _ => (0,0)

private def mask (z o : Nat) : Words :=
  if z == 0 && o == 0 then .any else if z ||| o == UInt256.size-1 then one o else .bits z o

private def congruence : Words → Nat × Nat
  | .congruent m r => (m,r)
  | .finite (x :: xs) =>
    let m := xs.foldl (fun g v => Nat.gcd g ((max x v)-(min x v))) UInt256.size
    (m,x % m)
  | _ => (1,0)

private def stride (m r : Nat) : Words :=
  let k := Nat.gcd m UInt256.size
  if k ≤ 1 then .any else .congruent k (r % k)

def accepts (w : Words) (n : Nat) : Bool :=
  match w with
  | .any => true
  | .finite vs => vs.contains n
  | .interval lo hi => lo ≤ n && n ≤ hi
  | .bits z o => n &&& z == 0 && n &&& o == o
  | .congruent m r => n % m == r

theorem accepts_iff_contains (w : Words) (x : Nat) : w.accepts x = true ↔ w.contains x := by
  cases w <;> simp [accepts,contains]

private def enumerate : List Words → Option (List (List UInt256))
  | [] => some [[]]
  | .finite xs :: tail => do
    let rest ← enumerate tail
    return xs.flatMap fun x => rest.map (UInt256.ofNat x :: ·)
  | _ => none

def supports : List Words → List UInt256 → Prop
  | [],[] => True
  | f::fs,v::vs => f.contains v.toNat ∧ supports fs vs
  | _,_ => False

private theorem ofNat_word (x : UInt256) : UInt256.ofNat x.toNat = x := by
  rcases x with ⟨n,h⟩
  simp [UInt256.ofNat,UInt256.toNat,Fin.ofNat,Nat.mod_eq_of_lt h]

private theorem enumerate_sound {fs : List Words} {xs : List UInt256} {ts : List (List UInt256)}
    (concrete : supports fs xs) (generated : enumerate fs = some ts) : xs ∈ ts := by
  induction fs generalizing xs ts with
  | nil =>
    cases xs with
    | nil => simp [enumerate] at generated; subst ts; simp
    | cons => simp [supports] at concrete
  | cons f fs ih =>
    cases xs with
    | nil => simp [supports] at concrete
    | cons x xs =>
      cases f with
      | any | interval | bits | congruent => simp [enumerate] at generated
      | finite vs =>
        cases ht : enumerate fs with
        | none => simp [enumerate,ht] at generated
        | some tail =>
          simp [enumerate,ht] at generated
          subst ts
          obtain ⟨hx,hxs⟩ := concrete
          apply List.mem_flatMap.mpr
          exact ⟨x.toNat,hx,List.mem_map.mpr ⟨xs,ih hxs ht,by rw [ofNat_word]⟩⟩

private theorem mapEval_member (op : UInt8) {ts : List (List UInt256)} {ys : List UInt256}
    {xs : List UInt256} {y : UInt256} (member : xs ∈ ts) (ev : Word.eval op xs = some y)
    (h : ts.mapM (Word.eval op) = some ys) : y ∈ ys := by
  induction ts generalizing ys with
  | nil => simp at member
  | cons t ts ih =>
    cases ht : Word.eval op t <;> cases hts : ts.mapM (Word.eval op) <;>
      simp_all [List.mapM_cons,Option.pure_def,Option.bind_eq_bind]
    subst ys
    rcases member with rfl | old
    · simp_all
    · exact List.mem_cons_of_mem _ (ih old)

def finiteTransfer (op : UInt8) (args : List Words) : Option Words := do
  let tuples ← enumerate args
  let ys ← tuples.mapM (Word.eval op)
  return bounded (ys.map UInt256.toNat)

theorem finiteTransfer_sound {op : UInt8} {args : List Words} {xs : List UInt256} {y : UInt256}
    {w : Words} (input : supports args xs) (ev : Word.eval op xs = some y)
    (result : finiteTransfer op args = some w) : w.contains y.toNat := by
  cases ht : enumerate args with
  | none => simp [finiteTransfer,ht] at result
  | some tuples =>
    cases hy : tuples.mapM (Word.eval op) with
    | none => simp [finiteTransfer,ht,hy] at result
    | some ys =>
      simp [finiteTransfer,ht,hy] at result
      subst w
      exact bounded_sound (List.mem_map.mpr ⟨y,mapEval_member op (enumerate_sound input ht) ev hy,rfl⟩)

/-- Bounds handle comparisons, masks, BYTE and zero tests even when no finite
    inputs are known. Arithmetic with unknown wrap retains the full word range. -/
def transfer (op : UInt8) (args : List Words) : Words := Id.run do
  if let some w := finiteTransfer op args then return w
  match args with
  | [a] =>
    if op == 0x15 then
      if !a.mayZero then return one 0
      if !a.mayNonzero then return one 1
      return .finite [0,1]
    if op == 0x1e then return .interval 0 256
  | [a,b] =>
    let (al,ah) := a.bounds
    let (bl,bh) := b.bounds
    match op with
    | 0x10 => if ah < bl then return one 1 else if bh ≤ al then return one 0 else return .finite [0,1]
    | 0x11 => if bh < al then return one 1 else if ah ≤ bl then return one 0 else return .finite [0,1]
    | 0x12 | 0x13 => return .finite [0,1]
    | 0x14 => if ah < bl || bh < al then return one 0 else return .finite [0,1]
    | 0x16 | 0x17 | 0x18 =>
      let (az,ao) := knownBits a
      let (bz,bo) := knownBits b
      let w := if op == 0x16 then mask (az ||| bz) (ao &&& bo)
        else if op == 0x17 then mask (az &&& bz) (ao ||| bo)
        else mask ((az &&& bz) ||| (ao &&& bo)) ((ao &&& bz) ||| (az &&& bo))
      if w != .any then return w
      if op == 0x16 then return .interval 0 (min ah bh)
    | 0x02 =>
      if let some k := a.exactly <|> b.exactly then
        if k == 0 then return one 0
        let (m,r) := if a.exactly.isSome then congruence b else congruence a
        return stride (m*k) (r*k)
    | 0x1b =>
      if let some shift := a.exactly then
        if shift ≥ 256 then return one 0
        let (m,r) := congruence b
        return stride (m <<< shift) (r <<< shift)
    | 0x1a => return .interval 0 255
    | 0x1c => if let some shift := a.exactly then return .interval (bl >>> (min shift 256)) (bh >>> (min shift 256))
    | 0x01 | 0x03 =>
      let (am,ar) := congruence a
      let (bm,br) := congruence b
      let congr := stride (Nat.gcd am bm) (if op == 0x01 then ar+br else UInt256.size+ar-br)
      if congr != .any then return congr
      if op == 0x01 && ah+bh < UInt256.size then return .interval (al+bl) (ah+bh)
      if op == 0x03 && bh ≤ al then return .interval (al-bh) (ah-bl)
    | _ => pure ()
  | _ => pure ()
  return .any

end Words
end Decompiler.Graph
