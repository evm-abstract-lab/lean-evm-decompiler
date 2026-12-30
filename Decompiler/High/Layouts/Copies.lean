import EvmLang.High
import EvmLang.Values
import Decompiler.Reading.Resources

/-!
Array evidence on the input layout tree. Keep each copy local to the
known bytes and distinguish writes to the active region from writes in
later allocations. Arithmetic lemmas below are conditional on the
recorded origins and bounds. No buffer edit changes the executable IR.
-/
namespace Decompiler.High.Layouts.Copies

/-- A scalar read needs a live copy at the same pointer and displacement.
    Different local names alone never prove disjointness. -/
structure CopyOrigin where
  pointer : Nat
  offset : Nat
  word : Nat
  stride : Nat
  deriving DecidableEq

/-- Keep only witnesses already available at the fork and unchanged
    on both paths. This operation cannot export a branch-local name. -/
private def common (before after : Option CopyOrigin) : Option CopyOrigin :=
  if before = after then before else none

private theorem common_iff {before after : Option CopyOrigin} {c : CopyOrigin} :
    common before after = some c ↔ before = some c ∧ after = some c := by
  unfold common
  split
  · subst after; simp
  · rename_i different
    exact iff_of_false (by simp) (fun h => different (h.1.trans h.2.symm))

/-- A cursor read identifies an address. Freshness needs separate evidence.
    Advance the cursor only by the byte extent of a checked length.
    A second allocation may use a completely different length. -/
structure Allocation where
  origin : CopyOrigin
  earlier : List CopyOrigin := []
  generation : Nat := 1
  header : Bool := false
  borrowed : Bool := false
  later : Option Nat := none
  pending : Option (Nat × Bool) := none
  block : Option Nat := none
  -- Distance between the reserved end and the next allocation.
  -- A merged control path need not have a single known displacement.
  gap : Option Nat := some 0
  -- An unchecked reservation cannot justify a subsequent cursor read
  -- until this very payload has been copied and charged.
  waiting : Bool := false
  deriving BEq

inductive Arena where
  | lost
  | initial
  | sampled (pointer : Nat)
  | advanced (state : Allocation)
  deriving BEq, Inhabited

private def allowed (capped : List Nat) (word generation : Nat) : Bool :=
  capped.contains word && generation < 1024

private def ceiling (generation : Nat) := 2^64 + generation * (32 + 32 * 2^64)

/-- Arithmetic behind an accepted advancement. A successful guard
    supplies each word bound. Keep the invariant for the next cursor
    and leave room for any permitted displacement past the payload. -/
private theorem allowed_end {capped word generation base} (lengths : Nat → Nat)
    (ok : allowed capped word generation = true)
    (bounds : ∀ i ∈ capped, lengths i ≤ 2^64)
    (room : base ≤ ceiling generation) :
    let finish := (base + 32 + 32 * lengths word) % EvmSemantics.UInt256.size
    finish = base + 32 + 32 * lengths word ∧ finish ≤ ceiling (generation+1) ∧
    finish + 2^64 + 32 * 2^64 < EvmSemantics.UInt256.size := by
  simp only [allowed,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at ok
  have bound := bounds word ok.1
  have next := ok.2
  unfold ceiling at *
  dsimp only [EvmSemantics.UInt256.size]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

open EvmSemantics EVM in
/-- A continuing CALLDATACOPY bounds the number of bytes actually
    copied, including sizes computed by modular multiplication. No
    upper bound on the unscaled calldata word is needed or inferred. -/
theorem paid_copy_size (entry : Invocation) (source : ByteArray)
    {before after : State} {dst src size : UInt256} {rest : List UInt256}
    (reachable : Steps (entry.start source) before)
    (bounded : EvmLang.High.EntryGas.evm64.admits entry.gas = true)
    (running : before.halt = .Running)
    (operation : before.decodedOp = some .CALLDATACOPY)
    (stack : before.stack = dst :: src :: size :: rest)
    (step : Step before after) (success : after.halt = .Running) :
    size.toNat < Reading.Resources.memoryLimit := by
  by_cases empty : size.toNat = 0
  · rw [empty]; decide
  have enough : before.canExpandMemory dst.toNat size.toNat := by
    cases step with
    | running active ordinary machine =>
      cases machine <;> simp_all [State.canExpandMemory,Gas.calldatacopyTotal]
      omega
    | precompileSuccess => simp_all
    | precompileOog => simp_all
    | returning returning => cases returning <;> simp_all
  have extent := Reading.Resources.affordableAccess_extent entry source before _ _ reachable
    ((EvmLang.High.EntryGas.evm64_admits _).mp bounded) (Nat.pos_of_ne_zero empty) enough
  omega

/-- In a word array the end calculation need only fit for the
    effective copy size. The original length may exceed 64 bits. -/
private theorem paid_word_end {v : EvmSemantics.UInt256} {base generation : Nat}
    (amount : (32*v.toNat) % EvmSemantics.UInt256.size < Reading.Resources.memoryLimit)
    (steps : generation < 1024) (room : base ≤ ceiling generation) :
    let dst := (base+32+32*v.toNat) % EvmSemantics.UInt256.size
    dst = base + 32 + (32*v.toNat) % EvmSemantics.UInt256.size ∧
    dst ≤ ceiling (generation+1) := by
  unfold ceiling at *
  unfold Reading.Resources.memoryLimit EvmSemantics.UInt256.size at amount
  dsimp only [EvmSemantics.UInt256.size]
  rw [← Nat.add_mod_mod (base+32),Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,by omega⟩

/-- A fixed increment fits the same budget as a guarded array. -/
private theorem fixed_end {base n generation : Nat} (amount : n ≤ 2^64) (steps : generation < 1024)
    (room : base ≤ ceiling generation) :
    let dst := (base+n) % EvmSemantics.UInt256.size
    base ≤ dst ∧ dst ≤ ceiling (generation+1) := by
  unfold ceiling at *
  dsimp only [EvmSemantics.UInt256.size]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- A checked byte count can use the actual language operation
    for a length word followed by a right-padded byte array. -/
private theorem padded_end {v : EvmSemantics.UInt256} {base generation : Nat}
    (amount : v.toNat ≤ 2^64) (steps : generation < 1024)
    (room : base ≤ ceiling generation) :
    let dst := (base+(EvmLang.High.dynamicByteSize v).toNat) % EvmSemantics.UInt256.size
    base+32+v.toNat ≤ dst ∧ dst ≤ ceiling (generation+1) := by
  have eq : (EvmLang.High.dynamicByteSize v).toNat =
      (32 + (((31+v.toNat) % 2^256 / 32) * 32) % 2^256) % 2^256 := rfl
  unfold ceiling at *
  dsimp only [EvmSemantics.UInt256.size]
  rw [eq]
  omega

/-- A word immediately after a word-aligned payload cannot touch it.
    If the end calculation wraps, the entire marker precedes the start.
    This also covers unbounded lengths and a zero-byte copy. -/
private theorem disjoint_end (base count : Nat) (fits : base < EvmSemantics.UInt256.size) :
    let n := (count * 32) % EvmSemantics.UInt256.size
    let dst := (base + n) % EvmSemantics.UInt256.size
    base + n ≤ dst ∨ dst + 32 ≤ base := by
  let n := (count * 32) % EvmSemantics.UInt256.size
  have bound : n < EvmSemantics.UInt256.size := Nat.mod_lt _ (by decide)
  have aligned : n % 32 = 0 := by
    unfold n
    rw [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ EvmSemantics.UInt256.size),Nat.mul_mod_left]
  dsimp only
  change base + n ≤ (base+n)%_ ∨ (base+n)%_ + 32 ≤ base
  by_cases wraps : EvmSemantics.UInt256.size ≤ base + n
  · right
    rw [Nat.mod_eq_sub_mod wraps,Nat.mod_eq_of_lt (by omega)]
    unfold EvmSemantics.UInt256.size at *
    omega
  · left
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.le_refl _

/-- The position and size of each operation have already been
    identified in the checked buffer expression. Only a complete
    stored word can be a length header or publish a new cursor. -/
inductive Stored where
  | cursor (pointer word stride : Nat)
  | fixed (pointer bytes : Nat)
  | header (word : Nat) (borrowed : Bool)
  | other
  deriving BEq

inductive Edit where
  | reserve (pointer word stride : Nat)
  | fixed (pointer bytes : Nat)
  | constant (pointer offset : Nat) (header : Option (Nat × Bool))
  | scaled (pointer offset word stride : Nat) (oneWord : Bool)
  | payload (pointer offset word stride : Nat)
  | scratch
  | unknown
  deriving BEq

structure Inventory where
  copy : Option CopyOrigin := none
  arena : Arena := .lost
  capped : List Nat := []
  checkCharges : Bool := false

namespace Inventory

def clear (s : Inventory) : Inventory :=
  if s.arena == .lost && s.copy.isNone then s else {s with arena := .lost, copy := none}

def cap (s : Inventory) (i : Nat) : Inventory :=
  if s.capped.contains i then s else {s with capped := i :: s.capped}

def positioned (s : Inventory) : Bool :=
  match s.arena with
  | .lost => false
  | .advanced a => !a.waiting
  | _ => true

private def original : Arena → Bool
  | .initial | .sampled _ => true
  | _ => false

/-- Keep only allocations shared at entry and both exits. If the
    branches disagree on a later cursor name, discard that name. -/
private def commonArena (s a b : Arena) : Arena := Id.run do
  if a == s && b == s then return s
  if original s && original a && original b then return .initial
  let (.advanced o,.advanced l,.advanced r) := (s,a,b) | return .lost
  if o.waiting || l.waiting || r.waiting then return .lost
  if o.origin != l.origin || o.origin != r.origin ||
      o.earlier != l.earlier || o.earlier != r.earlier then return .lost
  return .advanced {
    origin := o.origin, earlier := o.earlier,
    header := o.header && l.header && r.header,
    borrowed := o.borrowed && l.borrowed && r.borrowed,
    gap := if l.gap == r.gap then l.gap else none,
    generation := max o.generation (max l.generation r.generation)}

def join (s left right : Inventory) : Inventory :=
  {s with copy := common s.copy (common left.copy right.copy)
          arena := commonArena s.arena left.arena right.arena}

theorem join_copy {s a b : Inventory} {c : CopyOrigin} :
    (join s a b).copy = some c ↔ s.copy = some c ∧ a.copy = some c ∧ b.copy = some c := by
  simp only [join,common_iff]

def current (s : Inventory) : Option Nat :=
  match s.arena with
  | .sampled id => some id
  | .advanced a => if a.waiting then none else a.later
  | _ => none

def sample (s : Inventory) (id : Nat) : Inventory :=
  let arena := match s.arena with
    | .initial | .sampled _ => Arena.sampled id
    | .advanced a => if a.waiting then .lost else .advanced {a with later := some id,pending := none}
    | _ => .lost
  {s with arena}

private def advanced (s : Inventory) (a : Allocation) := {s with arena := .advanced a}

/-- The next cursor must be based on a new read of the previous
    cursor. Publish an older copy only after matching its header. -/
private def advance (s : Inventory) (id i stride : Nat) : Inventory :=
  match s.arena with
  | .sampled base =>
    let known := allowed s.capped i 0
    if id == base && (known || s.checkCharges) then
      advanced {s with copy := none} {origin := ⟨id,32,i,stride⟩,waiting := !known}
    else s.clear
  | .advanced a =>
    let known := allowed s.capped i a.generation
    if !a.waiting && a.later == some id && (known || (s.checkCharges && a.generation < 1024)) then
      let earlier := if a.header && s.copy == some a.origin then a.origin :: a.earlier else a.earlier
      advanced {s with copy := none} {
        origin := ⟨id,32,i,stride⟩, earlier, generation := a.generation + 1, waiting := !known,
        header := a.pending.any (·.1 == i), borrowed := a.pending == some (i,true)}
    else s.clear
  | _ => s.clear

/-- The address of a marker uses the payload length, whereas the start
    of the next object also includes the length word, optional padding
    and intervening fixed allocations. An output window with unknown
    size can only be kept when it begins after that next header. -/
def missesHeader (gap : Option Nat) (off stride : Nat) (oneWord : Bool) : Bool :=
  gap.any fun n => (oneWord && off ≤ n) ||
    64 + n + (if stride == 32 then 0 else 31) ≤ off

/-- Conditional separation of the actual half-open byte intervals.
    The caller supplies the effective payload length, the bound on
    padding and the no-wrap facts for both word addresses. -/
theorem missesHeader_disjoint {gap off stride oneWord width base payload padding}
    (safe : missesHeader (some gap) off stride oneWord = true)
    (size : oneWord = true → width = 32)
    (pad : padding ≤ if stride == 32 then 0 else 31)
    (left : base + payload + off < EvmSemantics.UInt256.size)
    (right : base + 32 + payload + padding + gap < EvmSemantics.UInt256.size) :
    let write := (base + payload + off) % EvmSemantics.UInt256.size
    let header := (base + 32 + payload + padding + gap) % EvmSemantics.UInt256.size
    write + width ≤ header ∨ header + 32 ≤ write := by
  simp only [missesHeader,Option.any,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at safe
  dsimp only
  rw [Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right]
  rcases safe with ⟨word,h⟩ | past
  · have := size word
    omega
  · omega

/-- Starts in the next extent cannot hit an earlier payload.
    Headers may appear before or after publishing the cursor. -/
def apply (s : Inventory) (e : Edit) (charged := false) : Inventory :=
  match e with
  | .reserve id i stride => s.advance id i stride
  | .fixed id n => Id.run do
    let .advanced a := s.arena | return s.clear
    if a.later != some id || n > 2^64 || a.generation ≥ 1024 then return s.clear
    return s.advanced {a with
      generation := a.generation+1,block := some id,
      gap := a.gap.map (· + n),later := none,pending := none}
  | .scratch => if s.copy.isNone || s.positioned then s else s.clear
  | .unknown => s.clear
  | .payload id off i k =>
    let origin : CopyOrigin := ⟨id,off,i,k⟩
    let arena := match s.arena with
      | .advanced a =>
        if a.origin == origin && a.header && (!a.waiting || (s.checkCharges && charged)) then
          .advanced {a with waiting := false}
        else .lost
      | _ => Arena.lost
    {s with copy := some origin, arena}
  | .constant id off data => Id.run do
    if off > 2^64 then return s.clear
    if s.arena == .sampled id && s.copy.isNone then return s
    let .advanced a := s.arena | return s.clear
    let header := if off == 0 then data else none
    if a.later == some id then
      return if off ≥ 32 then s else s.advanced {a with pending := header}
    if a.block == some id then return s.advanced {a with pending := none}
    if id != a.origin.pointer then return s.clear
    if header.any (·.1 == a.origin.word) then
      return s.advanced {a with header := true,borrowed := header == some (a.origin.word,true)}
    let keep := off ≥ 32 && a.header
    return advanced {s with copy := none} {a with header := keep,pending := none}
  | .scaled id off i k oneWord => Id.run do
    if k != 1 && k != 32 then return s.clear
    if s.arena == .lost && k == 32 && oneWord && s.copy == some ⟨id,off,i,32⟩ then return s
    let .advanced a := s.arena | return s.clear
    let covered := !a.waiting && a.origin.word == i && a.origin.stride == k
    if off > 2^64 || !(s.capped.contains i || covered) then return s.clear
    if a.later == some id then
      return if off ≥ 32 then s else s.advanced {a with pending := none}
    if a.block == some id then return s.advanced {a with pending := none}
    if id != a.origin.pointer then return s.clear
    -- The end marker may touch the next header, but no element.
    if a.origin.stride == k && i == a.origin.word && off ≥ 32 then
      return if a.pending.isNone || missesHeader a.gap off k oneWord then s
        else s.advanced {a with pending := none}
    return advanced {s with copy := none} {a with header := off ≥ 32 && a.header,pending := none}

theorem pending_sample {s : Inventory} {a : Allocation}
    (atCursor : s.arena = .advanced a) (pending : a.waiting = true) (id : Nat) :
    s.current = none ∧ (s.sample id).arena = .lost := by
  simp [current,sample,atCursor,pending]

theorem pending_commit {s : Inventory} {a : Allocation}
    (atCursor : s.arena = .advanced a) (pending : a.waiting = true)
    {id off i k charged next} (ok : (s.apply (.payload id off i k) charged).arena = .advanced next) :
    s.checkCharges = true ∧ charged = true ∧ a.origin = ⟨id,off,i,k⟩ ∧ a.header = true := by
  simp only [apply,atCursor,pending,Bool.not_true,Bool.false_or] at ok
  split at ok
  · rename_i accepted
    simp only [Bool.and_eq_true,beq_iff_eq] at accepted
    exact ⟨accepted.2.1,accepted.2.2,accepted.1.1,accepted.1.2⟩
  · contradiction

def copiedWord (s : Inventory) (id off k : Nat) : Option Nat :=
  let atRead := fun o : CopyOrigin => id == o.pointer && off == o.offset && k == o.stride
  match s.copy with
  | some c => if atRead c then some c.word else older
  | none => older
where
  older :=
    match s.arena with
    | .advanced a =>
      (a.earlier.find? fun o => id == o.pointer && off == o.offset && k == o.stride).map (·.word)
    | _ => none

def header (s : Inventory) (id : Nat) : Option (Nat × Bool) := do
  let .advanced a := s.arena | none
  if id == a.origin.pointer && a.header then return (a.origin.word,a.borrowed)
  return ((← a.earlier.find? (·.pointer == id)).word,false)

/-- Only a fixed load at the object base can import its length.
    Zero displacement in an indexed address still has a variable term. -/
def readHeader (s : Inventory) (id off stride : Nat) (indexed : Bool) : Option (Nat × Bool) :=
  if !indexed && off == 0 && stride == 32 then s.header id else none

theorem readHeader_iff {s : Inventory} {id off stride indexed v} :
    s.readHeader id off stride indexed = some v ↔
      indexed = false ∧ off = 0 ∧ stride = 32 ∧ s.header id = some v := by
  simp [readHeader,and_assoc]

/-- A loop may have used the current cursor as scratch memory.
    Invalidate an incomplete next header even when all earlier
    allocations and the cursor word itself are still intact. -/
def afterLoop (s : Inventory) : Inventory :=
  match s.arena with
  | .advanced a => s.advanced {a with pending := none}
  | _ => s

def hasCopies (s : Inventory) : Bool :=
  s.copy.isSome || match s.arena with
    | .advanced a => !a.earlier.isEmpty
    | _ => false

theorem unknown_clears (s : Inventory) (id off k : Nat) :
    (s.apply .unknown).copiedWord id off k = none := by
  simp only [apply,clear]
  split
  · rename_i h
    cases s with
    | mk copy arena capped checkCharges =>
      cases arena <;> cases copy <;> first | rfl | contradiction
  · rfl

end Inventory
end Decompiler.High.Layouts.Copies
