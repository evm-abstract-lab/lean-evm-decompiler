import Decompiler.Word
import EvmSemantics.Crypto.Keccak256
import EvmSemantics.EVM.State
import Decompiler.Bytecode

namespace Decompiler.Graph

/-- Bounded sparse facts. Missing keys denote arbitrary values. -/
abbrev Cells := List (Nat × Words)

private def put (m : Cells) (key : Nat) (v : Words) : Cells :=
  let tail := m.filter (·.1 != key)
  if v == .any || tail.length ≥ 128 then tail else (key,v) :: tail

def joinCells {κ : Type} [BEq κ] (a b : List (κ × Words)) : List (κ × Words) :=
  a.filterMap fun (k,v) => do
    let w ← b.lookup k
    let result := if v == w then v else v.join w
    guard (result != .any)
    return (k,result)

structure Heap where
  words : Cells := []
  bytes : List (Nat × UInt8) := []
  storage : Cells := []
  transient : Cells := []
  zeroFrom : Option Nat := none
  deriving BEq, Inhabited

private def Heap.forgetMemory (h : Heap) : Heap := {h with words := [], bytes := [], zeroFrom := none}

/-- A write touches no bytes of the tracked range if it is empty or either range ends before the other. -/
def outsideWindow (k width addr size : Nat) : Bool :=
  size == 0 || k+width ≤ addr || addr+size ≤ k

private def Heap.erase (h : Heap) (addr size : Nat) : Heap :=
  if size == 0 then h else
  {h with words := h.words.filter (fun (k,_) => outsideWindow k 32 addr size)
          bytes := h.bytes.filter (fun (k,_) => outsideWindow k 1 addr size)
          zeroFrom := h.zeroFrom.map (max (addr+size))}

private def Heap.writeBytes (h : Heap) (addr : Nat) (data : List (Option UInt8)) : Heap :=
  let h := h.erase addr data.length
  let bs := data.zipIdx.filterMap fun (v,i) => v.map (addr+i, ·)
  {h with bytes := (bs ++ h.bytes).take 256}

def Heap.byteAt (h : Heap) (n : Nat) : Option UInt8 :=
  h.bytes.lookup n <|> (if h.zeroFrom.any (· ≤ n) then some 0 else none)

def Heap.slice? (h : Heap) (addr len : Nat) : Option (List UInt8) := do
  guard (len ≤ 256)
  (List.range len).mapM fun i => h.byteAt (addr+i)

def Heap.loadWord (h : Heap) (addr : Nat) : Words :=
  match h.words.lookup addr with
  | some v => v
  | none =>
    match (List.range 32).mapM (fun i => h.byteAt (addr+i)) with
    | some bs => Words.one (readBE bs)
    | none => .any

/-- Try shared keys first so a one-sided fact cannot evict an existing shared fact at the limit. -/
private def mergeMemoryCells {α : Type} (limit : Nat) (a b : List (Nat × α))
    (atKey : Nat → Option α) : List (Nat × α) :=
  let (shared, left) := a.partition (fun (k,_) => (b.lookup k).isSome)
  let right := b.filter (fun (k,_) => (a.lookup k).isNone)
  ((shared ++ left ++ right).filterMap fun (k,_) => (atKey k).map (k, ·)).take limit

private def mergeWord (a b : Words) : Words :=
  if a = b ∨ (b = .one 0 ∧ a.accepts 0) then a
  else if a = .one 0 ∧ b.accepts 0 then b
  else a.join b

private def mergedWordAt (a b : Heap) (k : Nat) : Option Words :=
  (some (mergeWord (a.loadWord k) (b.loadWord k))).filter (· != .any)

private def mergedByteAt (a b : Heap) (k : Nat) : Option UInt8 :=
  (a.byteAt k).filter (fun x => b.byteAt k == some x)

def Heap.merge (a b : Heap) : Heap :=
  ⟨mergeMemoryCells 128 a.words b.words (mergedWordAt a b),
   mergeMemoryCells 256 a.bytes b.bytes (mergedByteAt a b),
   joinCells a.storage b.storage, joinCells a.transient b.transient,
   a.zeroFrom.bind (fun x => b.zeroFrom.map (max x))⟩

private theorem retained_at {α : Type} {limit k : Nat} {a b : List (Nat × α)}
    {atKey : Nat → Option α} {x : α} (h : (k,x) ∈ mergeMemoryCells limit a b atKey) :
    atKey k = some x := by
  obtain ⟨⟨j,_⟩, _, hit⟩ := List.mem_filterMap.mp (List.mem_of_mem_take h)
  cases hj : atKey j with
  | none => simp [hj] at hit
  | some v => simp [hj] at hit; obtain ⟨rfl,rfl⟩ := hit; exact hj

/-- Every retained word covers the reads of both incoming heaps, including an implicit zero. -/
theorem Heap.merge_word_sound {a b : Heap} {k n : Nat} {v : Words}
    (kept : (k,v) ∈ (a.merge b).words)
    (incoming : (a.loadWord k).contains n ∨ (b.loadWord k).contains n) : v.contains n := by
  have h := retained_at (atKey := mergedWordAt a b) kept
  obtain rfl := Option.some.inj (Option.eq_some_of_filter_eq_some h)
  generalize a.loadWord k = x, b.loadWord k = y at incoming ⊢
  have zero : (Words.one 0).contains n ↔ n = 0 := by simp [Words.one, Words.contains]
  unfold mergeWord
  split
  · grind [Words.accepts_iff_contains]
  · split
    · grind [Words.accepts_iff_contains]
    · exact Words.join_sound x y n incoming

theorem Heap.merge_byte_sound {a b : Heap} {k : Nat} {x : UInt8}
    (kept : (k,x) ∈ (a.merge b).bytes) : a.byteAt k = some x ∧ b.byteAt k = some x := by
  have h := retained_at (atKey := mergedByteAt a b) kept
  simpa [mergedByteAt] using h

/-- Operand index of the caller's output offset, followed by its size (stack-pop order). -/
def callOutputIndex? : UInt8 → Option Nat
  | 0xf1 | 0xf2 => some 5
  | 0xf4 | 0xfa => some 4
  | _ => none

private def Heap.invalidate (h : Heap) (addr size : Option Nat) : Heap :=
  match size, addr with
  | some 0, _ => h
  | some n, some k => h.erase k n
  | _, _ => h.forgetMemory

/-- The same window test used for words and bytes in `erase` applies to the
    reference machine's copy on return, including empty and short returns. -/
theorem writeReturn_outside (mem out : ByteArray) {k width dst size i : Nat}
    (kept : outsideWindow k width dst size) (inside : i < width) :
    (EvmSemantics.EVM.State.writeReturn mem out dst size)[k+i]?.getD 0 = mem[k+i]?.getD 0 := by
  dsimp only [EvmSemantics.EVM.State.writeReturn]
  split
  · rfl
  · rw [EvmSemantics.MachineState.writeBytes_getElem?_getD, ite_eq_right]
    simp [outsideWindow] at kept
    rw [ByteArray.size_extract]
    omega

def Heap.read (h : Heap) (opc : UInt8) (args : List Words) : Words := Id.run do
  if opc == 0x20 && args[1]?.bind Words.exactly == some 0 then
    return .one (EvmSemantics.keccak256Impl .empty).toNat
  let some addr := args[0]?.bind Words.exactly | return .any
  match opc with
  | 0x20 =>
    let some size := args[1]?.bind Words.exactly | return .any
    if size > 256 then return .any
    let some bs := (List.range size).mapM (fun i => h.byteAt (addr+i)) | return .any
    return .one (EvmSemantics.keccak256Impl ⟨bs.toArray⟩).toNat
  | 0x51 => return h.loadWord addr
  | 0x54 => return (h.storage.lookup addr).getD .any
  | 0x5c => return (h.transient.lookup addr).getD .any
  | _ => return .any

/-- Word/byte overlap, external effects, and incomplete copies invalidate facts.
    An MCOPY reads the entire source from the pre-write snapshot. -/
def Heap.step (h : Heap) (opc : UInt8) (args : List Words) (code : ByteArray) : Heap := Id.run do
  if let some i := callOutputIndex? opc then
    let caller := if opc == 0xfa then h else {h with storage := [], transient := []}
    return caller.invalidate (args[i]?.bind Words.exactly) (args[i+1]?.bind Words.exactly)
  let key := args[0]?.bind Words.exactly
  let v := args[1]?.getD .any
  match opc with
  | 0x52 | 0x53 =>
    let some addr := key | return h.forgetMemory
    let len := if opc == 0x52 then 32 else 1
    let data := (List.range len).map fun i => v.exactly.map (fun n => UInt8.ofNat (n >>> (8*(len-1-i))))
    let h := h.writeBytes addr data
    return if len == 32 then {h with words := put h.words addr v} else h
  | 0x55 => return {h with storage := key.map (fun k => put h.storage k v) |>.getD []}
  | 0x5d => return {h with transient := key.map (fun k => put h.transient k v) |>.getD []}
  | 0x37 | 0x39 | 0x3e | 0x5e =>
    let size := args[2]?.bind Words.exactly
    if size == some 0 then return h
    let some addr := key | return h.forgetMemory
    let some len := size | return h.forgetMemory
    let some src := v.exactly | return h.erase addr len
    if len > 256 then return h.erase addr len
    if opc == 0x39 then return h.writeBytes addr ((List.range len).map fun i => some (code[src+i]?.getD 0))
    if opc == 0x5e then return h.writeBytes addr ((List.range len).map fun i => h.byteAt (src+i))
    return h.erase addr len
  | 0x3c => return h.forgetMemory
  | 0xf0 | 0xf5 => return {h with storage := [], transient := []}
  | _ => return h

end Decompiler.Graph
