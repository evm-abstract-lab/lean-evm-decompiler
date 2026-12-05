import Decompiler.Word
import EvmSemantics.Crypto.Keccak256
import Decompiler.Bytecode

namespace Decompiler.Graph

/-- Bounded sparse facts. Missing keys denote arbitrary values. -/
abbrev Cells := List (Nat × Words)

private def put (m : Cells) (key : Nat) (v : Words) : Cells :=
  let tail := m.filter (·.1 != key)
  if v == .any || tail.length ≥ 128 then tail else (key,v) :: tail

private def joinCells (a b : Cells) : Cells :=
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

def Heap.merge (a b : Heap) : Heap :=
  ⟨joinCells a.words b.words, a.bytes.filter (fun (k,v) => b.bytes.lookup k == some v),
   joinCells a.storage b.storage, joinCells a.transient b.transient,
   a.zeroFrom.bind (fun x => b.zeroFrom.map (max x))⟩

private def Heap.forgetMemory (h : Heap) : Heap := {h with words := [], bytes := [], zeroFrom := none}

private def Heap.erase (h : Heap) (addr size : Nat) : Heap :=
  if size == 0 then h else
  {h with words := h.words.filter (fun (k,_) => k+32 ≤ addr || k ≥ addr+size)
          bytes := h.bytes.filter (fun (k,_) => k < addr || k ≥ addr+size)
          zeroFrom := h.zeroFrom.map (max (addr+size))}

private def Heap.writeBytes (h : Heap) (addr : Nat) (data : List (Option UInt8)) : Heap :=
  let h := h.erase addr data.length
  let bs := data.zipIdx.filterMap fun (v,i) => v.map (addr+i, ·)
  {h with bytes := (bs ++ h.bytes).take 256}

private def Heap.byteAt (h : Heap) (n : Nat) : Option UInt8 :=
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
  | 0xf1 | 0xf2 | 0xf4 => return {}
  | 0xfa => return h.forgetMemory
  | 0xf0 | 0xf5 => return {h with storage := [], transient := []}
  | _ => return h

end Decompiler.Graph
