import Decompiler.Graph.State
import Decompiler.SSA

namespace Decompiler.Graph

variable {α β : Type}

/-- Distinct symbolic bases may alias. Displacements are EVM word arithmetic. -/
inductive Address (α : Type) where
  | literal (n : Nat)
  | variable (v : α)
  | environment (opcode : UInt8)
  | calldata (offset : Nat)
  | offset (base : Address α) (delta : Nat)
  deriving BEq, DecidableEq, Repr

private abbrev modulus := EvmSemantics.UInt256.size

private def Address.shift (a : Address α) (n : Nat) : Address α :=
  if n % modulus == 0 then a else .offset a (n % modulus)

def Address.add (a : Address α) (d : Nat) : Address α :=
  match a with
  | .literal n => .literal ((n+d) % modulus)
  | .offset base n => base.shift (n+d)
  | base => base.shift d

def Address.mapM (f : α → Option β) : Address α → Option (Address β)
  | .literal n => some (.literal n)
  | .variable v => (f v).map Address.variable
  | .environment o => some (.environment o)
  | .calldata n => some (.calldata n)
  | .offset a d => (a.mapM f).map (·.add d)

private def Address.parts : Address α → Option (Address α) × Nat
  | .literal n => (none,n % modulus)
  | .offset a n => let (base,d) := a.parts; (base,(d+n) % modulus)
  | atom => (some atom,0)

private theorem Address.offset_lt (a : Address α) : a.parts.2 < modulus := by
  cases a <;> first | exact Nat.mod_lt _ (by decide) | exact (by decide : 0 < modulus)

def Address.eval (a : Address α) (env : Address α → Nat) : Nat :=
  ((a.parts.1.map env).getD 0 + a.parts.2) % modulus

private theorem Address.eval_offset (a : Address α) (d : Nat) (env : Address α → Nat) :
    (Address.offset a d).eval env = (a.eval env + d) % modulus := by
  simp [eval, parts, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem Address.eval_shift (a : Address α) (d : Nat) (env : Address α → Nat) :
    (a.shift d).eval env = (a.eval env + d) % modulus := by
  unfold shift
  split
  · rename_i zero
    have z : d % modulus = 0 := by simpa using zero
    rw [← Nat.add_mod_mod, z, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm
  · rw [eval_offset, Nat.add_mod_mod]

theorem Address.eval_add (a : Address α) (d : Nat) (env : Address α → Nat) :
    (a.add d).eval env = (a.eval env + d) % modulus := by
  cases a with
  | literal n => simp [add, eval, parts, Nat.mod_add_mod]
  | offset base n => simp [add, eval_shift, eval_offset, Nat.mod_add_mod, Nat.add_assoc]
  | _ => exact eval_shift _ _ _

/-- Even if adding the base wraps, the two windows are separated in both
    directions around the 256-bit address circle. -/
def Address.disjoint [DecidableEq α] (a : Address α) (width : Nat) (b : Address α) (size : Nat) : Bool :=
  let (p,x) := a.parts
  let (q,y) := b.parts
  let gap := (modulus + y - x) % modulus
  decide (p = q ∧ width ≤ gap ∧ size ≤ modulus - gap)

theorem Address.disjoint_sound [DecidableEq α] {a b : Address α} {width size : Nat}
    (ok : a.disjoint width b size = true) (env : Address α → Nat) :
    a.eval env + width ≤ b.eval env ∨ b.eval env + size ≤ a.eval env := by
  obtain ⟨same,forward,back⟩ := of_decide_eq_true ok
  unfold eval
  rw [same]
  have lo := a.offset_lt
  have hi := b.offset_lt
  simp only [modulus, EvmSemantics.UInt256.size] at *
  omega

structure Aliases (α : Type) where
  memory : List (Address α × Words) := []
  storage : Option (Address α × Words) := none
  transient : Option (Address α × Words) := none
  deriving BEq, Inhabited

def Aliases.translate (a : Aliases α) (f : Address α → Option (Address β)) : Aliases β :=
  let change (v : Option (Address α × Words)) := v.bind (fun (k,w) => (f k).map (·,w))
  ⟨a.memory.filterMap (fun (k,w) => (f k).map (·,w)),change a.storage,change a.transient⟩

def Aliases.merge [BEq α] (a b : Aliases α) : Aliases α :=
  let merge (x y : Option (Address α × Words)) := do
    let (k,w) ← x
    let (l,v) ← y
    guard (k == l)
    return (k,if w == v then w else w.join v)
  ⟨joinCells a.memory b.memory,merge a.storage b.storage,merge a.transient b.transient⟩

def Aliases.read [BEq α] (a : Aliases α) (op : UInt8) (key : Address α) : Words :=
  if op == 0x51 then (a.memory.lookup key).getD .any else
  let cell := match op with
    | 0x54 => a.storage | 0x5c => a.transient | _ => none
  (cell.filter (fun (k,_) => k == key)).map (·.2) |>.getD .any

/-- Keep only words known to survive the destination write. -/
def Aliases.outside [DecidableEq α] (a : Aliases α) (dst : Option (Address α))
    (size : Option Nat) : List (Address α × Words) :=
  match size, dst with
  | some 0, _ => a.memory
  | some n, some k => a.memory.filter (fun (old,_) => old.disjoint 32 k n)
  | _, _ => []

/-- Every byte of a retained symbolic word survives the actual write, for
    every choice of base addresses and every initial memory. -/
theorem Aliases.outside_write_sound [DecidableEq α] (a : Aliases α) (env : Address α → Nat)
    (mem data : ByteArray) {dst k : Address α} {v : Words} {i : Nat}
    (kept : (k,v) ∈ a.outside (some dst) (some data.size)) (inside : i < 32) :
    (EvmSemantics.MachineState.writeBytes mem data (dst.eval env))[k.eval env+i]?.getD 0 =
      mem[k.eval env+i]?.getD 0 := by
  rw [EvmSemantics.MachineState.writeBytes_getElem?_getD, ite_eq_right]
  cases sz : data.size with
  | zero => omega
  | succ n =>
    simp [outside, sz] at kept
    have disjoint := Address.disjoint_sound kept.2 env
    omega

def Aliases.write [DecidableEq α] (a : Aliases α) (op : UInt8) (addr : Nat → Option (Address α))
    (args : List Words) : Aliases α := Id.run do
  let size (i : Nat) := args[i]?.bind Words.exactly
  if let some i := callOutputIndex? op then
    let memory := a.outside (addr i) (size (i+1))
    return if op == 0xfa then {a with memory} else {memory}
  let cell := (addr 0).bind fun k => args[1]?.map (k,·)
  match op with
  | 0x52 =>
    let other := a.outside (addr 0) (some 32)
    let memory := match cell with
      | some (k,v) => if v == .any then other else ((k,v) :: other).take 16
      | none => other
    return {a with memory}
  | 0x53 => return {a with memory := a.outside (addr 0) (some 1)}
  | 0x37 | 0x39 | 0x3e | 0x5e => return {a with memory := a.outside (addr 0) (size 2)}
  | 0x3c => return {a with memory := a.outside (addr 1) (size 3)}
  | 0x55 => return {a with storage := cell}
  | 0x5d => return {a with transient := cell}
  | 0xf0 | 0xf5 => return {a with storage := none, transient := none}
  | _ => return a

end Decompiler.Graph
