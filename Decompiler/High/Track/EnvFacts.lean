import Decompiler.High.Track.EnvNative
import Decompiler.High.Track.RepeatCompare

/-!
Statements can sample the same projection of a message at different
times. A name keeps that fact only while its lexical binding is live
and the intervening operations preserve the execution environment.
-/
namespace Decompiler.High.Track.Decisions
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

inductive Key where
  | word (v : UInt256)
  | field (r : Read) (ok : EnvNative.stable r = true)
  | offset (r : Read) (ok : EnvNative.stable r = true) (delta : Nat)
  deriving DecidableEq

def Key.value (s : State) : Key → UInt256
  | .word v => v
  | .field r _ => r.value s
  | .offset r _ n => .ofNat (n + (r.value s).toNat)

theorem Key.same {s t : State} (env : t.executionEnv = s.executionEnv) (k : Key) :
    k.value t = k.value s := by
  cases k with
  | word => rfl
  | field r ok => exact EnvNative.stable_value env ok
  | offset r ok n => simp only [Key.value,EnvNative.stable_value env ok]

/-- Canonicalize an additive displacement in the word ring. Returning
    to the original field reuses precisely its unshifted key. -/
private def displaced (r : Read) (stable : EnvNative.stable r = true) (n : Nat) : Key :=
  let k := n % UInt256.size
  if k == 0 then .field r stable else .offset r stable k

private theorem displaced_value (s : State) (r : Read) (ok : EnvNative.stable r = true) (n : Nat) :
    (displaced r ok n).value s = .ofNat (n + (r.value s).toNat) := by
  unfold displaced
  dsimp only
  split
  · rename_i hz
    have eq := beq_iff_eq.mp hz
    apply congrArg UInt256.mk
    apply Fin.ext
    change (r.value s).toNat = (n + (r.value s).toNat) % UInt256.size
    rw [← Nat.mod_add_mod,eq, Nat.zero_add,Nat.mod_eq_of_lt (show (r.value s).toNat < UInt256.size from (r.value s).val.isLt)]
  · apply congrArg UInt256.mk
    apply Fin.ext
    exact Nat.mod_add_mod _ _ _

def Key.addOffset (k : Key) (d : Nat) : Key :=
  match k with
  | .word v => .word (.ofNat (d + v.toNat))
  | .field r ok => displaced r ok d
  | .offset r ok n => displaced r ok (d+n)

/-- Numeric projections can cross intervening operations only when
    the underlying execution environment is preserved. This equality
    holds on both sides of every wraparound. -/
theorem Key.addOffset_value (s : State) (k : Key) (d : Nat) :
    (k.addOffset d).value s = .ofNat (d + (k.value s).toNat) := by
  cases k with
  | word => rfl
  | field => exact displaced_value _ _ _ _
  | offset r ok n =>
    rw [Key.addOffset,displaced_value]
    apply congrArg UInt256.mk
    apply Fin.ext
    change ((d+n)+(r.value s).toNat)%UInt256.size =
      (d + (n + (r.value s).toNat)%UInt256.size)%UInt256.size
    rw [Nat.add_mod_mod,Nat.add_assoc]

abbrev Names := List (Nat × Key)

def Holds (q : Names) (s : State) (x : Locals) : Prop :=
  ∀ n k, (n,k) ∈ q → x.lookup n = some (.uint (k.value s))

def Match (s : State) (k : Option Key) (v : Scalar) : Prop :=
  ∀ a, k = some a → v = .uint (a.value s)

theorem Holds.keep {q s t x} (h : Holds q s x) (env : t.executionEnv = s.executionEnv) :
    Holds q t x := by
  intro n k mem
  rw [Key.same env]
  exact h _ _ mem

/-- An unknown definition still shadows the earlier name. Keep a small
    set of recent values to bound the work per operand. -/
def push (q : Names) (n : Nat) (out : Option Key) : Names :=
  let rest := (q.filter (fun p => p.1 != n)).take 12
  match out with
  | some k => (n,k)::rest
  | none => rest

theorem Holds.add {q s x v out} (h : Holds q s x) (n : Nat) (hit : Match s out v) :
    Holds (push q n out) s ((n,v)::x) := by
  intro i k mem
  have retained (kept : (i,k) ∈ (q.filter (fun p => p.1 != n)).take 12) :
      ((n,v)::x).lookup i = some (.uint (k.value s)) := by
    obtain ⟨prior,ne⟩ := List.mem_filter.mp (List.mem_of_mem_take kept)
    have diff : i ≠ n := by simpa using ne
    have no : (i == n) = false := beq_eq_false_iff_ne.mpr diff
    simp [List.lookup,no,h i k prior]
  cases out with
  | none => exact retained mem
  | some a =>
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq; simpa [List.lookup] using hit k rfl
    · exact retained rest

def atom (q : Names) : EvmLang.High.Expr → Option Key
  | .literal (.uint v) => some (.word v)
  | .var n => (q.find? (fun p => p.1 == n)).map Prod.snd
  | _ => none

theorem atom_value {q s x a k} (h : Holds q s x) (hit : atom q a = some k) :
    fetch s.memory x a = some (.uint (k.value s)) := by
  unfold atom at hit
  split at hit
  · cases hit; rfl
  · rename_i n
    obtain ⟨⟨i,y⟩,got,rfl⟩ := Option.map_eq_some_iff.mp hit
    have same := List.find?_some got
    have eq : i = n := eq_of_beq same
    subst i
    exact h _ _ (List.mem_of_find?_eq_some got)
  · contradiction

/-- A decision constrains every Boolean result. A local outside the
    tracked names need not be bound or contain a word. -/
abbrev Test (q : Names) (c : EvmLang.High.Expr) :=
  { b : Bool // ∀ {s x flag}, Holds q s x → fetch s.memory x c = some (.boolean flag) → flag = b }

private def total {q c} (b : Bool)
    (read : ∀ {s x}, Holds q s x → fetch s.memory x c = some (.boolean b)) : Test q c :=
  ⟨b,fun h hit => Scalar.boolean.inj (Option.some.inj (hit.symm.trans (read h)))⟩

open private Repeat.Facts.Compares Repeat.Facts.eq Repeat.Facts.ne Repeat.Facts.lt
  Repeat.Facts.gt Repeat.Facts.le Repeat.Facts.ge from Decompiler.High.Track.RepeatCompare

/-- The comparison supplies both numeric reads, even when neither
    operand has a known value. Equal reads give the same 256 bits. -/
private def reflexive (q : Names) (a b : EvmLang.High.Expr)
    (same : ∀ {s x}, Holds q s x → fetch s.memory x a = fetch s.memory x b)
    (op : String) : Option (Test q (.apply op [] [a,b])) :=
  let check {name : String} {f : UInt256 → UInt256 → Bool}
      (law : Repeat.Facts.Compares name f) (answer : Bool) (self : ∀ i, f i i = answer) :
      Option (Test q (.apply name [] [a,b])) :=
    some ⟨answer,by
      intro s x flag h hit
      obtain ⟨i,j,l,r,out⟩ := (law ..).mp hit
      rw [same h,r] at l
      cases l
      exact out.symm.trans (self _)⟩
  match op with
  | "==" => check Repeat.Facts.eq true (by simp)
  | "!=" => check Repeat.Facts.ne false (by simp)
  | "<"  => check Repeat.Facts.lt false (by simp)
  | ">"  => check Repeat.Facts.gt false (by simp)
  | "<=" => check Repeat.Facts.le true (by simp)
  | ">=" => check Repeat.Facts.ge true (by simp)
  | _ => none

private def byKey (q : Names) (op : String) (a b : EvmLang.High.Expr) :
    Option (Test q (.apply op [] [a,b])) := do
  let ⟨left,ha⟩ ← (atom q a).attach
  let ⟨right,hb⟩ ← (atom q b).attach
  match (dependent := true) (generalizing := true) left,right with
  | .word x,.word y => do
    guard (["==","!=","<",">","<=",">="].contains op)
    match hit : oneValue op [] [.uint x,.uint y] with
    | some (.boolean flag) => return total flag (by
        intro s env h
        have l := atom_value h ha
        have r := atom_value h hb
        unfold fetch at l r ⊢
        rw [readTerm,readTerms,l]
        simp only [readTerms,r]
        exact hit)
    | _ => none
  | l,r =>
    if eq : r = l then reflexive q a b (by
      intro s x h
      rw [atom_value h ha,atom_value h hb,eq]) op
    else none

private def wordAtom : EvmLang.High.Expr → Bool
  | .var _ | .literal (.uint _) | .literal (.sint _) => true
  | _ => false

/-- Bound structural comparison to one primitive over at most two
    atoms. The signature check runs only on a structural hit. -/
private def shallow : EvmLang.High.Expr → Bool
  | .apply _ [] [a] | .apply _ [_] [a] => wordAtom a
  | .apply _ [] [a,b] => wordAtom a && wordAtom b
  | .literal (.sint _) => true
  | _ => false

def known? (q : Names) : (c : EvmLang.High.Expr) → Option (Test q c)
  | .literal (.boolean f) => some (total f (fun _ => rfl))
  | .apply op [] [.var i,.var j] =>
    if eq : i = j then reflexive q (.var i) (.var j) (by intro s x _; rw [eq]) op
    else byKey q op (.var i) (.var j)
  | .apply op [] [a,b] => do
    if shallow a && shallow b then
      if eq : a = b then
        guard (Repeat.Facts.comparisonOperand a)
        return ← reflexive q a b (by intro s x _; rw [eq]) op
    byKey q op a b
  | _ => none

/-- Local identity decides these six guards independently of the
    contents of the name table, including after an unknown binding. -/
theorem known?_var (q : Names) (n : Nat) :
    let result := fun op => (known? q (.apply op [] [.var n,.var n])).map Subtype.val
    result "==" = some true ∧ result "!=" = some false ∧
    result "<" = some false ∧ result ">" = some false ∧
    result "<=" = some true ∧ result ">=" = some true := by
  simp [known?,reflexive]

/-- Even before the caller checks admissibility, repeating a primitive
    with no pure signature cannot decide a guard. -/
theorem known?_native (q : Names) (cmp : String) {op fs} (args : List EvmLang.High.Expr)
    (native : pureTypes op fs = none) :
    known? q (.apply cmp [] [.apply op fs args,.apply op fs args]) = none := by
  simp [known?,Repeat.Facts.comparisonOperand,native,guard,byKey,atom]

end Decompiler.High.Track.Decisions
