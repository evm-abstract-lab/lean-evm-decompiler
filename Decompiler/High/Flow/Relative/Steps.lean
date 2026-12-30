import Decompiler.High.Flow.Relative.History

namespace Decompiler.High.Flow.Relative
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (Holds)
open Dispatcher (Valid)
open private test jumpIfOpen from Decompiler.High.Flow.Branch
open private Immutable.scalarWith Immutable.extendWord from Decompiler.High.Flow.Immutable

theorem lookup_local {env n v} (read : Arg.word env (.local n) = some v) :
    env.lookup n = some (.uint v) := by
  unfold Arg.word at read
  cases h : env.lookup n with
  | none => simp [h] at read
  | some value => cases value <;> simp_all

/-- Preserve a no-wrap bound on a computed address. All other equations
    still refer to the original local at full width. -/
def output (op : IR.Binary) (a b : Arg) (n : Nat) : Arg :=
  let lo := (Bounds.interval a).1 + (Bounds.interval b).1
  let hi := (Bounds.interval a).2 + (Bounds.interval b).2 - 1
  if op == .add && hi ≤ UInt256.size then .bounded n lo hi else .local n

private theorem output_valid {env a b x y op n}
    (left : Arg.word env a = some x) (right : Arg.word env b = some y)
    (read : Arg.word env (.local n) = some (IR.Binary.apply op x y)) :
    (output op a b n).word env = some (op.apply x y) := by
  simp only [output]
  split
  · rename_i hit
    obtain ⟨eq,hi⟩ := (Bool.and_eq_true ..).mp hit
    have high := of_decide_eq_true hi
    have lhs := Bounds.within left
    have rhs := Bounds.within right
    obtain rfl := eq_of_beq eq
    refine Arg.bounded_word.mpr ⟨lookup_local read,?_⟩
    have small : x.toNat + y.toNat < UInt256.size := by omega
    have same : (IR.Binary.apply .add x y).toNat = x.toNat + y.toNat := Nat.mod_eq_of_lt small
    rw [same]
    omega
  · exact read

private def refined {src pc i port} (op : IR.Binary) (a b : Arg) (n : Nat) (rest : List Arg)
    (tail : Code (port := port) src pc (output op a b n :: rest) (Facts.binary i op a b (output op a b n))) :
    Code (port := port) src pc (.local n :: rest) (Facts.binary i op a b (.local n)) where
  body := tail.body
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    cases h with
    | arithmetic prev left right result =>
      have refined := output_valid left right result
      apply tail.closes d s env ks vs mem r _ (.arithmetic prev left right refined) sc inside
      rw [arguments_cons,result] at vals
      rw [arguments_cons,refined]
      exact vals

def binary {src pc i port} (op : IR.Binary) (site : Valid src pc (binaryRule op).op none)
    (a b : Arg) (rest : List Arg)
    (cap : (a::b::rest).length+(binaryRule op).op.pushArity ≤ 1024+(binaryRule op).op.popArity)
    (n : Nat) (free : Fresh n (a::b::rest)) (keeps : Fresh n (Facts.image i).live) (safe : floor port ≤ n)
    (tail : Code (port := port) src (pc+1) (output op a b n :: rest) (Facts.binary i op a b (output op a b n))) :
    Code (port := port) src pc (a::b::rest) i :=
  Immutable.remember op site a b rest cap n free keeps safe (refined op a b n rest tail)

/-- ISZERO records exactly the equation x == 0. -/
def zero {src pc i port} (a : Arg) (rest : List Arg) (site : Valid src pc .ISZERO none)
    (cap : (a::rest).length+Operation.ISZERO.pushArity ≤ 1024+Operation.ISZERO.popArity)
    (n : Nat) (free : Fresh n (a::rest)) (keeps : Fresh n (Facts.image i).live) (safe : floor port ≤ n)
    (tail : Code (port := port) src (pc+1) (.local n :: rest) (Facts.binary i .eq a (.literal 0) (.local n))) :
    Code (port := port) src pc (a::rest) i := by
  let op := unaryRule .isZero
  simp only [Fresh,List.map_cons,List.mem_cons,not_or] at free
  refine Immutable.scalarWith op site [a] rest rfl cap n free.2 safe
    (op.expr [a]) (fun r _ read k => op.high _ _ _ k _ _ r read ((argLength read).trans rfl)) ?_ tail
  intro env base mem input h read
  rw [arguments_cons] at read
  cases v : a.word env <;> simp [v,arguments] at read
  subst input
  exact .arithmetic (h.extend keeps _) (Immutable.extendWord _ (Ne.symm free.1) v) rfl
    (by simp [Arg.word,List.lookup]; rfl)

structure Assumption (i : Facts) (cond : Arg) where
  facts : Facts
  valid : ∀ {src base env v}, Holds src base env i.image base → cond.word env = some v →
    v.toNat ≠ 0 → Holds src base env facts.image base

def unchanged (i : Facts) (cond : Arg) : Assumption i cond := ⟨i,fun h _ _ => h⟩

def branch {src pc i addr c rest port} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = true)
    (taken : Assumption i c) (yes : Code (port := port) src addr rest taken.facts)
    (no : Code (port := port) src (pc+1) rest i) :
    Code (port := port) src pc (.literal addr::c::rest) i where
  body := .meter [.fixed 10] (.branch (test c) yes.body no.body)
  closes := by
    intro port d s env ks vs mem r vals h sc inside
    obtain rfl := same_memory h
    apply jumpIfOpen site cap target r vals yes.body no.body
    · intro t ws ready eq kept v read ne
      exact yes.closes d t env ks ws t.memory ready kept (eq.symm ▸ taken.valid h read ne) sc inside
    · intro t ws ready eq kept _
      exact no.closes d t env ks ws t.memory ready kept (eq.symm ▸ h) sc inside

end Decompiler.High.Flow.Relative
