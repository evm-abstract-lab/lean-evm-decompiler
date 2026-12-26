import Decompiler.High.Simplify.Terms
import Std.Data.HashMap.Lemmas

/-!
Lexical side conditions for delayed pure words. The limit only grows
within a scope. The same numeric ID can be reused in a sibling branch.
A retained binder or assignment cannot change an operand of a delayed
word. Every operand of a hidden fee is a real read, including contextual
and failing memory charges.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow

mutual
theorem compute_congr {env other : Locals} {limit} (agree : ∀ n < limit, env.lookup n = other.lookup n)
    (e : Expr) (ok : simple limit e = true) : compute env e = compute other e := by
  cases e <;> try contradiction
  case literal => rfl
  case var n => exact agree n (of_decide_eq_true ok)
  case apply op fs es =>
    rw [compute,compute,computeList_congr agree es (Bool.and_eq_true _ _ |>.mp ok).2]
termination_by structural e

theorem computeList_congr {env other : Locals} {limit} (agree : ∀ n < limit, env.lookup n = other.lookup n)
    (es : List Expr) (ok : simpleList limit es = true) : computeList env es = computeList other es := by
  cases es with
  | nil => rfl
  | cons e es =>
    obtain ⟨x,xs⟩ := (Bool.and_eq_true _ _).mp ok
    rw [computeList,computeList,compute_congr agree e x,computeList_congr agree es xs]
termination_by structural es
end

structure Scope where
  limit : Nat := 0
  subst : Std.HashMap Nat Expr := {}

def Scope.define (q : Scope) (n : Nat) (e : Expr) : Scope :=
  ⟨n+1,q.subst.insert n e⟩

def Scope.read (q : Scope) (n : Nat) : Expr := q.subst[n]?.getD (.var n)

def Scope.retains (q : Scope) (n : Nat) : Bool := !q.subst.contains n

def Scope.clear (q : Scope) (names : List (Option Nat)) : Bool :=
  names.all (fun name => name.all (q.limit ≤ ·))

def Scope.agree (q : Scope) (old new : Locals) : Prop :=
  ∀ n, match q.subst[n]? with
  | some e => n < q.limit ∧ simple n e = true ∧ old.lookup n = compute new e
  | none => old.lookup n = new.lookup n

namespace Scope

variable {q : Scope} {old new : Locals}

theorem start : agree {} [] [] := by
  intro n
  simp

theorem agree.present (ok : q.agree old new) {n} (yes : q.retains n = true) :
    old.lookup n = new.lookup n := by
  have miss : q.subst[n]? = none := Std.HashMap.getElem?_eq_none
    (fun mem => by simp [retains,Std.HashMap.mem_iff_contains.mp mem] at yes)
  simpa only [miss] using ok n

theorem agree.read (ok : q.agree old new) (n : Nat) : old.lookup n = compute new (q.read n) := by
  have h := ok n
  cases key : q.subst[n]? <;> simp [key,Scope.read,compute] at h ⊢
  exact h
  exact h.2.2

theorem agree.define (ok : q.agree old new) {n v e} (safe : q.limit ≤ n)
    (pure : simple n e = true) (value : compute new e = some v) :
    (q.define n e).agree ((n,v)::old) new := by
  intro i
  simp only [Scope.define,Std.HashMap.getElem?_insert,beq_iff_eq]
  by_cases eq : n = i
  · subst i; simp [List.lookup,pure,value]
  · have h := ok i
    cases key : q.subst[i]? with
    | none => simpa [List.lookup,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq),key] using h
    | some rhs =>
      rw [key] at h
      simpa [List.lookup,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq)] using
        And.intro (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt h.1) safe)) h.2

theorem agree.push (ok : q.agree old new) (add : Locals) (safe : ∀ n ∈ add.map Prod.fst, q.limit ≤ n) :
    q.agree (add++old) (add++new) := by
  induction add with
  | nil => exact ok
  | cons head tail ih =>
    obtain ⟨n,v⟩ := head
    have above : q.limit ≤ n := safe n (List.mem_cons_self ..)
    have rest := ih (fun _ mem => safe _ (List.mem_cons_of_mem _ mem))
    intro i
    have read := rest i
    cases key : q.subst[i]? with
    | none =>
      rw [key] at read
      simp only [List.cons_append,List.lookup]
      split <;> first | rfl | exact read
    | some rhs =>
      rw [key] at read
      obtain ⟨below,pure,eq⟩ := read
      refine ⟨below,pure,?_⟩
      have ne : n ≠ i := by omega
      have keep : ∀ k < i, (tail++new).lookup k = ((n,v)::tail++new).lookup k := by
        intro k small
        simp [List.lookup,beq_eq_false_iff_ne.mpr (show k ≠ n by omega)]
      simpa [List.lookup,ne,beq_eq_false_iff_ne.mpr (Ne.symm ne)] using eq.trans (compute_congr keep rhs pure)

def keep (q : Scope) : Operand → Bool
  | .const _ => true
  | .var n => q.retains n

def keepFee (q : Scope) : Fee → Bool
  | .fixed _ => true
  | .amount a | .exponent _ a => q.keep a
  | .branch n .. => q.retains n
  | .memory _ p n _ => q.keep p && q.keep n
  | .returnRange _ a b n _ | .ranges _ a b n _ | .accountRange _ a b n _ =>
    q.keep a && q.keep b && q.keep n

private theorem resolve (ok : q.agree old new) {a} (yes : q.keep a = true) :
    Operand.resolve old a = Operand.resolve new a := by
  cases a with
  | const => rfl
  | var n => rw [Operand.resolve,Operand.resolve,ok.present yes]

theorem agree.fee (ok : q.agree old new) (s : State) {f} (yes : q.keepFee f = true) :
    charge old s f = charge new s f := by
  have quote (n) : f.quote old n = f.quote new n := by
    cases f <;> simp only [keepFee,Bool.and_eq_true] at yes <;> try rfl
    case branch => simp only [Fee.quote,ok.present yes]
    case memory => simp only [Fee.quote,resolve ok yes.1,resolve ok yes.2]
    case ranges => simp only [Fee.quote,resolve ok yes.1.1,resolve ok yes.1.2,resolve ok yes.2]
    all_goals simp only [Fee.quote,resolve ok yes]
  rw [charge,charge,quote]
  split
  · rfl
  · cases f <;> try rfl
    all_goals
      simp only [keepFee,Bool.and_eq_true] at yes
      have memory (base rate) {p n} (pos : q.keep p = true) (size : q.keep n = true) :
          (Fee.memory base p n rate).quote old s.activeWords.toNat =
          (Fee.memory base p n rate).quote new s.activeWords.toNat := by
        simp only [Fee.quote,resolve ok pos,resolve ok size]
    case returnRange base dst source n rate memory =>
      let run (env : Locals) : Option State := do
        let off ← source.resolve env
        let size ← n.resolve env
        let (fee,words) ← (Fee.memory base dst n rate).quote env s.activeWords.toNat
        if base ≤ s.gasAvailable ∧ off + size > s.returnData.size then
          return {s with halt := .Exception .InvalidMemoryAccess}
        return pay s fee words
      change run old = run new
      simp only [run,resolve ok yes.1.2,resolve ok yes.2,memory base rate yes.1.1 yes.2]
    case accountRange base owner dst n rate memory =>
      let run (env : Locals) : Option State := do
        let address := AccountAddress.ofUInt256 (.ofNat (← owner.resolve env))
        let (fee,words) ← (Fee.memory base dst n rate).quote env s.activeWords.toNat
        return pay s (fee + Gas.accountColdSurcharge s address) words
      change run old = run new
      simp only [run,resolve ok yes.1.1,memory base rate yes.1.2 yes.2]

end Scope

end Decompiler.High.Simplify
