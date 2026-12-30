import Decompiler.High.Simplify.Terms
import Decompiler.High.LocalTable
import Std.Data.HashSet.Lemmas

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
    (e : Expr) (ok : simple limit e = true) : readTerm none env e = readTerm none other e := by
  cases e <;> try contradiction
  case literal => rfl
  case var n => exact agree n (of_decide_eq_true ok)
  case apply op fs es =>
    rw [readTerm,readTerm,computeList_congr agree es (Bool.and_eq_true _ _ |>.mp ok).2]
termination_by structural e

theorem computeList_congr {env other : Locals} {limit} (agree : ∀ n < limit, env.lookup n = other.lookup n)
    (es : List Expr) (ok : simpleList limit es = true) : readTerms none env es = readTerms none other es := by
  cases es with
  | nil => rfl
  | cons e es =>
    obtain ⟨x,xs⟩ := (Bool.and_eq_true _ _).mp ok
    rw [readTerms,readTerms,compute_congr agree e x,computeList_congr agree es xs]
termination_by structural es
end

structure Scope where
  limit : Nat := 0
  subst : LocalTable Expr := {}
  table : List Func := []
  names : Std.HashSet Nat := {}
  /-- Outlining can hide a word from the successor while a private
      result still occupies that name in the emitted caller. -/
  reserved : Std.HashSet Nat := {}
  /-- A fragment can hide a binding without introducing a helper. -/
  checkNames : Bool := false
  /-- Before outlining a fragment can remove one local whose value
      depends on execution. Its number alone is enough to prevent reuse. -/
  omitted : Option Nat := none

def Scope.tracks (q : Scope) : Bool := q.checkNames || !q.table.isEmpty

theorem Scope.tracks_table {q : Scope} (active : q.table ≠ []) : q.tracks = true := by
  simp [tracks,active]

/-- Outside a function table, the omitted name is a single natural
    number. Testing it needs no hash operation in the kernel. Outlining
    uses the full census of available parameters and locals as before. -/
def Scope.visible (q : Scope) (n : Nat) : Bool :=
  if q.tracks then q.names.contains n else q.omitted.all (· != n)

def Scope.hide (n : Nat) : Scope :=
  {limit := n+1, omitted := some n}

theorem Scope.visible_hide (n i : Nat) :
    (Scope.hide n).visible i = true ↔ i ≠ n := by
  simp [hide,visible,tracks,ne_comm]

/-- Outlining needs definite availability, including a captured word
    used only after the first charge. Substitution without declarations
    does not need to record every retained name. -/
def Scope.extend (q : Scope) (ids : List Nat) : Scope :=
  if q.tracks then {q with names := q.names.insertMany ids} else q

theorem Scope.extend_table (q : Scope) (ids : List Nat) : (q.extend ids).table = q.table := by
  unfold extend; split <;> rfl

theorem Scope.extend_limit (q : Scope) (ids : List Nat) : (q.extend ids).limit = q.limit := by
  unfold extend; split <;> rfl

theorem Scope.extend_tracks (q : Scope) (ids : List Nat) : (q.extend ids).tracks = q.tracks := by
  unfold extend; split <;> rfl

theorem Scope.extend_visible (q : Scope) (ids : List Nat) (n : Nat) :
    (q.extend ids).visible n = true ↔ q.visible n = true ∨ (q.tracks = true ∧ n ∈ ids) := by
  simp only [visible,extend_tracks]
  unfold extend
  split <;> simp_all


/-- A suspended expression can read a name above the omitted local.
    The limit protects both the local and every operand from later
    assignments and rebinding. -/
def Scope.defineAt (q : Scope) (n : Nat) (e : Expr) (bound : Nat) : Scope :=
  {q with limit := bound, subst := q.subst.insert n e}

def Scope.define (q : Scope) (n : Nat) (e : Expr) : Scope :=
  q.defineAt n e (n+1)

def flagWord (flag : Nat) : Expr := .apply "bool.word" [] [.var flag]

def Scope.withFlag (q : Scope) (flag n : Nat) : Scope :=
  (q.extend [flag]).defineAt n (flagWord flag) (max flag n + 1)

def Scope.read (q : Scope) (n : Nat) : Expr := (q.subst.get? n).getD (.var n)

def Scope.retains (q : Scope) (n : Nat) : Bool := q.visible n && !q.subst.contains n

def Scope.clear (q : Scope) (names : List (Option Nat)) : Bool :=
  names.all (fun name => name.all (q.limit ≤ ·))

def Scope.agree (q : Scope) (old new : Locals) : Prop :=
  ∀ n, match (q.subst.get? n) with
  | some e => n < q.limit ∧ (∃ m ≤ q.limit, simple m e = true) ∧
      old.lookup n = compute new e ∧ old.lookup n ≠ none
  | none => q.visible n = true →
      old.lookup n = new.lookup n ∧ (q.tracks = true → old.lookup n ≠ none)

namespace Scope

variable {q : Scope} {old new : Locals}

theorem start (table : List Func) (checkNames : Bool) : agree {table,checkNames} [] [] := by
  intro n
  simp [visible,tracks]

theorem agree.present (ok : q.agree old new) {n} (yes : q.retains n = true) :
    old.lookup n = new.lookup n := by
  have miss : (q.subst.get? n) = none := LocalTable.get?_eq_none
    (fun mem => by simp [retains,LocalTable.mem_iff_contains.mp mem] at yes)
  have h := ok n
  rw [miss] at h
  exact (h ((Bool.and_eq_true _ _).mp yes).1).1

theorem agree.read (ok : q.agree old new) (n : Nat) (allowed : q.visible n = true) :
    old.lookup n = compute new (q.read n) := by
  have h := ok n
  cases key : (q.subst.get? n) with
  | none =>
    rw [key] at h
    simpa [Scope.read,key,compute,readTerm] using (h allowed).1
  | some v =>
    rw [key] at h
    simpa [Scope.read,key] using h.2.2.1

theorem agree.defineAt (ok : q.agree old new) {n v e bound m} (safe : q.limit ≤ n)
    (above : n < bound) (low : m ≤ bound) (pure : simple m e = true)
    (value : compute new e = some v) :
    (q.defineAt n e bound).agree ((n,v)::old) new := by
  intro i
  simp only [Scope.defineAt,LocalTable.get?_insert]
  by_cases eq : n = i
  · subst i
    simp only [ite_true]
    exact ⟨above,⟨m,low,pure⟩,by simp [List.lookup,value],by simp [List.lookup]⟩
  · have h := ok i
    cases key : (q.subst.get? i) with
    | none => simpa [visible,tracks,List.lookup,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq),key] using h
    | some rhs =>
      rw [key] at h
      obtain ⟨below,⟨k,limit,term⟩,read,present⟩ := h
      simp only [ite_eq_right eq]
      refine ⟨by omega,⟨k,by omega,term⟩,?_⟩
      simpa [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm eq)] using And.intro read present

theorem agree.define (ok : q.agree old new) {n v e} (safe : q.limit ≤ n)
    (pure : simple n e = true) (value : compute new e = some v) :
    (q.define n e).agree ((n,v)::old) new :=
  ok.defineAt safe (Nat.lt_succ_self n) (Nat.le_succ n) pure value

theorem agree.push (ok : q.agree old new) (add : Locals) (safe : ∀ n ∈ add.map Prod.fst, q.limit ≤ n) :
    (q.extend (add.map Prod.fst)).agree (add++old) (add++new) := by
  intro i
  have read := ok i
  have same : (q.extend (add.map Prod.fst)).subst = q.subst := by unfold extend; split <;> rfl
  rw [same,extend_limit,extend_tracks]
  cases key : (q.subst.get? i) with
  | none =>
    rw [key] at read
    intro seen
    rw [extend_visible] at seen
    simp only [List.lookup_append]
    cases hit : add.lookup i with
    | none =>
      have absent : i ∉ add.map Prod.fst := by
        rintro mem
        obtain ⟨x,inList,rfl⟩ := List.mem_map.mp mem
        simpa using List.lookup_eq_none_iff.mp hit x inList
      simpa using read (seen.resolve_right (fun h => absent h.2))
    | some v => simp
  | some rhs =>
    rw [key] at read
    obtain ⟨below,⟨m,bound,pure⟩,eq,present⟩ := read
    refine ⟨below,⟨m,bound,pure⟩,?_⟩
    have drop (k : Nat) (env : Locals) (small : k < q.limit) :
        (add++env).lookup k = env.lookup k := by
      have miss : add.lookup k = none := List.lookup_eq_none_iff.mpr
        (fun x mem => bne_iff_ne.mpr (fun eq => (Nat.not_le.mpr small) (safe k (List.mem_map.mpr ⟨x,mem,eq.symm⟩))))
      simp [List.lookup_append,miss]
    rw [drop i old below]
    refine ⟨eq.trans ?_,present⟩
    exact compute_congr (fun k low => (drop k new (Nat.lt_of_lt_of_le low bound)).symm) rhs pure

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
