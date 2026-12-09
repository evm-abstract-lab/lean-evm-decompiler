import Decompiler.Expression

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- An observation is published only after the source MSTORE has completed.
    The address names that dynamic execution's operands; its source PC alone
    is never a resource certificate. A bounded reading context supplies the
    separate reachability and gas proof before using it as a numeric fact. -/
structure CompletedStore where
  site : Nat
  address : Expr
  deriving DecidableEq, Repr, Inhabited

namespace CompletedStore

/-- Include printed arguments of sampled operations conservatively as well
    as their actual sampled result. Re-executing a producer invalidates any
    old observation that still refers to that producer's previous value. -/
def mentions (producer : Nat) : Expr → Bool
  | .ref ref => ref == .word producer
  | .sampledHash pc => pc == producer
  | .sampledUnary pc _ argument => pc == producer || mentions producer argument
  | .lit _ => false
  | .unary _ a => mentions producer a
  | .binary _ a b => mentions producer a || mentions producer b
  | .ternary _ a b c => mentions producer a || mentions producer b || mentions producer c

def retire (producer : Nat) (observations : List CompletedStore) : List CompletedStore :=
  observations.filter fun observation => !mentions producer observation.address

/-- A loop summary can preserve an address sampled before it only if none
    of its hidden producers can change that address's captured operands. -/
def retireMany (producers : List Nat) (observations : List CompletedStore) : List CompletedStore :=
  producers.foldl (fun remaining producer => retire producer remaining) observations

/-- Both an instruction result and a block-entry parameter are dynamically
    rebound when execution revisits their defining source region. -/
def definedWithin (first stop : Nat) : SSA.Ref → Bool
  | .word pc | .entry pc _ => first ≤ pc && pc < stop

/-- A checked loop macro also executes its condition and header. Testing a
    source interval covers those hidden producers without allocating a list
    of every bytecode address in the interval. -/
def mentionsRange (first stop : Nat) : Expr → Bool
  | .ref ref => definedWithin first stop ref
  | .sampledHash pc => definedWithin first stop (.word pc)
  | .sampledUnary pc _ argument =>
      definedWithin first stop (.word pc) || mentionsRange first stop argument
  | .lit _ => false
  | .unary _ a => mentionsRange first stop a
  | .binary _ a b => mentionsRange first stop a || mentionsRange first stop b
  | .ternary _ a b c =>
      mentionsRange first stop a || mentionsRange first stop b || mentionsRange first stop c

def retireRange (first stop : Nat) (observations : List CompletedStore) : List CompletedStore :=
  observations.filter fun observation => !mentionsRange first stop observation.address

/-- This is the semantic reason the production invalidation filter may keep
    an observation across a new sample: changing precisely that source result
    cannot change evaluation of the retained address (including failure). -/
theorem eval_of_not_mentions (producer : Nat) (expression : Expr)
    (before after : SSA.Ref → UInt256)
    (unchanged : ∀ ref, ref ≠ .word producer → before ref = after ref)
    (absent : mentions producer expression = false) :
    expression.eval before = expression.eval after := by
  induction expression with
  | ref ref =>
      have distinct : ref ≠ .word producer := by simpa [mentions] using absent
      simp only [Expr.eval,unchanged ref distinct]
  | sampledHash pc =>
      have distinct : pc ≠ producer := by simpa [mentions] using absent
      simp only [Expr.eval,unchanged (.word pc) (by simpa using distinct)]
  | sampledUnary pc op argument ih =>
      have distinct : pc ≠ producer := by simpa [mentions] using (Bool.or_eq_false_iff.mp absent).1
      simp only [Expr.eval,unchanged (.word pc) (by simpa using distinct)]
  | lit => rfl
  | unary op a ih => simp only [Expr.eval,ih absent]
  | binary op a b ih jh =>
      have parts := Bool.or_eq_false_iff.mp absent
      simp only [Expr.eval,ih parts.1,jh parts.2]
  | ternary op a b c ih jh kh =>
      have parts := Bool.or_eq_false_iff.mp absent
      have first := Bool.or_eq_false_iff.mp parts.1
      simp only [Expr.eval,ih first.1,jh first.2,kh parts.2]

theorem retire_eval (producer : Nat) (observations : List CompletedStore)
    (observation : CompletedStore) (kept : observation ∈ retire producer observations)
    (before after : SSA.Ref → UInt256)
    (unchanged : ∀ ref, ref ≠ .word producer → before ref = after ref) :
    observation.address.eval before = observation.address.eval after := by
  have absent : mentions producer observation.address = false := by
    simpa only [Bool.not_eq_true'] using (List.mem_filter.mp kept).2
  exact eval_of_not_mentions producer observation.address before after unchanged absent

theorem eval_of_not_mentionsRange (first stop : Nat) (expression : Expr)
    (before after : SSA.Ref → UInt256)
    (unchanged : ∀ ref, definedWithin first stop ref = false → before ref = after ref)
    (absent : mentionsRange first stop expression = false) :
    expression.eval before = expression.eval after := by
  induction expression with
  | ref ref => simp only [Expr.eval,unchanged ref absent]
  | sampledHash pc => simp only [Expr.eval,unchanged (.word pc) absent]
  | sampledUnary pc op argument ih =>
      have outside := (Bool.or_eq_false_iff.mp absent).1
      simp only [Expr.eval,unchanged (.word pc) outside]
  | lit => rfl
  | unary op a ih => simp only [Expr.eval,ih absent]
  | binary op a b ih jh =>
      have parts := Bool.or_eq_false_iff.mp absent
      simp only [Expr.eval,ih parts.1,jh parts.2]
  | ternary op a b c ih jh kh =>
      have parts := Bool.or_eq_false_iff.mp absent
      have first := Bool.or_eq_false_iff.mp parts.1
      simp only [Expr.eval,ih first.1,jh first.2,kh parts.2]

theorem retireRange_eval (first stop : Nat) (observations : List CompletedStore)
    (observation : CompletedStore) (kept : observation ∈ retireRange first stop observations)
    (before after : SSA.Ref → UInt256)
    (unchanged : ∀ ref, definedWithin first stop ref = false → before ref = after ref) :
    observation.address.eval before = observation.address.eval after := by
  have absent : mentionsRange first stop observation.address = false := by
    simpa only [Bool.not_eq_true'] using (List.mem_filter.mp kept).2
  exact eval_of_not_mentionsRange first stop observation.address before after unchanged absent

end CompletedStore
end Decompiler.MemoryBytes
