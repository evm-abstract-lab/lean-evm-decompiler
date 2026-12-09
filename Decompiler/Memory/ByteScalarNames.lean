import Decompiler.Memory.ByteValue

namespace Decompiler.MemoryBytes.ScalarNames

open EvmSemantics

/-- Names refer to values already computed at source checkpoints. The
    frontend separately establishes their availability on every incoming
    path; this module never invents or evaluates a new scalar binding. -/
abbrev Names := List (Expr × Nat)

def lookup : Names → Expr → Option Nat
  | [],_ => none
  | (key,pc)::rest,e => if key == e then some pc else lookup rest e

/-- Prefer a complete named expression before naming any of its children.
    This prevents a shared length formula from acquiring a fresh temporary
    for each arithmetic layer. Source-sampled operators keep their original
    argument spelling when no complete identity is available. -/
def scalar (names : Names) (e : Expr) : Expr :=
  match lookup names e with
  | some pc => .ref (.word pc)
  | none => match e with
    | .ref r => .ref r
    | .lit n => .lit n
    | .sampledHash pc => .sampledHash pc
    | .sampledUnary pc op a => .sampledUnary pc op a
    | .unary op a => .unary op (scalar names a)
    | .binary op a b => .binary op (scalar names a) (scalar names b)
    | .ternary op a b c => .ternary op (scalar names a) (scalar names b) (scalar names c)

def value (names : Names) : Value → Value
  | .empty => .empty
  | .word e => .word (scalar names e)
  | .byte e => .byte (scalar names e)
  | .zero n => .zero (scalar names n)
  | .source kind pc off size => .source kind pc (scalar names off) (scalar names size)
  | .saved pc size => .saved pc (scalar names size)
  | .region reference size => .region reference (scalar names size)
  | .returnedPrefix pc capacity => .returnedPrefix pc (scalar names capacity)
  | .storageWords pc key count => .storageWords pc (scalar names key) (scalar names count)
  | .concat a b => .concat (value names a) (value names b)
  | .slice a off size => .slice (value names a) (scalar names off) (scalar names size)
  | .select c yes no => .select (scalar names c) (value names yes) (value names no)
  | .imageWrite previous start words data =>
      .imageWrite (value names previous) (scalar names start) words (value names data)
  | .imageSlice previous start size => .imageSlice (value names previous) (scalar names start) (scalar names size)

/-- In addition to agreeing numerically, a named expression must evaluate
    successfully. Replacing a failing scalar by a total reference is not a
    valid simplification. This is an explicit frontend obligation. -/
def Agrees (env : SSA.Ref → UInt256) (names : Names) : Prop :=
  ∀ e pc, lookup names e = some pc → e.eval env = some (env (.word pc))

/-- Reverse lookup must agree with the authoritative forward lookup. A list
    may contain the same expression at several source checkpoints; `Agrees`
    justifies only the first matching expression, not every duplicate pair.
    Entry parameters and sampled operators retain their source identities. -/
def expandRef (names : Names) : SSA.Ref → Option Expr
  | .word producer => (names.find? fun pair =>
      pair.2 == producer && lookup names pair.1 == some producer).map (·.1)
  | _ => none

/-- The shared analysis expansion used by byte recovery, its cache keys and
    the projection. Keeping one implementation prevents these consumers from
    disagreeing about which duplicate scalar name can safely be expanded. -/
def expandValue (names : Names) (input : Value) : Value :=
  input.substitute (expandRef names)

theorem expandRef_eval (env : SSA.Ref → UInt256) (names : Names)
    (agrees : Agrees env names) (ref : SSA.Ref) (expression : Expr)
    (found : expandRef names ref = some expression) :
    expression.eval env = some (env ref) := by
  cases ref with
  | word producer =>
    cases selected : names.find? (fun pair =>
        pair.2 == producer && lookup names pair.1 == some producer) with
    | none => simp [expandRef,selected] at found
    | some pair =>
      have equal : pair.1 = expression := by simpa [expandRef,selected] using found
      have checked : pair.2 = producer ∧ lookup names pair.1 = some producer := by
        simpa only [Bool.and_eq_true,beq_iff_eq] using
          List.find?_some (p := fun pair : Expr × Nat =>
            pair.2 == producer && lookup names pair.1 == some producer) selected
      rw [← equal]
      exact agrees pair.1 producer checked.2
  | entry => simp [expandRef] at found

/-- Expansion preserves both unsuccessful evaluation and the complete byte
    value. Availability and checkpoint agreement remain explicit premises. -/
theorem expandValue_eval (env : Environment) (names : Names)
    (agrees : Agrees env.words names) (input : Value) :
    (expandValue names input).eval env = input.eval env := by
  unfold expandValue
  induction input <;> simp_all only [Value.substitute,Value.eval,
    Expr.substitute_sound env.words _ (expandRef_eval env.words names agrees)]

theorem scalar_eval (env : SSA.Ref → UInt256) (names : Names)
    (agrees : Agrees env names) (e : Expr) :
    (scalar names e).eval env = e.eval env := by
  induction e with
  | ref r =>
    rw [scalar]
    cases found : lookup names (.ref r) with
    | none => rfl
    | some pc => exact (agrees _ pc found).symm
  | lit n =>
    rw [scalar]
    cases found : lookup names (.lit n) with
    | none => rfl
    | some pc => exact (agrees _ pc found).symm
  | sampledHash pc =>
    rw [scalar]
    cases found : lookup names (.sampledHash pc) with
    | none => rfl
    | some producer => exact (agrees _ producer found).symm
  | sampledUnary pc op a =>
    rw [scalar]
    cases found : lookup names (.sampledUnary pc op a) with
    | none => rfl
    | some producer => exact (agrees _ producer found).symm
  | unary op a ih =>
    rw [scalar]
    cases found : lookup names (.unary op a) with
    | none => simp only [Expr.eval,ih]
    | some pc => exact (agrees _ pc found).symm
  | binary op a b ih jh =>
    rw [scalar]
    cases found : lookup names (.binary op a b) with
    | none => simp only [Expr.eval,ih,jh]
    | some pc => exact (agrees _ pc found).symm
  | ternary op a b c ih jh kh =>
    rw [scalar]
    cases found : lookup names (.ternary op a b c) with
    | none => simp only [Expr.eval,ih,jh,kh]
    | some pc => exact (agrees _ pc found).symm

theorem value_eval (env : Environment) (names : Names)
    (agrees : Agrees env.words names) (v : Value) :
    (value names v).eval env = v.eval env := by
  induction v <;> simp_all only [value,Value.eval,scalar_eval env.words names agrees]

end Decompiler.MemoryBytes.ScalarNames
