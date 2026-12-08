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
