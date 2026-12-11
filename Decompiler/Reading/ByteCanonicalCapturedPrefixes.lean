import Decompiler.Reading.ByteCanonicalSlices

namespace Decompiler.Reading.ByteCanonical.CapturedPrefixes

open EvmSemantics MemoryBytes MemoryBytes.ByteNormalize

private theorem normalized_equal (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (left right : Expr)
    (same : Slices.scalar facts left = Slices.scalar facts right) :
    left.eval env = right.eval env := by
  rw [← Slices.scalar_eval env facts valid left,same,Slices.scalar_eval env facts valid]

/-- The requested prefix fits the capture's padded query width as a natural
    length. A modular comparison alone is not sufficient for this relation. -/
structure Fits (facts : List Fact) (size width : Expr) : Type where
  sound : ∀ env, FactsHold env facts → ∀ n m,
    size.eval env = some n → width.eval env = some m → n.toNat ≤ m.toNat

private def roundedFits (facts : List Fact) (size width : Expr)
    (shape : Slices.scalar facts width = Slices.scalar facts (LayoutArithmetic.rounded size))
    (bounded : (boundsWith facts size).hi ≤ 2^255-1) : Fits facts size width :=
  ⟨by
    intro env valid n m hn hm
    have bound := Nat.le_trans (boundsWith_sound env facts size valid hn).2 bounded
    have computed : (LayoutArithmetic.rounded size).eval env = some m := by
      rw [← normalized_equal env facts valid _ _ shape]
      exact hm
    have equal : UInt256.mul (UInt256.div (UInt256.add n 31) 32) 32 = m := by
      simpa [LayoutArithmetic.rounded,Expr.eval,Word.binary,hn] using computed
    rw [← equal]
    have rounded := MemoryRange.rounded_word_value n bound
    rw [show UInt256.ofNat 31 = (31 : UInt256) from rfl,
      show UInt256.ofNat 32 = (32 : UInt256) from rfl] at rounded
    rw [rounded]
    exact (MemoryRange.roundUp32_bounds bound).1⟩

def fits? (facts : List Fact) (size width : Expr) : Option (Fits facts size width) :=
  if covered : (boundsWith facts size).hi ≤ (boundsWith facts width).lo then
    some ⟨by
      intro env valid n m hn hm
      have first := (boundsWith_sound env facts size valid hn).2
      have last := (boundsWith_sound env facts width valid hm).1
      omega⟩
  else if equal : Slices.scalar facts size = Slices.scalar facts width then
    some ⟨by
      intro env valid n m hn hm
      have same := normalized_equal env facts valid size width equal
      rw [hn,hm] at same
      have words := Option.some.inj same
      rw [words]
      exact Nat.le_refl _⟩
  else if checked : Slices.scalar facts width = Slices.scalar facts (LayoutArithmetic.rounded size) ∧
      (boundsWith facts size).hi ≤ 2^255-1 then
    some (roundedFits facts size width checked.1 checked.2)
  else none

def interpretation (env : Environment) (site : Nat) (size : Expr) : Option Sequence :=
  (size.eval env.words).map fun n => (Sequence.ofBytes (env.saved site)).slice 0 n.toNat

/-- This certificate exposes only a prefix query on one already saved
    dynamic value. It does not identify different dynamic snapshots by PC,
    and the production rewrite keeps its outer slice visible to the reader. -/
structure View (facts : List Fact) (bytes : Value) where
  site : Nat
  size : Expr
  sound : ∀ env, FactsHold env.words facts →
    Same (bytes.eval env) (interpretation env site size)

private theorem slice_same (facts : List Fact) (site : Nat) (width size : Expr)
    (total : ByteQuery.scalarTotal width = true) (fits : Fits facts size width)
    (env : Environment) (valid : FactsHold env.words facts) :
    Same ((Value.slice (.saved site width) (.lit 0) size).eval env)
      (interpretation env site size) := by
  obtain ⟨m,hm⟩ := ByteQuery.scalarTotal_sound env.words width total
  cases evaluated : size.eval env.words with
  | none => simp [Value.eval,interpretation,hm,Expr.eval,evaluated]; exact .failed
  | some n =>
    have covered := fits.sound env.words valid n m evaluated hm
    have same := Sequence.slice_slice (Sequence.ofBytes (env.saved site))
      0 m.toNat 0 n.toNat (by omega)
    simpa [Value.eval,interpretation,hm,Expr.eval,evaluated,
      show (0 : UInt256).toNat = 0 from rfl] using Same.values same

def view? (facts : List Fact) (bytes : Value) : Option (View facts bytes) :=
  match bytes with
  | .saved site size =>
      some ⟨site,size,by
        intro env _
        cases actual : size.eval env.words <;>
          simp only [Value.eval,interpretation,actual,Option.map_none,Option.map_some]
        · exact .failed
        · exact .refl _⟩
  | .slice (.saved site width) (.lit origin) size =>
      if checked : origin = 0 ∧ ByteQuery.scalarTotal width = true then
        match fits? facts size width with
        | some fits => some ⟨site,size,by
            rcases checked with ⟨rfl,total⟩
            exact slice_same facts site width size total fits⟩
        | none => none
      else none
  | _ => none

private theorem same_symm {left right : Option Sequence} (same : Same left right) :
    Same right left := by
  cases same with
  | failed => exact .failed
  | values equal => exact .values ⟨equal.1.symm,fun i => (equal.2 i).symm⟩

/-- Two query widths may differ while their observed prefixes are identical.
    Both width bounds and all removed evaluations are checked independently;
    merely seeing the same saved site never proves this equality. -/
structure Agreement (facts : List Fact) (left right : Value) : Type where
  sound : ∀ env, FactsHold env.words facts → Same (left.eval env) (right.eval env)

def same? (facts : List Fact) (left right : Value) : Option (Agreement facts left right) :=
  if equal : left = right then
    some ⟨by intro _ _; rw [equal]; exact .refl _⟩
  else
    match view? facts left,view? facts right with
    | some first,some last =>
        if checked : first.site = last.site ∧
            Slices.scalar facts first.size = Slices.scalar facts last.size then
          some ⟨by
            intro env valid
            have sizes := normalized_equal env.words facts valid first.size last.size checked.2
            have second := last.sound env valid
            have result := first.sound env valid
            rw [interpretation,checked.1,sizes] at result
            exact result.trans (same_symm second)⟩
        else none
    | _,_ => none

end Decompiler.Reading.ByteCanonical.CapturedPrefixes
