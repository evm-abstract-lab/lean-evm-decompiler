import Decompiler.Memory.ByteNormalizeFacts

namespace Decompiler.MemoryBytes

open EvmSemantics

/-- Region values read exactly one frozen binding and their scalar width.
    In particular, no source-PC capture, live memory, or current returndata
    lookup participates in this evaluation. -/
theorem Value.region_eval {env : Environment} {reference : RegionRef}
    {size : Expr} {width : UInt256} (actual : size.eval env.words = some width) :
    (Value.region reference size).eval env =
      some ((Sequence.ofBytes (env.regionVersions reference)).slice 0 width.toNat) := by
  simp [Value.eval,actual]

@[simp] theorem Value.region_savedSites (reference : RegionRef) (size : Expr) :
    (Value.region reference size).savedSites = [] := rfl

@[simp] theorem Value.region_sourceSites (reference : RegionRef) (size : Expr) :
    (Value.region reference size).sourceSites = [] := rfl

@[simp] theorem Value.region_regionRefs (reference : RegionRef) (size : Expr) :
    (Value.region reference size).regionRefs = [reference] := rfl

/-- Scalar renaming cannot change which region versions an expression reads. -/
theorem Value.substitute_regionRefs (bind : SSA.Ref → Option Expr) (value : Value) :
    (value.substitute bind).regionRefs = value.regionRefs := by
  induction value <;> simp_all only [Value.substitute,Value.regionRefs]

/-- Materializing one successful incoming expression freezes its padded
    sequence. The tuple binder may use this law after evaluating every RHS
    against the old environment, before installing any new region version. -/
theorem Sequence.materialized_equivalent (sequence : Sequence) :
    (Sequence.ofBytes sequence.toBytes).Equivalent sequence := by
  refine ⟨by simp [Sequence.ofBytes],?_⟩
  intro i
  simp

/-- The binding adapter supplies both the sampled bytes and the actual
    incoming extent. Equality of a header/context/slot alone proves neither
    premise. The conclusion preserves every byte, including padded reads. -/
theorem Value.region_of_binding {env : Environment} {reference : RegionRef}
    {size : Expr} {width : UInt256} {sequence : Sequence}
    (binding : env.regionVersions reference = sequence.toBytes)
    (actual : size.eval env.words = some width) (extent : width.toNat = sequence.size) :
    ByteNormalize.Same ((Value.region reference size).eval env) (some sequence) := by
  rw [Value.region_eval actual,binding,extent]
  apply ByteNormalize.Same.values
  have materializedSize : (Sequence.ofBytes sequence.toBytes).size = sequence.size := by
    simp [Sequence.ofBytes]
  have whole : ((Sequence.ofBytes sequence.toBytes).slice 0 sequence.size).Equivalent
      (Sequence.ofBytes sequence.toBytes) := by
    simpa only [materializedSize] using Sequence.slice_whole (Sequence.ofBytes sequence.toBytes)
  exact whole.trans (Sequence.materialized_equivalent sequence)

/-- A consumer slice of the bound region is the same slice of the incoming
    value. Failure of either scalar argument is retained by `Same.slice`;
    the theorem does not turn an unevaluated incoming RHS into a binding. -/
theorem Value.region_slice_of_binding {env : Environment} {reference : RegionRef}
    {size : Expr} {width : UInt256} {sequence : Sequence}
    (binding : env.regionVersions reference = sequence.toBytes)
    (actual : size.eval env.words = some width) (extent : width.toNat = sequence.size)
    (offset count : Expr) :
    ByteNormalize.Same ((Value.slice (.region reference size) offset count).eval env)
      (do return sequence.slice (← offset.eval env.words).toNat (← count.eval env.words).toNat) := by
  exact (Value.region_of_binding binding actual extent).slice _ _

end Decompiler.MemoryBytes
