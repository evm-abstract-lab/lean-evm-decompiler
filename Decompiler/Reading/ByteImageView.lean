import Decompiler.Memory.ByteRegionPatch

namespace Decompiler.Reading.ByteImageView

open EvmSemantics MemoryBytes

/-- A compact spelling of one existing immutable image update. This is a
    reading view, not a new executable instruction or a write to live RAM.
    Linear images use natural addresses; word mode wraps only word starts. -/
structure Write where
  previous : Value
  start : Expr
  words : Bool
  data : Value

def Write.value (write : Write) : Value :=
  .imageWrite write.previous write.start write.words write.data

/-- Operands and the word-width check keep the existing evaluation order.
    In particular, an invalid earlier word image fails before a later image
    producer can be evaluated. Even an empty write retains the exact extent
    specified by Sequence.imageWrite; this view does not simplify it away. -/
def Write.eval (write : Write) (env : Environment) : Option Sequence := do
  let previous ← write.previous.eval env
  let start ← write.start.eval env.words
  let data ← write.data.eval env
  guard (!write.words || data.size % 32 == 0)
  return previous.imageWrite start.toNat write.words data

theorem Write.eval_value (write : Write) (env : Environment) :
    write.eval env = write.value.eval env := rfl

/-- A finite local patch, with no assumption that the new write is disjoint,
    contained, or non-wrapping as a machine word. `base` and `point` become
    natural memory addresses. Bytes outside the supplied previous value are
    zero in this local image only; nothing is asserted about adjacent RAM. -/
structure Patch where
  previous : Value
  base : Expr
  size : Expr
  point : Expr
  data : Value

def Patch.value (patch : Patch) : Value :=
  ByteRegionPatch.value patch.previous patch.base patch.size patch.point patch.data

/-- The outer query words are evaluated first, as in Value.imageSlice.
    Repeating the same pure base expression is unnecessary, but none of its
    failures, the previous producer, or the new producer may be dropped. -/
def Patch.eval (patch : Patch) (env : Environment) : Option Sequence := do
  let base ← patch.base.eval env.words
  let size ← patch.size.eval env.words
  let previous ← patch.previous.eval env
  let point ← patch.point.eval env.words
  let data ← patch.data.eval env
  return (((Sequence.zero 0).imageWrite base.toNat false previous).imageWrite
    point.toNat false data).slice base.toNat size.toNat

theorem Patch.eval_value (patch : Patch) (env : Environment) :
    patch.eval env = patch.value.eval env := by
  cases base : patch.base.eval env.words <;>
    simp [Patch.eval,Patch.value,ByteRegionPatch.value,Value.eval,base,guard,Option.bind_assoc]

structure PatchView (input : Value) where
  patch : Patch
  exact : patch.value = input

/-- Match the exact local-patch constructor shape. Equal-looking printed
    addresses, arithmetic guesses, or a shared header name are insufficient. -/
def patch? : (input : Value) → Option (PatchView input)
  | .imageSlice (.imageWrite (.imageWrite .empty base false previous) point false data) start size =>
    if same : base = start then
      some ⟨⟨previous,base,size,point,data⟩,by cases same; rfl⟩
    else none
  | _ => none

/-- The compact patch spelling denotes the original Value, including failed
    scalar/source evaluation and every padded or overlapping output byte. -/
theorem PatchView.eval_input {input : Value} (view : PatchView input) (env : Environment) :
    view.patch.eval env = input.eval env := by
  rw [Patch.eval_value,view.exact]

end Decompiler.Reading.ByteImageView
