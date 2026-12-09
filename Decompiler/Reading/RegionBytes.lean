import Decompiler.Memory.ByteRegionPlan
import Decompiler.Reading.ByteText

namespace Decompiler.Reading.RegionBytes

open MemoryBytes

/-- One taken predecessor supplies the complete tuple. Every component is
    evaluated in that predecessor's old environment before any target is
    rebound. Local formatting statements stay inside this lazy arm. -/
structure Arm where
  source : Nat
  values : List RegionEdgeValue
  deriving Repr, Inhabited

structure Tuple where
  references : List RegionRef
  arms : List Arm
  deriving Repr, Inhabited

/-- Refuse duplicate definitions, missing arguments and differing edge sets.
    An omitted incoming edge is not an implicit empty-byte initializer. -/
def group (header : Nat) (phis : List RegionPhiPlan) : Option Tuple := do
  let slots := phis.filter (fun phi => phi.slot.reference.header == header)
  let first ← slots.head?
  let references := slots.map (·.slot.reference)
  guard (references.eraseDups.length == references.length)
  let sources := first.incoming.map (·.source)
  guard (!sources.isEmpty && sources.eraseDups.length == sources.length)
  guard (slots.all fun phi =>
    phi.incoming.length == sources.length &&
      (phi.incoming.map (·.source)).eraseDups.length == sources.length &&
      phi.incoming.all (fun edge => sources.contains edge.source))
  let arms ← sources.mapM fun source => do
    let values ← slots.mapM fun phi => phi.incoming.find? (·.source == source)
    return {source,values : Arm}
  return {references,arms}

private def tuple (values : List String) : String :=
  "(" ++ String.intercalate ", " values ++ ")"

/-- A complex byte argument owns its locals. Two tuple components rendered
    from the same predecessor may use the same local counters; nested value
    blocks prevent either component from capturing its sibling's names. -/
def argument (code : ByteText.Code) : String :=
  if code.lines.isEmpty then code.value else
    "value {\n" ++ String.intercalate "\n"
      ((code.lines.toList ++ ["yield " ++ code.value]).map ("    " ++ ·)) ++ "\n}"

/-- `from` is lazy edge syntax, not a block eagerly run at the header. The
    selected arm reads the predecessor environment; only its final tuple is
    installed. ByteRegionPhi.transfer supplies the executable semantic
    adapter and its separate checked coordinate/width obligations. -/
def render (binding : Tuple) (showValue : RegionEdgeValue → ByteText.Code) : String :=
  let arms := binding.arms.map fun arm =>
    "    from @" ++ toString arm.source ++ ": lazy {\n" ++
      String.intercalate "\n"
        (("yield " ++ tuple (arm.values.map (argument ∘ showValue))).splitOn "\n" |>.map ("        " ++ ·)) ++
      "\n    }"
  tuple (binding.references.map RegionRef.text) ++ " = phi_bytes {\n" ++
    String.intercalate "\n" arms ++ "\n}"

end Decompiler.Reading.RegionBytes
