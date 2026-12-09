import Decompiler.Memory.ByteNormalize
import Decompiler.Memory.ByteAccess

namespace Decompiler.MemoryBytes.ByteCall

open EvmSemantics

/-- A completed call wrote an unknown-length prefix of this capacity. The
    surrounding caller memory may be completely unknown. Each length is an
    actual RETURNDATASIZE sample of this immutable result, not a synthetic
    expression or a later call's live return buffer. -/
structure ReturnedWindow where
  site : Nat
  start : Expr
  capacity : Expr
  lengths : List Expr := []
  deriving Repr, DecidableEq, Inhabited

/-- Recover only a query wholly contained in both the output capacity and
    a proven lower bound on the returned length. The result is a checked
    slice of the original call snapshot. This works for arbitrary offsets
    and symbolic lengths; no ABI, selector or word-width special case exists. -/
def ReturnedWindow.query (window : ReturnedWindow) (facts : List Fact)
    (start size : Expr) : Option Value := do
  let offset ← ByteNormalize.distanceUnder facts window.start start
  guard (ByteNormalize.withinUnder facts offset size window.capacity)
  guard (window.lengths.any (ByteNormalize.withinUnder facts offset size))
  return .source .returndata window.site (numeral offset) size

def resolve (windows : List ReturnedWindow) (facts : List Fact)
    (start size : Expr) : Option Value :=
  windows.findSome? fun window => window.query facts start size

/-- An uncertain overlapping write invalidates the whole prefix region.
    Keeping a short-return old tail would require another reaching definition;
    this domain never fills that unknown tail with invented zero bytes. -/
def erase (windows : List ReturnedWindow) (facts : List Fact)
    (start size : Expr) : List ReturnedWindow :=
  if size == numeral 0 then windows else
    windows.filter fun window =>
      ByteNormalize.disjointUnder facts window.start window.capacity start size

def observeLength (windows : List ReturnedWindow) (site : Nat)
    (length : Expr) : List ReturnedWindow :=
  windows.map fun window => if window.site == site then
    {window with lengths := (length :: window.lengths.filter (· != length)).take 8}
  else window

/-- Reusing a scalar producer retires its old coordinate, or only its old
    length witness when the region coordinates themselves remain stable. -/
def retire (windows : List ReturnedWindow) (producer : Nat) : List ReturnedWindow :=
  windows.filterMap fun window =>
    if CompletedStore.mentions producer window.start ||
        CompletedStore.mentions producer window.capacity then none
    else some {window with lengths := window.lengths.filter (!CompletedStore.mentions producer ·)}

/-- Entry parameters are rebound by the actual edge. An inherited prefix
    cannot retain an old visit's coordinate or length under the same name. -/
def retireEntry (windows : List ReturnedWindow) (pc : Nat) : List ReturnedWindow :=
  windows.filterMap fun window =>
    if CompletedStore.mentionsRange pc (pc+1) window.start ||
        CompletedStore.mentionsRange pc (pc+1) window.capacity then none
    else some {window with lengths := window.lengths.filter (fun expression =>
      !CompletedStore.mentionsRange pc (pc+1) expression)}

end Decompiler.MemoryBytes.ByteCall
