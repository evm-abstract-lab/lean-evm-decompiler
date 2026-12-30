import Decompiler.High.Flow.Candidates

/-!
Hints for a chain of guarded arithmetic updates. A forward branch can
skip a balanced sequence of scalar operations and stack shuffles. A
signed normalization may also return to its own entry with a narrower
argument. These hints select cuts only. The checked walk still builds
both arms, charges all instructions and discharges every transfer.
-/
namespace Decompiler.High.Flow.BranchSeries
open EvmSemantics EVM

structure Hint where
  start : Nat
  finish : Nat
  spans : List (Nat × Nat × Nat)
  localTests : Std.HashSet Nat
  keepInline : Std.HashSet Nat

/-- Find a forward branch over a stack-balanced sequence of shuffles
    and scalar operations. A DUP leaves its source slot unchanged. -/
private def spans (src : ByteArray) (targets : IR.Targets) : List (Nat × Nat × Nat) := Id.run do
  let mut out := []
  let mut pc := 0
  for _ in [:src.size] do
    let some b := src[pc]? | break
    let pos := pc
    pc := pc + pushWidth b + 1
    if pushWidth b == 0 || src[pc]? != some 0x57 then continue
    let some (.Push _,some (dest,_)) := Fetch.decode src pos | continue
    let target := dest.toNat
    if target ≤ pc+1 || target > pc+64 || !targets.accepts target then continue
    let mut next := pc+1
    let mut removed := 0
    let mut added := 0
    let mut affected := 0
    for _ in [:24] do
      if next ≥ target then break
      let some (op,_) := Fetch.decode src next | break
      let some byte := src[next]? | break
      unless (1 ≤ byte && byte ≤ 0x1d) || byte == 0x50 || (0x5f ≤ byte && byte ≤ 0x9f) do break
      let touched := if 0x80 ≤ byte && byte < 0x90 then 0 else op.popArity
      affected := max affected (removed+touched-added)
      removed := removed + op.popArity
      added := added + op.pushArity
      next := next + 1 + pushWidth byte
    if next == target && removed == added then
      out := (pc,target,affected)::out
  return out

/-- A zero key slot is a wildcard for Context.Index.lookup. The common
    suffix is a candidate capture that compileAt must verify. -/
def localPlans (sites : List (Nat × Nat × Nat)) (observed : Nat → Nat → Bool) :
    Context.Plans := Id.run do
  let mut contexts : Context.Plans := {}
  for h in [1:129] do
    let key := List.replicate (h+2) 0
    let words := List.replicate h none
    for (pc,dest,n) in sites do
      if n ≤ h && observed dest h then
        contexts := contexts.insert (pc,key) (⟨dest,words⟩,h-n)
  return contexts

/-- Follow a series of branches that each skip a short computation
    affecting only the top word. Stack equality is proved by compileAt. -/
private def chain (src : ByteArray) (sites : List (Nat × Nat × Nat)) : Option (Nat × Nat) := Id.run do
  let mut dests : Std.HashMap Nat Nat := {}
  for (jump,after,depth) in sites do
    if depth == 1 then dests := dests.insert jump after
  let mut pc := 0
  let mut head := 0
  let mut prev := 0
  let mut count := 0
  let mut start := 0
  let mut result := none
  for _ in [:src.size] do
    let some byte := src[pc]? | break
    if byte == 0x5b then head := pc
    if let some next := dests[pc]? then
      if head != prev then
        start := head
        count := 0
      prev := next
      count := count+1
      if count ≥ 16 then result := some (start,next)
    pc := pc + 1 + pushWidth byte
  return result

/-- Keep the repeated comparison inline. Splitting there could forget
    the nonnegative result of the preceding checked subtraction. -/
private def negations (src : ByteArray) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  let mut pc := 0
  let mut last := 0
  for _ in [:src.size] do
    let some b := src[pc]? | break
    if b == 0x5b then last := pc
    if b == 0x57 && (Context.negatedReturn? src pc).isSome then out := out.insert last
    pc := pc+1+pushWidth b
  return out

/-- Analyze only decoded instruction starts. Keep the signed entry
    within its calling region and split at the long arithmetic chain. -/
def recognize (src : ByteArray) (targets : IR.Targets) : Option Hint := do
  let keepInline := negations src
  guard (!keepInline.isEmpty)
  let sites := spans src targets
  let (start,finish) ← chain src sites
  let localTests := sites.foldl (fun (t : Std.HashSet Nat) a =>
    if a.2.2 == 1 then t.insert a.1 else t) {}
  return ⟨start,finish,sites,localTests,keepInline⟩

def successors (hint : Hint) (src : ByteArray) (next : List Nat) (n fall : Nat) : List Nat :=
  let ret := next[2]?.getD 0
  let jump := fall-1
  let nested := ret > 0 && Context.negatedReturn? src jump == some (UInt256.ofNat (ret-1))
  if nested || hint.localTests.contains jump then [n]
  else if Context.splitStatus src jump n then [fall] else [n,fall]

end Decompiler.High.Flow.BranchSeries
