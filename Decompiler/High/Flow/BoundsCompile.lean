import Decompiler.High.Flow.BranchFacts
import Decompiler.High.Flow.Bounds

namespace Decompiler.High.Flow.Bounds
open EvmSemantics EVM
open Dispatcher (Valid)

/-- The value of an interval transfer can either be an existing operand
    with just a fee checkpoint, or a new evaluated numeric binding. -/
structure Step (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port) where
  args : List Arg
  bind : Bool
  lift : Region src (pc+1) args port → Region src pc slots port

private def maskStep {src pc port} (uniform left : Bool) (mask : UInt256) (arg : Arg) (rest : List Arg)
    (site : Valid src pc .AND none) (cap : rest.length+1 ≤ 1024)
    (fresh : Nat) (free : Fresh fresh rest) (safe : floor port ≤ fresh) :
    let ab := maskArgs left mask arg
    Step src pc (ab.1::ab.2::rest) port := Id.run do
  match h : arg with
  | .bounded id lo hi =>
    let width := mask.toNat.log2 + 1
    if ok : mask.toNat = 2^width-1 ∧ hi ≤ mask.toNat+1 then
      return ⟨.bounded id lo hi::rest,false,fun t => by
        rw [h]
        exact dropMask left mask (.bounded id lo hi) width rest site cap ok.1
          (fun read => Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Arg.bounded_word.mp read).2.2 ok.2)) t⟩
  | .choices id labels =>
    let width := mask.toNat.log2 + 1
    -- A data word may happen to equal a label in one caller, but
    -- remain unknown in another. A shared body must agree on the
    -- assignment and price location. Keep the label rule at a return.
    if uniform && src[pc.toNat+1]? != some 0x56 then
      return ⟨.bounded fresh 0 (mask.toNat+1)::rest,true,recordMask left mask arg rest site cap fresh free safe⟩
    if ok : mask.toNat = 2^width-1 ∧ ∀ n ∈ labels, n ≤ mask.toNat then
      return ⟨.choices id labels::rest,false,fun t => by
        rw [h]
        exact dropMask left mask (.choices id labels) width rest site cap ok.1
          (fun read => ok.2 _ (Arg.choices_word.mp read).2) t⟩
  | _ => pure ()
  return ⟨.bounded fresh 0 (mask.toNat+1)::rest,true,recordMask left mask arg rest site cap fresh free safe⟩

def mask? {src pc port} (slots : List Arg) (site : Valid src pc .AND none)
    (fresh : Nat) (safe : floor port ≤ fresh) (uniform := false) : Option (Step src pc slots port) := do
  match h : slots with
  | .literal _::.literal _::_ => none
  | .literal m::a::rest =>
    if good : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
      return h ▸ maskStep uniform true m a rest site good.1 fresh good.2 safe
    else none
  | a::.literal m::rest =>
    if good : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
      return h ▸ maskStep uniform false m a rest site good.1 fresh good.2 safe
    else none
  | _ => none

/-- Reserve a split for a retained operand in the neighborhood of a
    reciprocal. The test is not used to bypass the checked continuation. -/
inductive Plan (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port) where
  | step (result : Step src pc slots port)
  | guard (continueOnZero : Bool) (branch : Decision src pc slots)
  | split (branch : Decision src pc slots) (caller : List Arg)

private def retained (id : Nat) (rest : List Arg) : Bool :=
  (rest.take 6).any (·.binding == some id)

/-- A retained sign can be one input of a compound overflow test.
    Track copies of the SGT result through a short run of DUPs and other
    comparisons. Only a bitwise consumer suppresses the speculative split.
    A sign passed to a guard helper can still refine the caller. -/
private def combinedSign (src : ByteArray) (start : Nat) : Bool := Id.run do
  let mut flags := [true]
  for i in [:8] do
    let some (op,_) := Fetch.decode src (start+i) | return false
    match op with
    | .Dup k => flags := (flags[k.idx.val]?.getD false)::flags
    | .CompBit .SGT | .CompBit .SLT => flags := false::flags.drop 2
    | .CompBit .AND | .CompBit .OR | .CompBit .XOR => return (flags.take 2).contains true
    | _ => return false
  return false

/-- An SGT against zero may implement absolute value. A split there
    would duplicate both callers. Only suggest a positive range for an
    immediate rejection or for the non-inverted guard helper convention. -/
private def positiveGuard {src} (g : SourceInfo src) (pc : UInt256) : Bool := Id.run do
  if src[(pc+1).toNat]? != some 0x15 then return !combinedSign src (pc+1).toNat
  let some site := ZeroBranch.site? g (pc+1) | return false
  let mut atOp := site.addr.toNat
  for _ in [:48] do
    let some byte := src[atOp]? | return false
    if byte == 0xfd || byte == 0xfe then return true
    if byte == 0x56 || byte == 0x57 || byte == 0 then return false
    atOp := atOp + 1 + pushWidth byte
  return false

/-- A prior bound can precede a sign check. Keep the identity of the
    operand so the guard can intersect both facts on the passing edge. -/
private def numeric : (a : Arg) → Option {id : Nat // a.binding = some id}
  | .local n | .bounded n .. => some ⟨n,rfl⟩
  | _ => none

def recognize {src pc port op} (graph : SourceInfo src) (slots : List Arg)
    (site : Valid src pc op none) (fresh : Nat) (safe : floor port ≤ fresh) :
    Option (Plan src pc slots port) := do
  guard (!graph.ratios.tests.isEmpty)
  match ho : op with
  | .CompBit .SGT =>
    match hs : slots with
    | a::.literal z::rest =>
      let ⟨id,name⟩ ← numeric a
      if ok : z = 0 ∧ rest.length+1 ≤ 1024 then
        guard (retained id rest && positiveGuard graph pc)
        return .guard false (by
          rw [hs,ok.1]
          exact decideAt (binaryRule .sgt) (by rw [ho] at site; exact site) _ _ rest rfl ok.2 rfl
            (positive a id name))
      else none
    | _ => none
  | .CompBit .LT =>
    match hs : slots with
    | a::.literal n::rest =>
      let ⟨id,name⟩ ← numeric a
      guard (n.toNat == half && retained id rest)
      if ok : rest.length+1 ≤ 1024 then
        return .guard false (hs ▸ decideAt (binaryRule .lt) (by rw [ho] at site; exact site) _ _ rest rfl ok rfl
          (unsignedBelow a id name n))
      else none
    | _ => none
  | .CompBit .SHR =>
    match hs : slots with
    | .literal shift::a::rest =>
      let ⟨id,name⟩ ← numeric a
      guard (retained id rest)
      if ok : shift = 255 ∧ rest.length+1 ≤ 1024 then
        return .guard true (by
          rw [hs,ok.1]
          exact decideAt (binaryRule .shr) (by rw [ho] at site; exact site) _ _ rest rfl ok.2 rfl
            (highBit a id name))
      else none
    | _ => none
  | .CompBit .SLT =>
    match hs : slots with
    | .bounded id lo hi::.literal n::rest =>
      if ok : rest.length+1 ≤ 1024 ∧ hi ≤ half ∧ n.toNat < half then
        guard (graph.ratios.tests.contains pc.toNat)
        let _::caller := rest.dropWhile (·.binding != some id) | none
        return .split (hs ▸ decideAt (binaryRule .slt) (by rw [ho] at site; exact site) _ _ rest rfl ok.1 rfl
          (below id lo hi n ok.2.1 ok.2.2)) caller
      else none
    | _ => none
  | .StopArith .SDIV =>
    match hs : slots with
    | a::b::rest =>
      guard (a.binding.isSome || b.binding.isSome)
      if ok : rest.length+1 ≤ 1024 ∧ (interval a).2 ≤ half ∧ 0 < (interval b).1 ∧
          (interval b).2 ≤ half ∧ Fresh fresh rest then
        let r := divisionRange a b
        return .step ⟨.bounded fresh r.1 r.2::rest,true,fun tail => by
          rw [hs]
          exact quotient a b rest (by rw [ho] at site; exact site) ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1
            fresh ok.2.2.2.2 safe tail⟩
      else none
    | _ => none
  | _ => none

/-- A short arm which only rearranges already evaluated words may
    preserve tighter bounds than the context graph. These are proposals.
    Each arrival separately proves the range and the captured suffix. -/
private def route (src : ByteArray) (start target : Nat) (args : List Arg) : Option (List Arg) := do
  let mut pc := start
  let mut stack := args
  for _ in [:13] do
    if pc == target then return stack
    let (op,imm) ← Fetch.decode src pc
    match op with
    | .Push p =>
      let ⟨(value,width),_⟩ ← pushInput? p imm
      stack := .literal value::stack
      pc := pc+width
    | .Dup k =>
      let v ← stack[k.idx.val]?
      stack := v::stack
      pc := pc+1
    | .Swap k =>
      stack ← stack.exchange 0 (k.idx.val+1)
      pc := pc+1
    | .StackMemFlow .POP =>
      let _::rest := stack | none
      stack := rest
      pc := pc+1
    | .StackMemFlow .JUMP =>
      let .literal dest::rest := stack | none
      stack := rest
      pc := dest.toNat
    | .StackMemFlow .JUMPDEST => pc := pc+1
    | _ => return ← none
  none

private def common : List Arg → List Arg → Nat
  | x::xs,y::ys => if BranchFacts.unchanged x y then 1 + common xs ys else 0
  | _,_ => 0

private def range (targets : IR.Targets) (a b : Arg) : Arg :=
  if let .literal v := a then
    if targets.accepts v.toNat && a == b then a else bound
  else bound
where
  bound :=
    let x := Bounds.interval a
    let y := Bounds.interval b
    let lo := min x.1 y.1
    let hi := max x.2 y.2
    if 0 < lo || hi < UInt256.size then .bounded 0 lo hi else .local 0

def resultHint {src pc slots} (graph : SourceInfo src) (d : Decision src pc slots)
    (target : Nat) (guessed : List Arg) : Option (List Arg × List Arg × Nat) := do
  let yes ← route src d.addr.toNat target d.yesArgs
  let no ← route src (d.jumpPC+1).toNat target d.noArgs
  guard (yes.length == no.length && yes.length == guessed.length)
  let kept := common yes.reverse no.reverse
  let n := yes.length-kept
  let head := (yes.take n).zipWith (range graph.targets) (no.take n)
  return (head,BranchFacts.merge yes no,kept)

end Decompiler.High.Flow.Bounds
