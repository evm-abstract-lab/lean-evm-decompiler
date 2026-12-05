import Decompiler.Failure
import Decompiler.Dispatch
import Decompiler.Target

namespace Decompiler

/-- A stack destination always has an open, operand-checked alternative. -/
inductive BranchOperand where
  | literal (width : Nat)
  | computed (producer : Array Instr)
  | stack
  deriving DecidableEq, Repr, Inhabited

def BranchOperand.bytes : BranchOperand → Nat
  | .literal w => w + 1
  | .computed code => codeSize code.toList
  | .stack => 0

def BranchOperand.push (target : Nat) : BranchOperand → Option (Array Instr)
  | .stack => some #[]
  | .computed code => if (Target.result code).map (·.toNat) = some target then some code else none
  | .literal width =>
    if width ≤ 32 ∧ target < 256 ^ width then
      let i := pushAddress width target
      if i.pushedValue = target then some #[i] else none
    else none

theorem BranchOperand.literal_value {width target : Nat} {ops : Array Instr}
    (h : (BranchOperand.literal width).push target = some ops) :
    ops = #[pushAddress width target] ∧ (pushAddress width target).pushedValue = target := by
  by_cases w : width ≤ 32 ∧ target < 256 ^ width
  · by_cases v : (pushAddress width target).pushedValue = target
    · simp [push,w,v] at h
      exact ⟨h.symm,v⟩
    · simp [push,w,v] at h
  · simp [push,w] at h

theorem BranchOperand.computed_value {code ops : Array Instr} {target : Nat}
    (h : (BranchOperand.computed code).push target = some ops) (tail : List EvmSemantics.UInt256) :
    ∃ w, w.toNat = target ∧ Target.run ops.toList tail = some (w :: tail) := by
  cases cert : Target.result code with
  | none => simp [push,cert] at h
  | some w =>
    by_cases value : w.toNat = target
    · simp [push,cert,value] at h
      subst ops
      exact ⟨w,value,Target.result_sound cert tail⟩
    · simp [push,cert,value] at h

/-- A relocated display copy always enters the original label with its source
    PC. Only closed, terminating tails are eligible. -/
structure TailCopy where
  target : Nat
  code : Array Instr
  deriving DecidableEq, Repr, Inhabited

def TailCopy.closed (c : TailCopy) : Bool :=
  c.code.size ≥ 2 && c.code[0]? == some (op 0x5b) &&
    (c.code.back?).any (fun i => (HaltOp.decode? i.opcode).isSome) &&
    (c.code.extract 1 (c.code.size-1)).all SSA.straight

structure StateCase where
  pc : Nat
  code : Array Instr
  dispatch : DispatchInfo := {}
  deriving DecidableEq, Repr, Inhabited

def StateCase.wellFormed (c : StateCase) : Bool :=
  !c.code.isEmpty && (c.code.extract 0 (c.code.size-1)).toList.zipIdx.all fun (i,n) =>
    SSA.straight i || (n == 0 && i == op 0x5b)

def StateCase.literalDest (c : StateCase) : Option Nat := do
  guard (c.code.size ≥ 2)
  let push ← c.code[c.code.size-2]?
  guard (push == op 0x5f || push.pushSize?.isSome)
  return push.pushedValue

def StateCase.fallthrough (c : StateCase) := c.code.foldl (fun pc i => pc+i.size) c.pc

def StateCase.successors (c : StateCase) : Option (List Nat) := do
  let last ← c.code.back?
  match last.opcode with
  | 0x56 => return [← c.literalDest]
  | 0x57 => return [← c.literalDest,c.fallthrough]
  | _ => return if SSA.boundaryAfter last then [] else [c.fallthrough]

/-- In a split ring each block has exactly one internal normal successor.
    All other exits remain explicit. No unbounded dynamic transfer may be used
    to erase an entry dispatch. -/
def ringEdge (cases : Array StateCase) (pcs : List Nat) (from_ to : Nat) : Bool := Id.run do
  let some c := cases.find? (·.pc == from_) | return false
  let some dests := c.successors | return false
  if let some target := c.literalDest then
    if c.code.back?.any (fun i => i.opcode == 0x56 || i.opcode == 0x57) && pcs.contains target then
      if !(cases.find? (·.pc == target)).any (fun d => d.code[0]? == some (op 0x5b)) then return false
  return (dests.filter pcs.contains).eraseDups == [to]

def validRing (cases : Array StateCase) (pcs : List Nat) : Bool :=
  pcs.length ≥ 2 && pcs.length ≤ 8 && pcs.eraseDups == pcs &&
    (pcs.zip (pcs.drop 1 ++ pcs.take 1)).all fun (a,b) => ringEdge cases pcs a b

theorem validRing_edge {cs : Array StateCase} {pcs : List Nat} (h : validRing cs pcs = true)
    {a b : Nat} (edge : (a,b) ∈ pcs.zip (pcs.drop 1 ++ pcs.take 1)) : ringEdge cs pcs a b = true := by
  simp only [validRing, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 (a,b) edge

structure WordCase where
  literal : Instr
  targetWidth : Nat
  dest : Nat
  deriving DecidableEq, Repr, Inhabited

def WordCase.size (c : WordCase) : Nat := c.literal.size+c.targetWidth+4

/-- Cases are ordered, including repeated keys. The default continues immediately
    after the last comparison, with the original stack. -/
def selectWord (cases : List WordCase) (operand : Nat) : Option Nat :=
  (cases.find? (fun c => c.literal.pushedValue == operand)).map (·.dest)

theorem selectWord_cons (c : WordCase) (cs : List WordCase) (operand : Nat) :
    selectWord (c::cs) operand = if c.literal.pushedValue == operand then some c.dest else selectWord cs operand := by
  by_cases h : c.literal.pushedValue = operand <;> simp [selectWord,h]

/-- Regions retain physical source labels, including labels nested in a branch.
    Entering such a label resumes there with the incoming EVM stack. -/
inductive Region where
  | payloadCases (sites : List (Nat × List (List UInt8))) (body : Region)
  | ops (code : Array Instr)
  | seq (left right : Region)
  | switchWord (depth : Nat) (cases : Array WordCase)
  | splitCycle (cases : Array StateCase) (order : List Nat)
  | dispatcher (cases : Array StateCase)
  | cloneJump (conditional : Bool) (width : Nat) (copy : TailCopy)
  | computedJump (conditional : Bool) (producer : Array Instr) (dest : Nat)
  | jump (conditional : Bool) (width dest : Nat)
  | indirect (conditional : Bool) (cases : DispatchInfo)
  | sharedGuard (width : Nat) (copy : TailCopy)
  | failPath (operand : BranchOperand) (failure : Region)
  | require_ (operand : BranchOperand) (failure : Array Instr)
  | single (operand : BranchOperand) (onZero : Region)
  | diamond (operand : BranchOperand) (endWidth : Nat) (onZero onNonzero : Region)
  | preLoop (test : Array Instr) (operand : BranchOperand) (backWidth : Nat) (body : Region)
  | postLoop (operand : BranchOperand) (body : Region)
  deriving Repr, DecidableEq, Inhabited

def instrBytes (xs : Array Instr) : Nat := xs.foldl (fun n i => n + i.size) 0

def Region.size : Region → Nat
  | .payloadCases _ body => body.size
  | .ops xs => instrBytes xs
  | .seq x y => x.size + y.size
  | .switchWord _ cs => cs.foldl (fun n c => n+c.size) 0
  | .splitCycle cs _ | .dispatcher cs => cs.foldl (fun n c => n+instrBytes c.code) 0
  | .cloneJump _ w _ | .jump _ w _ => w + 2
  | .computedJump _ code _ => codeSize code.toList + 1
  | .indirect .. => 1
  | .sharedGuard w _ => w+2
  | .failPath k fail => k.bytes+1+fail.size
  | .require_ k fail => k.bytes + 1 + instrBytes fail + 1
  | .single k body => k.bytes + 1 + body.size
  | .diamond k w no yes => k.bytes + 1 + no.size + w + 2 + 1 + yes.size
  | .preLoop test k w body => 1 + instrBytes test + k.bytes + 1 + body.size + w + 2
  | .postLoop k body => 1 + body.size + k.bytes + 1

structure Encoding where
  ops : Array Instr := #[]
  /-- These labels must exist at physical instruction boundaries in this image. -/
  targets : Array Nat := #[]
  dispatch : Array (Nat × DispatchInfo) := #[]
  copies : Array TailCopy := #[]

private def Encoding.append (a b : Encoding) : Encoding :=
  ⟨a.ops ++ b.ops, a.targets ++ b.targets, a.dispatch ++ b.dispatch,a.copies ++ b.copies⟩

private instance : Append Encoding := ⟨Encoding.append⟩

private def jumpEncoding (pc : Nat) (k : BranchOperand) (conditional : Bool)
    (target : Nat) : Option Encoding := do
  let push ← k.push target
  return ⟨push.push (op (if conditional then 0x57 else 0x56)), #[target],
    #[(pc+k.bytes, ⟨[target],[]⟩)], #[]⟩

/-- Each constructor builds its own branch targets from its child extents.
    Candidate lists never replace an indirect operand, even with one case. -/
private def offsets (pc : Nat) (ops : Array Instr) : Std.HashMap Nat Nat := Id.run do
  let mut pos := pc
  let mut result : Std.HashMap Nat Nat := {}
  for (i,n) in ops.toList.zipIdx do
    result := result.insert pos n
    pos := pos+i.size
  return result

private def encodeCases (pc : Nat) (cs : Array StateCase) : Option Encoding := do
    guard (!cs.isEmpty)
    let mut pos := pc
    let mut enc : Encoding := {}
    for c in cs do
      guard (c.pc == pos && c.wellFormed)
      let last ← c.code.back?
      pos := pos+instrBytes c.code
      let choices := if last.opcode == 0x56 || last.opcode == 0x57 then #[(pos-last.size,c.dispatch)] else #[]
      enc := enc ++ ⟨c.code,#[],choices,#[]⟩
    return enc

private def checkedExtent (r : Region) : Option Encoding → Option Encoding
  | some e => if instrBytes e.ops = r.size then some e else none
  | none => none

private theorem checkedExtent_sound {r : Region} {p : Option Encoding} {e : Encoding}
    (ok : checkedExtent r p = some e) : instrBytes e.ops = r.size := by
  cases p with
  | none => simp [checkedExtent] at ok
  | some enc =>
    by_cases h : instrBytes enc.ops = r.size <;> simp [checkedExtent, h] at ok
    subst e
    exact h

def Region.encode (pc : Nat) (r : Region) : Option Encoding := checkedExtent r <| match r with
  | .payloadCases sites body => do
    let e ← body.encode pc
    let index := offsets pc e.ops
    guard (sites.all fun (site,_) => (index[site]?.bind (e.ops[·]?)) == some (op 0xfd))
    return e
  | .ops xs => some ⟨xs, #[], #[], #[]⟩
  | .seq a b => do return (← a.encode pc) ++ (← b.encode (pc+a.size))
  | .sharedGuard width copy => do
    guard (Failure.closed copy.target copy.code)
    let e ← jumpEncoding pc (.literal width) true copy.target
    return {e with copies := #[copy]}
  | .failPath k failure => do
    let failPC := pc+k.bytes+1
    let f ← failure.encode failPC
    guard (Failure.closed failPC f.ops)
    return (← jumpEncoding pc k true (failPC+failure.size)) ++ f
  | .cloneJump cond width copy => do
    guard copy.closed
    let e ← jumpEncoding pc (.literal width) cond copy.target
    return {e with copies := #[copy]}
  | .switchWord depth cases => do
    guard (depth < 16 && !cases.isEmpty)
    let mut pos := pc
    let mut enc : Encoding := {}
    for c in cases do
      guard (c.literal == op 0x5f || c.literal.pushSize?.isSome)
      let test := #[op (UInt8.ofNat (0x80+depth)), c.literal, op 0x14]
      let edge ← jumpEncoding (pos+instrBytes test) (.literal c.targetWidth) true c.dest
      enc := enc ++ ⟨test,#[],#[],#[]⟩ ++ edge
      pos := pos+c.size
    return enc
  | .splitCycle cs pcs => do
    guard (validRing cs pcs)
    encodeCases pc cs
  | .dispatcher cs => encodeCases pc cs
  | .computedJump cond producerCode target => jumpEncoding pc (.computed producerCode) cond target
  | .jump conditional width dest => jumpEncoding pc (.literal width) conditional dest
  | .indirect cond cases =>
    some ⟨#[op (if cond then 0x57 else 0x56)], #[], #[(pc, cases)], #[]⟩
  | .require_ k fail => do
    guard (fail.all SSA.straight)
    let endPC := pc + k.bytes + 1 + instrBytes fail + 1
    return (← jumpEncoding pc k true endPC) ++ ⟨fail.push (op 0xfd), #[], #[], #[]⟩
  | .single k body => do
    let bodyPC := pc+k.bytes+1
    return (← jumpEncoding pc k true (bodyPC+body.size)) ++ (← body.encode bodyPC)
  | .diamond k w no yes => do
    let noPC := pc+k.bytes+1
    let skipPC := noPC+no.size
    let yesPC := skipPC+w+2
    return (← jumpEncoding pc k true yesPC) ++ (← no.encode noPC) ++
      (← jumpEncoding skipPC (.literal w) false (yesPC+1+yes.size)) ++
      ⟨#[op 0x5b], #[], #[], #[]⟩ ++ (← yes.encode (yesPC+1))
  | .preLoop test k w body => do
    guard (test.all SSA.straight)
    let branchPC := pc+1+instrBytes test
    let bodyPC := branchPC+k.bytes+1
    let backPC := bodyPC+body.size
    return ⟨#[op 0x5b] ++ test, #[], #[], #[]⟩ ++
      (← jumpEncoding branchPC k true (backPC+w+2)) ++ (← body.encode bodyPC) ++
      (← jumpEncoding backPC (.literal w) false pc)
  | .postLoop k body => do
    return ⟨#[op 0x5b], #[], #[], #[]⟩ ++ (← body.encode (pc+1)) ++
      (← jumpEncoding (pc+1+body.size) k true pc)

theorem Region.encode_extent {pc : Nat} {r : Region} {e : Encoding} (h : r.encode pc = some e) :
    instrBytes e.ops = r.size := by
  cases r <;> rw [Region.encode] at h <;> exact checkedExtent_sound h

def Region.payloads : Region → List (Nat × List (List UInt8))
  | .payloadCases sites body => sites ++ body.payloads
  | .seq a b | .diamond _ _ a b => a.payloads ++ b.payloads
  | .failPath _ b | .single _ b | .preLoop _ _ _ b | .postLoop _ b => b.payloads
  | _ => []

def Encoding.labels (pc : Nat) (ops : Array Instr) : Std.HashSet Nat := Id.run do
  let mut labels := {}
  let mut offset := pc
  for i in ops do
    if i.opcode == 0x5b then labels := labels.insert offset
    offset := offset+i.size
  return labels

def TailCopy.agrees (ops : Array Instr) (index : Std.HashMap Nat Nat) (c : TailCopy) : Bool :=
  (index[c.target]?).any fun n => decide (ops.extract n (n+c.code.size) = c.code)

theorem TailCopy.matches_source {ops : Array Instr} {index : Std.HashMap Nat Nat} {c : TailCopy}
    (ok : c.agrees ops index = true) :
    ∃ n, index[c.target]? = some n ∧ ops.extract n (n+c.code.size) = c.code := by
  unfold TailCopy.agrees at ok
  cases h : index[c.target]? <;> simp_all

/-- A region which names a missing label or a PUSH data byte cannot be installed. -/
def Encoding.checkedCode (pc : Nat) (enc : Encoding) : Option (List Instr) := do
  guard (decode (enc.ops.toList.flatMap Instr.encode) = enc.ops.toList)
  let labels := Encoding.labels pc enc.ops
  guard (enc.targets.all labels.contains)
  guard (enc.dispatch.all fun (_,info) => info.targets.all labels.contains &&
    info.arms.all (fun arm => arm.targets.all labels.contains))
  if !enc.copies.isEmpty then
    let index := offsets pc enc.ops
    guard (enc.copies.all (TailCopy.agrees enc.ops index))
  return enc.ops.toList

def Region.lower (pc : Nat) (r : Region) : Option (List Instr) := do
  (← r.encode pc).checkedCode pc

theorem Region.lower_decoded (pc : Nat) (bytes : List UInt8) :
    (Region.ops (decode bytes).toArray).lower pc = some (decode bytes) := by
  simp [Region.lower, Region.encode, checkedExtent, Region.size, Encoding.checkedCode, guard, decode_encode]

end Decompiler
