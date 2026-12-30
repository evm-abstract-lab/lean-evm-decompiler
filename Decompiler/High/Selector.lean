import Decompiler.High.Dispatcher

/-!
Verified source-side routing for linear selector tables. The legacy
extractor uses unsigned division and masking. We recognize the operations
and their exact operands, including the physical PUSH widths. A recognized
table is navigation evidence only. The selected continuation still needs
a high-language simulation before any whole-program result can be emitted.
-/
namespace Decompiler.High.Selector
open DecompilerBase.Structured DecompilerBase.Formal EvmSemantics EVM Dispatcher

/-- The effective input to CALLDATALOAD, including its zero padding. -/
def calldata0 (data : ByteArray) : UInt256 :=
  UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (MachineState.readPadded data 0 32))

def extract (data : ByteArray) : UInt256 :=
  UInt256.land 0xffffffff (calldata0 data / UInt256.ofNat (2^224))

/-- The masked division extracts the high 32 bits of the loaded 256 bits.
    This also fixes byte order for comparisons with the PUSH4 constants. -/
theorem extract_high (data : ByteArray) :
    (extract data).toNat = (calldata0 data).toNat / 2^224 := by
  let x := (calldata0 data).toNat
  have bound : x / 2^224 < 2^32 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^224)).2 (calldata0 data).val.isLt
  change (((2^32 - 1) &&& (x / 2^224)) % UInt256.size) = x / 2^224
  rw [Nat.and_comm,Nat.and_two_pow_sub_one_of_lt_two_pow bound,
    Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide : 2^32 < UInt256.size))]

/-- Only the widths are variable. Header validity checks all three
    immediates against their intended values at their computed positions. -/
private structure Header where
  offWidth : Fin 32
  divWidth : Fin 32
  maskWidth : Fin 32

private def Header.off (h : Header) : Push := ⟨h.offWidth,0⟩
private def Header.divisor (h : Header) : Push := ⟨h.divWidth,UInt256.ofNat (2^224)⟩
private def Header.mask (h : Header) : Push := ⟨h.maskWidth,0xffffffff⟩
private def loadAt (q : Guard) (h : Header) := h.off.after q.fallthrough
private def swapAt (q : Guard) (h : Header) := h.divisor.after (loadAt q h + 1)
private def andAt (q : Guard) (h : Header) := h.mask.after (swapAt q h + 1 + 1)
private def first (q : Guard) (h : Header) := andAt q h + 1

private def Header.valid (h : Header) (s : ByteArray) (q : Guard) : Prop :=
  Valid s q.fallthrough (.Push h.off.op) h.off.imm ∧
  Valid s (loadAt q h) .CALLDATALOAD none ∧
  Valid s (loadAt q h + 1) (.Push h.divisor.op) h.divisor.imm ∧
  Valid s (swapAt q h) (.Swap ⟨0⟩) none ∧
  Valid s (swapAt q h + 1) .DIV none ∧
  Valid s (swapAt q h + 1 + 1) (.Push h.mask.op) h.mask.imm ∧
  Valid s (andAt q h) .AND none

private instance (h s q) : Decidable (Header.valid h s q) := by
  unfold Header.valid
  infer_instance

private def header? (s : ByteArray) (q : Guard) : Option { h : Header // h.valid s q } := do
  let a ← readPush s q.fallthrough
  let b ← readPush s (a.after q.fallthrough + 1)
  let c ← readPush s (b.after (a.after q.fallthrough + 1) + 1 + 1)
  let h : Header := ⟨a.index,b.index,c.index⟩
  if checked : h.valid s q then some ⟨h,checked⟩ else none

/-- A table is in bytecode order. The same selector may occur twice.
    The first match wins and no sorting or deduplication is performed. -/
structure Case where
  start : UInt256
  key : UInt256
  dest : Push
  deriving DecidableEq, Repr

def Case.pc (c : Case) := c.start.toNat
def Case.selector (c : Case) := c.key.toNat
def Case.target (c : Case) := c.dest.value.toNat
private def Case.literal (c : Case) : Push := ⟨3,c.key⟩
private def Case.eqAt (c : Case) := c.literal.after (c.start + 1)
private def Case.jumpAt (c : Case) := c.dest.after (c.eqAt + 1)
def Case.next (c : Case) := c.jumpAt + 1

private def Case.valid (c : Case) (s : ByteArray) : Prop :=
  Valid s c.start (.Dup ⟨0⟩) none ∧
  Valid s (c.start + 1) (.Push c.literal.op) c.literal.imm ∧
  Valid s c.eqAt .EQ none ∧
  Valid s (c.eqAt + 1) (.Push c.dest.op) c.dest.imm ∧
  Valid s c.jumpAt .JUMPI none ∧
  Decode.isValidJumpDest s c.target = true

private instance (c s) : Decidable (Case.valid c s) := by unfold Case.valid; infer_instance

private def Linked (s : ByteArray) : UInt256 → List Case → Prop
  | pc,[] => Valid s pc .JUMPDEST none
  | pc,c::cs => c.start = pc ∧ c.valid s ∧ Linked s c.next cs

/-- A malformed or unsupported row does not silently truncate the table.
    A valid explicit fallback JUMPDEST must follow the last comparison. -/
private def chain? (s : ByteArray) (pc : UInt256) :
    Nat → Option { cs : List Case // Linked s pc cs }
  | 0 => none
  | fuel+1 => do
    if last : Valid s pc .JUMPDEST none then
      return ⟨[],last⟩
    let key ← readPush s (pc + 1)
    let target ← readPush s (key.after (pc + 1) + 1)
    let c : Case := ⟨pc,key.value,target⟩
    if valid : c.valid s then
      let tail ← chain? s c.next fuel
      return ⟨c::tail.val,rfl,valid,tail.property⟩
    else none

private structure Plan (s : ByteArray) where
  guard : Guard
  matched : recognize s = some guard
  header : Header
  valid : header.valid s guard
  cases : List Case
  nonempty : cases ≠ []
  linked : Linked s (first guard header) cases

private def plan? (s : ByteArray) : Option (Plan s) := do
  match matched : recognize s with
  | none => none
  | some q =>
    let h ← header? s q
    let chain ← chain? s (first q h.val) (s.size + 1)
    if nonempty : chain.val ≠ [] then
      return ⟨q,matched,h.val,h.property,chain.val,nonempty,chain.property⟩
    else none

def table? (s : ByteArray) : Option (List Case) := (plan? s).map (·.cases)

private def here (q : Guard) (pc : UInt256) (stack : List UInt256) : Local :=
  {pc,stack,memory := initialMemory q,words := 3}

def extractionCosts := [3,3,3,3,5,3,3]
def comparisonCosts := [3,3,3,3,10]

set_option maxHeartbeats 800000 in
private theorem header_path {s q h} (ok : Header.valid h s q)
    (i : Invocation) (reg : ordinary i) (long : q.short i = false) :
    Path reference i ((boundary q i).frame s i)
      ((here q (first q h) [extract i.environment.calldata]).frame s i) extractionCosts := by
  obtain ⟨a,b,c,d,e,f,k⟩ := ok
  have openArm : boundary q i = here q q.fallthrough [] := by
    simp only [boundary,Guard.successor,long,Bool.false_eq_true,ite_false]
    rfl
  rw [openArm]
  let v := calldata0 i.environment.calldata
  let n := h.divisor.value
  let atPC := fun pc stack => (here q pc stack).frame s i
  refine ⟨atPC (loadAt q h) [0],localPays reg (.push h.off.op) _ 3 a
    (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨atPC (loadAt q h + 1) [v],extraPays reg .load b
    (by exact of_decide_eq_true rfl) (fun _ _ => rfl),?_⟩
  refine ⟨atPC (swapAt q h) [n,v],localPays reg (.push h.divisor.op) _ 3 c
    (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨atPC (swapAt q h + 1) [v,n],localPays reg (.swap ⟨0⟩) _ 3 d
    (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨atPC (swapAt q h + 1 + 1) [v/n],localPays reg (.arith .DIV) _ 5 e
    (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨atPC (andAt q h) [h.mask.value,v/n],localPays reg (.push h.mask.op) _ 3 f
    (by exact of_decide_eq_true rfl) rfl,?_⟩
  exact ⟨_,localPays reg (.bits .AND) _ 3 k (by exact of_decide_eq_true rfl) rfl,rfl⟩


private def testPC (c : Case) (x : UInt256) : UInt256 :=
  if c.selector = x.toNat then c.dest.value else c.next

private theorem jump {s : ByteArray} {c : Case}
    (valid : Decode.isValidJumpDest s c.target = true)
    (q : Guard) (i : Invocation) (x : UInt256) (g : Nat)
    (paid : Gas.baseCost .Osaka Extra.jump.op ≤ g) :
    let a := here q c.jumpAt [c.dest.value,UInt256.eq c.key x,x]
    let t := a.frame s i g
    Extra.jump.run t (t.consumeGas _ paid) =
      .ok ((here q (testPC c x) [x]).frame s i (g-10)) := by
  dsimp only [Extra.run,stepF.stackMemFlow]
  change (if (UInt256.eq c.key x).toNat = 0 then _ else
    if Decode.isValidJumpDest s c.target then _ else _) = _
  rw [ite_eq_left valid]
  by_cases eq : c.key.toNat = x.toNat
  · have chosen : testPC c x = c.dest.value := ite_eq_left (show c.selector = x.toNat from eq)
    simp only [chosen,UInt256.eq,ite_eq_left eq]
    rfl
  · have chosen : testPC c x = c.next := ite_eq_right (show c.selector ≠ x.toNat from eq)
    simp only [chosen,UInt256.eq,ite_eq_right eq]
    rfl

set_option maxHeartbeats 600000 in
private theorem case_path {s c} (ok : Case.valid c s) (q : Guard)
    (i : Invocation) (reg : ordinary i) (x : UInt256) :
    Path reference i ((here q c.start [x]).frame s i)
      ((here q (testPC c x) [x]).frame s i) comparisonCosts := by
  obtain ⟨a,b,d,e,f,valid⟩ := ok
  let atPC := fun pc stack => (here q pc stack).frame s i
  let equal := UInt256.eq c.key x
  refine ⟨atPC (c.start + 1) [x,x],localPays reg (.dup ⟨0⟩) _ 3 a
    (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨atPC c.eqAt [c.key,x,x],localPays reg (.push c.literal.op) _ 3 b
    (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨atPC (c.eqAt + 1) [equal,x],localPays reg (.bits .EQ) _ 3 d
    (by exact of_decide_eq_true rfl) rfl,?_⟩
  refine ⟨atPC c.jumpAt [c.dest.value,equal,x],localPays reg (.push c.dest.op) _ 3 e
    (by exact of_decide_eq_true rfl) rfl,?_⟩
  exact ⟨_,extraPays reg .jump f (by exact of_decide_eq_true rfl) (jump valid q i x),rfl⟩

private theorem join {i a b z xs ys} (p : Path reference i a b xs)
    (r : Path reference i b z ys) : Path reference i a z (xs ++ ys) := by
  induction xs generalizing a with
  | nil =>
    change a = b at p
    exact p.symm ▸ r
  | cons c cs ih =>
    obtain ⟨mid,pay,next⟩ := p
    exact ⟨mid,pay,ih next⟩

/-- A comparison preserves a copy of the extracted selector. On a miss
    the next comparison consumes that copy in the same source frame. -/
private def scan (x : UInt256) : UInt256 → List Case → UInt256
  | pc,[] => pc
  | _,c::cs => if c.selector = x.toNat then c.dest.value else scan x c.next cs

def charges (x : UInt256) : List Case → List Nat
  | [] => []
  | c::cs =>
    if c.selector = x.toNat then comparisonCosts else comparisonCosts ++ charges x cs

private theorem chain_path {s pc cs} (ok : Linked s pc cs)
    (q : Guard) (i : Invocation) (reg : ordinary i) (x : UInt256) :
    Path reference i ((here q pc [x]).frame s i)
      ((here q (scan x pc cs) [x]).frame s i) (charges x cs) := by
  induction cs generalizing pc with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨rfl,valid,next⟩ := ok
    have one := case_path valid q i reg x
    by_cases hit : c.selector = x.toNat
    · simp only [testPC,scan,charges,ite_eq_left hit] at one ⊢
      exact one
    · simp only [testPC,scan,charges,ite_eq_right hit] at one ⊢
      exact join one (ih next)

/-- The guard is paid on both paths. The short path bypasses extraction.
    The long path pays only for comparisons up to and including the first
    match, or the entire table if no comparison succeeds. -/
def costs (q : Guard) (cs : List Case) (i : Invocation) : List Nat :=
  if q.short i then schedule else schedule ++ extractionCosts ++ charges (extract i.environment.calldata) cs

/-- Use only with the nonempty table returned by table?. A miss reaches
    the JUMPDEST after the final comparison. No target is executed here. -/
def route (cs : List Case) (data : ByteArray) : Option UInt256 :=
  match cs with
  | [] => none
  | c::rest => some (scan (extract data) c.start (c::rest))

def successor (q : Guard) (cs : List Case) (i : Invocation) : Local :=
  if q.short i then boundary q i
  else here q ((route cs i.environment.calldata).getD q.fallthrough) [extract i.environment.calldata]

theorem table_path {s q cs} (guardOK : recognize s = some q) (tableOK : table? s = some cs)
    (i : Invocation) (reg : ordinary i) :
    Path reference i (start.frame s i) ((successor q cs i).frame s i) (costs q cs i) := by
  have guardPath := source_path (recognize_valid guardOK) i reg
  cases short : q.short i with
  | true =>
    simp only [successor,costs,short,ite_true]
    exact guardPath
  | false =>
    simp only [successor,costs,short,Bool.false_eq_true,ite_false]
    obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp tableOK
    cases Option.some.inj (guardOK.symm.trans p.matched)
    have path := join (join guardPath (header_path p.valid i reg short))
      (chain_path p.linked p.guard i reg (extract i.environment.calldata))
    cases hc : p.cases with
    | cons c cs => rw [hc] at path; exact path
    | nil => exact (p.nonempty hc).elim

/-- Before the successor is executed, the ordinary entry either reaches
    its exact PC with all scheduled charges paid, or exits at the first
    unpaid instruction. A short input and a long selector miss may have
    the same PC but different stacks and remaining gas. -/
theorem sound {s q cs} (guardOK : recognize s = some q) (tableOK : table? s = some cs)
    (i : Invocation) (reg : ordinary i) :
    let fees := costs q cs i
    if fees.sum ≤ i.gas then
      Segment reference (i.start s) [] ((successor q cs i).frame s i (i.gas-fees.sum))
    else
      ∃ t, Segment reference (i.start s) (failed i (residual fees i.gas)) t ∧ t.isDone = true := by
  have path := table_path guardOK tableOK i reg
  dsimp only
  split
  · rename_i enough
    exact path.paid (by unfold costs; split <;> simp [schedule]) enough
  · rename_i low
    exact path.exhausted (Nat.lt_of_not_ge low)

end Decompiler.High.Selector
