import Decompiler.High.Flow.Dispatch
import Decompiler.High.Flow.Stride
import Decompiler.High.Flow.Recurrence
import Decompiler.High.Flow.CheckedDecode
import Decompiler.High.Flow.Join
import Decompiler.High.Flow.Candidates
import Decompiler.High.Flow.Power
import Decompiler.High.Flow.Effects
import Decompiler.High.Flow.Feed
import Decompiler.High.Flow.Environment
import Decompiler.High.Flow.Branch
import Decompiler.High.Flow.Predicate
import Decompiler.High.Flow.SelectorGuard
import Decompiler.High.Flow.Calldata
import Decompiler.High.Flow.StorageLength
import Decompiler.High.Flow.WordResult
import Decompiler.High.Flow.StoreBytes
import Decompiler.High.Flow.ReadBytes
import Decompiler.High.Flow.PaidSize
import Decompiler.High.Flow.Transfers
import Decompiler.High.Flow.ZeroBranch
import Decompiler.High.Flow.CodeTable
import Decompiler.High.Flow.CodeTableShift
import Decompiler.High.Flow.SignedBranch
import Decompiler.High.Flow.BoundsCompile
import Decompiler.High.Flow.BoundsArithmetic
import Decompiler.High.Flow.TableValue
import Decompiler.High.Flow.Creation
import Decompiler.High.Flow.SelfDestruct
import Decompiler.High.Flow.Faults
import Decompiler.High.Flow.ReturnCases
import Decompiler.High.Flow.ImmutableCompile
import Decompiler.High.Flow.PackedCompile
import Decompiler.High.Flow.Reply
import Decompiler.High.Flow.WordNames

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Imm Row)
open Dispatcher (Valid)

/-- Branch copies have distinct occurrences but the same physical origin.
    Wiring has no visible expression; its paid checkpoint remains in the file. -/
inductive SiteTree where
  | implicitStop
  | badIf (row : Row) (no : SiteTree)
  | returnedWords
  | forwarded (pc tag : Nat) (slots : List Arg)
  | leftLoop
  | outerExit (inner : SiteTree)
  | shared (first tail : SiteTree)
  | multiEntry (first routes : SiteTree)
  | routed (row : Row) (tag : Nat) (kept : Option Nat) (body : SiteTree)
  | loop (noOperands : Bool) (row : Row) (tail : SiteTree)
  | wordResult (store length address exit : Row)
  | immutable (sites : List Immutable.Site)
  | packed (sites : List Packed.Site) (tail : SiteTree)
  | terminal (row : Row)
  | wire (atOperand : Bool) (row : Row) (mask : Option (Nat × Nat)) (tail : SiteTree)
  | bind (row : Row) (tail : SiteTree)
  | buffer (row : Row) (tail : SiteTree)
  | calculate (row : Row) (tail : SiteTree)
  | decoded (leading : List Row) (row : Row) (tail : SiteTree)
  | firstInput (row : Row) (tail : SiteTree)
  /-- The whole native application is the statement. Only a converted
      message flag adds a second binding before the continuation. -/
  | action (numeric : Bool) (row : Row) (tail : SiteTree)
  | branch (leading : List Row) (row : Row) (yes no : SiteTree)
  | choice (yes no : SiteTree)

/-- The score and exit information accompany each subtree while we build
    it. Speculative branches can account for both arms in constant time. -/
structure Sites where
  tree : SiteTree
  count : Nat
  returns : Bool
  breaks : Bool
  grouped : Nat

namespace Sites

/-- Each extra fixed fee in a list costs two tokens (comma and price)
    instead of four for an independent attribute. Charge at least half
    a unit per instruction, rounding up separately for each subtree. -/
def weight (s : Sites) := s.count - min s.count s.grouped / 2

def implicitStop : Sites := ⟨.implicitStop,0,false,false,0⟩
def returnedWords : Sites := ⟨.returnedWords,0,true,false,0⟩
def leftLoop : Sites := ⟨.leftLoop,0,false,true,0⟩
def terminal (r : Row) : Sites := ⟨.terminal r,1,false,false,0⟩
def wordResult (store length addr exit : Row) : Sites := ⟨.wordResult store length addr exit,4,false,false,0⟩

@[inline] private def before (make : SiteTree → SiteTree) (tail : Sites) : Sites :=
  {tail with tree := make tail.tree, count := tail.count+1}

def badIf (r : Row) := before (.badIf r)
def wired (operand : Bool) (r : Row) (mask : Option (Nat × Nat)) (tail : Sites) : Sites :=
  let extra := match tail.tree with | .wire .. => (r.opcode != 0x0a).toNat | _ => 0
  {before (.wire operand r mask) tail with grouped := tail.grouped + extra}

def wire (operand : Bool) (r : Row) (tail : Sites) : Sites := wired operand r none tail

def bind (r : Row) := before (.bind r)
def buffer (r : Row) := before (.buffer r)
def calculate (r : Row) := before (.calculate r)
def decoded (leading : List Row) (r : Row) (t : Sites) : Sites :=
  {t with tree := .decoded leading r t.tree, count := t.count+leading.length+1, grouped := t.grouped+leading.length}
def firstInput (r : Row) := before (.firstInput r)
def message (numeric : Bool) (r : Row) := before (.action numeric r)
def effect : Result → Row → Sites → Sites
  | .word, r => bind r
  | .unit, r => before (.action false r)

def outerExit (t : Sites) : Sites := ⟨.outerExit t.tree,t.count,false,t.returns,t.grouped⟩
def loop (empty : Bool) (r : Row) (t : Sites) : Sites := ⟨.loop empty r t.tree,t.count+1,t.breaks,false,t.grouped⟩

def shared (a b : Sites) : Sites :=
  ⟨.shared a.tree b.tree,a.count+b.count,a.returns && b.returns,a.breaks || (a.returns && b.breaks),a.grouped+b.grouped⟩

def branch (r : Row) (a b : Sites) (leading : List Row := []) : Sites :=
  ⟨.branch leading r a.tree b.tree,leading.length+1+a.count+b.count,a.returns || b.returns,a.breaks || b.breaks,
    leading.length+a.grouped+b.grouped⟩

private def choices : List Sites → Sites
  | [] => .returnedWords
  | [one] => one
  | a::as =>
    let b := choices as
    ⟨.choice a.tree b.tree,a.count+b.count,a.returns || b.returns,a.breaks || b.breaks,a.grouped+b.grouped⟩

def splitIndex (row : Row) : List Sites → Sites
  | a::b::as => branch row a (choices (b::as))
  | xs => wire false row (choices xs)

/-- Reuse the existing scalar and metering locations. A discarded value
    has exactly its own physical resource row. A retained expression
    remains mapped to the instruction which produced it. -/
def simplified (steps : List Packed.Site) (body : Expr) (tail : Sites) : Sites :=
  (steps.foldr (fun step (atOperand,next) => match step with
    | .charge _ r mask => (atOperand,wired atOperand r mask next)
    | .value r | .intermediate r => (true,calculate r next)
    | .update r => (true,effect .unit r next)
    | .sample r => (true,bind r next)) (meterInOperand body,tail)).2

end Sites

structure Block (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port := none) where
  region : Region src pc slots port
  sites : Sites

structure Failure where
  pc : Nat
  reason : String
  again : Option (Nat × List Nat) := none
  blocked : Option Port := none
  lost : Option Nat := none
  suspect : Option Nat := none
  changed : Option Outlet := none
  deriving Repr

/-- Keep one work counter across failed attempts. The output size bound
    in compileAt also charges both arms, even for mutually exclusive paths. -/
abbrev Attempt := EStateM Failure Nat

/-- Inspect a speculative result without refunding its spent work. -/
def tried {α} (job : Attempt α) : Attempt (Except Failure α) := fun state =>
  match job state with
  | .ok a next => .ok (.ok a) next
  | .error issue next => .ok (.error issue) next

/-- The stack surcharge reflects the single, allocation-free freshness
    scan. The separate occurrence limit also charges both arms of a split. -/
private def stepCost (height : Nat) : Nat := 1 + height / 16

/-- Stack wiring only touches the top seventeen positions and adds a fee.
    It introduces no binding, so it does not pay for a freshness scan.
    Retain a smaller depth surcharge for traversing the list spine. -/
private def visitCost (src : ByteArray) (pc height : Nat) : Nat :=
  let byte := src[pc]?.getD 0
  if byte == 0x50 || (0x5f ≤ byte && byte ≤ 0x9f) then 1 + height / 64
  else stepCost height

@[inline] private def spend (pc : UInt256) (cost : Nat) : Attempt Unit := fun state =>
  if cost > state then .error {pc := pc.toNat,reason := "structured search work limit"} 0
  else .ok () (state-cost)

private def fits (p : Outlet) (slots : List Arg) : Bool :=
  if p.saved.args.isEmpty then Loops.fitsLayout p.fixed slots
  else slots.length == p.fixed.length + p.saved.args.length &&
    Loops.fitsLayout p.fixed (slots.take p.fixed.length)

private def covers (p : Port) (pc : UInt256) (slots : List Arg) : Bool :=
  (p.pc == pc && fits p.toOutlet slots) ||
    p.exit.any (fun q => q.pc == pc && fits q slots)

/-- A matching port fixes the complete stack height. An upper bound over
    all enclosing ports lets a growing stack skip the entire search.
    At or below the bound use the original ordered search. -/
private def heightOf (p : Outlet) : Nat := p.fixed.length + p.saved.args.length

private theorem fits_height {p : Outlet} {slots : List Arg} (ok : fits p slots = true) :
    slots.length = heightOf p := by
  unfold fits at ok
  split at ok
  · rename_i empty
    have len {fs : List Parameter} {xs : List Arg} (h : Loops.fitsLayout fs xs = true) :
        xs.length = fs.length := by
      induction fs generalizing xs with
      | nil => cases xs <;> first | rfl | contradiction
      | cons f fs ih =>
        cases xs with
        | nil => contradiction
        | cons x xs =>
          rw [Loops.fitsLayout, Bool.and_eq_true] at h
          exact congrArg Nat.succ (ih h.2)
    simpa [heightOf, List.isEmpty_iff.mp empty] using len ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ok.1

private def maxHeight (p : Port) : Nat :=
  max (heightOf p.toOutlet) (p.exit.elim 0 heightOf)

private theorem covers_height (p : Port) (pc : UInt256) (slots : List Arg)
    (ok : covers p pc slots = true) : slots.length ≤ maxHeight p := by
  simp only [covers, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with left | right
  · rw [fits_height left.2]
    exact Nat.le_max_left ..
  · cases exit : p.exit with
    | none => simp [exit] at right
    | some q =>
      simp only [exit, Option.any, Bool.and_eq_true] at right
      rw [fits_height right.2, maxHeight, exit]
      exact Nat.le_max_right ..

private def ceiling : List Port → Nat
  | [] => 0
  | p :: ps => max (maxHeight p) (ceiling ps)

private structure Barriers where
  ports : List Port
  limit : Nat
  valid : limit = ceiling ports

private def Barriers.enter (bs : Barriers) : Option Port → Barriers
  | none => bs
  | some p => ⟨p :: bs.ports, max (maxHeight p) bs.limit, by rw [bs.valid]; rfl⟩

-- Inline the guard so the visit charge and the lookup share slots.length.
@[inline] private def Barriers.find? (bs : Barriers) (pc : UInt256) (slots : List Arg) : Option Port :=
  if bs.limit < slots.length then none else bs.ports.find? fun p => covers p pc slots

private theorem Barriers.find?_eq (bs : Barriers) (pc : UInt256) (slots : List Arg) :
    bs.find? pc slots = bs.ports.find? (fun p => covers p pc slots) := by
  unfold find?
  rw [bs.valid]
  split
  · rename_i past
    generalize bs.ports = ps at past ⊢
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [ceiling] at past
      have impossible : covers p pc slots = false := by
        cases ok : covers p pc slots with
        | false => rfl
        | true => exact False.elim (Nat.not_le_of_lt past
            (Nat.le_trans (covers_height p pc slots ok) (Nat.le_max_left ..)))
      rw [List.find?, impossible]
      exact ih (Nat.lt_of_le_of_lt (Nat.le_max_right ..) past)
  · rfl

/-- Entering a branch either keeps the current barriers or prepends
    exactly the suspended port. This preserves first-match priority. -/
private theorem Barriers.enter_find?_eq (bs : Barriers) (port : Option Port)
    (pc : UInt256) (slots : List Arg) :
    (bs.enter port).find? pc slots =
      (port.toList ++ bs.ports).find? (fun p => covers p pc slots) := by
  rw [Barriers.find?_eq]
  cases port <;> rfl

/-- A helper may keep its caller's return label while branching through
    multiple internal jumps. Try a shared result at this label only when
    the graph also reached its exact continuation. No destination or
    captured operand is inferred from the label alone. -/
private def returnProposal {src} (graph : SourceInfo src) (port : Option Port)
    (barriers : List Port) (args : List Arg) : Option (Nat × List Arg × Nat) := do
  let mut rest := args
  for _ in [:17] do
    let a::next := rest | break
    if let .literal ret := a then
      if ret.toNat > 0 && src[ret.toNat-1]? == some 0x56 then
        if let some (layout,kept) := graph.returnsAt ret rest then
          if !(port.toList++barriers).any (fun h => covers h ret layout) then
            return (ret.toNat,layout,kept)
    rest := next
  none

private def proposal {src} (graph : SourceInfo src) (port : Option Port) (barriers : List Port)
    (key : Context.Key) (rest : List Arg) : Option (Nat × List Arg × Nat) := do
  -- A sign fact must survive until the next comparison.
  guard (!rest.any SignedBranch.refined)
  if graph.joinAtBranch then
    if let some plan := returnProposal graph port barriers rest then return plan
  let (c,kept) ← graph.contexts.lookup key
  guard (!graph.excluded.contains c.pc)
  let args := Context.operands c.stack
  let dest := UInt256.ofNat c.pc
  guard (!(port.toList++barriers).any (fun h => covers h dest args))
  return (c.pc,args,kept)

/-- Preserve the order of the two searches. A guarded arm can close
    before any join proposal is needed. -/
private abbrev Suggestions := Option Bool × (Unit → Option (Nat × List Arg × Nat))

@[inline] private def atDecision {src} (graph : SourceInfo src) (port : Option Port)
    (barriers : List Port) (pc : Nat) (inputs rest : List Arg) : Suggestions :=
  let key := Context.slotKey graph.targets pc inputs
  (if graph.guards.isEmpty then none else graph.guards.lookup key,
    fun _ => proposal graph port barriers key rest)

private def suggestions {src} (graph : SourceInfo src) (port : Option Port)
    (barriers : List Port) (pc : Nat) (inputs rest : List Arg) : Suggestions :=
  atDecision graph port barriers pc inputs rest

private theorem noKey {α : Type} (idx : Context.Index α) (targets : IR.Targets)
    (pc : Nat) (inputs : List Arg) (miss : idx.shapes.contains (pc,inputs.length) = false) :
    idx.lookup (Context.slotKey targets pc inputs) = none := by
  rw [Context.slotKey_eq,← Context.Index.lookupSlots_eq,Context.Index.lookupSlots,miss]
  rfl

/-- Most tall stacks in the search have no recorded entry at this
    height. Avoid materializing their label vector when neither index
    can answer. A return proposed independently of the indices still
    takes the ordinary path. -/
@[inline] private def indexedSuggestions {src} (graph : SourceInfo src) (port : Option Port)
    (barriers : List Port) (pc : Nat) (inputs rest : List Arg) : Suggestions :=
  let key := (pc,inputs.length)
  if !graph.joinAtBranch && !graph.guards.shapes.contains key && !graph.contexts.shapes.contains key then
    (none,fun _ => none)
  else atDecision graph port barriers pc inputs rest

@[csimp] private theorem suggestions_eq : @suggestions = @indexedSuggestions := by
  funext src graph port barriers pc inputs rest
  unfold indexedSuggestions suggestions
  dsimp only
  split
  · rename_i skip
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at skip
    obtain ⟨⟨ordinary,noGuard⟩,noJoin⟩ := skip
    have left := noKey graph.guards graph.targets pc inputs noGuard
    have right := noKey graph.contexts graph.targets pc inputs noJoin
    have missing : proposal graph port barriers (Context.slotKey graph.targets pc inputs) rest = none := by
      cases refined : rest.any SignedBranch.refined <;> simp [proposal,refined,ordinary,right,guard]
    simp [atDecision,left,missing]
  · rfl

/-- The graph proposes a suffix length. Only operands visible before
    the branch qualify, and every actual arrival must agree with them. -/
private def capture (args : List Arg) (kept fresh : Nat) : Saved :=
  if kept == 0 then .empty else
    let suffix := args.drop (args.length-kept)
    if ok : ∀ a ∈ suffix, a.binding.getD 0 < fresh ∨ a.binding = none then
      ⟨suffix,fresh,by
        intro a mem n eq
        simpa [eq] using ok a mem⟩
    else .empty

private def reject {α} (pc : UInt256) (why : String) : Attempt α := throw {pc := pc.toNat,reason := why}

open Recurrence (Visited shapeKey)

/-- Specialize the recursive continuations at the call sites. Keeping the
    same budget and error paths in these helpers lets compilation remove
    callbacks for unrelated instruction families before opcode dispatch. -/
private abbrev Next (src : ByteArray) (pc : UInt256) (port : Option Port) :=
  (slots : List Arg) → (fresh : Nat) → Attempt (Block src pc slots port)

@[specialize] private def scalar? {src pc slots port} (o : Operator) (site : Valid src pc o.op none) (fresh : Nat)
    (safe : floor port ≤ fresh) (cap : slots.length+o.op.pushArity ≤ 1024+o.op.popArity) (next : Next src (pc+1) port) :
    Attempt (Block src pc slots port) := do
  let args := slots.take o.op.popArity
  let rest := slots.drop o.op.popArity
  let row := sourceRow src pc o.op
  have partition : args++rest = slots := List.take_append_drop ..
  have fits : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity := partition ▸ cap
  if arity : args.length = o.op.popArity then
    match known : constants args with
    | some vs =>
      let t ← next (.literal (o.value vs)::rest) fresh
      return ⟨partition ▸ constantCalculation o site args rest known arity fits t.region,.wire (meterInOperand t.region.body) row t.sites⟩
    | none =>
      if free : Fresh fresh rest then
        let t ← next (.local fresh::rest) (fresh+1)
        return ⟨partition ▸ calculation o.metered site args rest arity fits fresh free safe t.region,.calculate row t.sites⟩
      else reject pc "conflicting live binding"
  else reject pc "operand stack underflow"

@[specialize] private def primitive? {src pc slots shape port} (o : Rule shape) (site : Valid src pc o.op none) (fresh : Nat)
    (safe : floor port ≤ fresh) (cap : slots.length+o.op.pushArity ≤ 1024+o.op.popArity) (next : Next src (pc+1) port) :
    Attempt (Block src pc slots port) := do
  let args := slots.take o.op.popArity
  let rest := slots.drop o.op.popArity
  have partition : args++rest = slots := List.take_append_drop ..
  have fits : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity := partition ▸ cap
  if arity : args.length = o.op.popArity then
    if free : Fresh fresh rest then
      let t ← next (shape.slots fresh rest) (fresh+1)
      return ⟨partition ▸ applyRule o site args rest arity fits fresh free safe t.region,.effect shape (sourceRow src pc o.op) t.sites⟩
    else reject pc "conflicting live binding"
  else reject pc "operand stack underflow"

@[specialize] private def write? {src pc slots port} (narrow : Bool)
    (site : Valid src pc (if narrow then .MSTORE8 else .MSTORE) none)
    (fresh budget : Nat) (next : Next src (pc+1) port) : Attempt (Block src pc slots port) := do
  match hs : slots with
  | p::value::rest =>
    if space : rest.length+2 ≤ 1024 then
      match hp : p with
      | .literal pos =>
        if h : narrow = false then
          if let some w := WordResult.window? src pc pos then
            let offsetPC := pc+1+UInt256.ofNat w.length.width
            let endPC := offsetPC+UInt256.ofNat w.address.width
            let sites := Sites.wordResult (sourceRow src pc .MSTORE) (sourceRow src (pc+1) (.Push w.length.op))
              (sourceRow src offsetPC (.Push w.address.op)) (sourceRow src endPC w.action.op)
            return ⟨by subst slots; subst p; subst narrow; exact WordResult.lift w value rest site space,sites⟩
      | .local _ | .signed .. | .bounded .. | .fragment .. | .choices .. => pure ()
      unless narrow do
        if let some plan := Immutable.recognize src sourceRow (visitCost src) pc slots fresh budget then
          spend pc (plan.work-stepCost slots.length)
          return ⟨plan.suffix.region,⟨.immutable plan.sites,plan.count,false,false,0⟩⟩
      let t ← next rest fresh
      let row := sourceRow src pc (if narrow then .MSTORE8 else .MSTORE)
      return ⟨by subst slots; exact Bytes.store narrow p value rest site (by omega) t.region,.buffer row t.sites⟩
    else reject pc "EVM stack capacity exceeded"
  | _ => reject pc "operand stack underflow"

@[specialize] private def creation? {src pc slots port} (k : Creation) (site : Valid src pc k.op none) (fresh : Nat)
    (safe : floor port ≤ fresh) (cap : slots.length+k.op.pushArity ≤ 1024+k.op.popArity) (next : Next src (pc+1) port) :
    Attempt (Block src pc slots port) := do
  let args := slots.take k.op.popArity
  let rest := slots.drop k.op.popArity
  have partition : args++rest = slots := List.take_append_drop ..
  have fits : (args++rest).length+k.op.pushArity ≤ 1024+k.op.popArity := partition ▸ cap
  if ok : args.length = k.op.popArity ∧ Fresh fresh rest then
    let t ← next (.local fresh::rest) (fresh+1)
    return ⟨partition ▸ creation k site args rest ok.1 fits fresh ok.2 safe t.region,.bind (sourceRow src pc k.op) t.sites⟩
  else reject pc "invalid creation operands"

private def intrins? (op : Operation) : Option ((shape : Result) × Rule shape) := do
  if let some read := Read.ofOp op then return ⟨.word,read.rule⟩
  let effect ← Effect.ofOp op
  return ⟨effect.shape,effect.rule⟩

private structure Arrival (q : Outlet) (slots : List Arg) where
  sent : List Arg
  exactStack : BranchFacts.agrees slots (sent ++ q.saved.args) = true
  fixed : Loops.fitsLayout q.fixed sent = true

/-- A mismatched capture invalidates only the plan that requested it.
    Avoid re-exploring the rest of the function past the proposed join. -/
private def arrival (q : Outlet) (slots : List Arg) : Attempt (Option (Arrival q slots)) := do
  if empty : q.saved.args = [] then
    if ok : Loops.fitsLayout q.fixed slots then
      return some ⟨slots,by rw [empty,List.append_nil]; exact BranchFacts.identical _,ok⟩
    return none
  let sent := slots.take q.fixed.length
  if ok : Loops.fitsLayout q.fixed sent then
    if exactStack : BranchFacts.agrees slots (sent ++ q.saved.args) = true then
      return some ⟨sent,exactStack,ok⟩
    if slots.length == q.fixed.length + q.saved.args.length then
      throw {pc := q.pc.toNat,reason := "changed captured operand",changed := some q}
  return none

@[inline] private def atPort (src : ByteArray) (pc : UInt256) (slots : List Arg) (h : Port) :
    Attempt (Option (Block src pc slots (some h))) := do
  if ordinary : h.routes = [] then
    if e : pc = h.pc then
      if let some found ← arrival h.toOutlet slots then
        let back := Loops.back h ordinary found.sent found.fixed
        return some ⟨by rw [e]; exact BranchFacts.adapt found.exactStack back,.returnedWords⟩
  else
    if src[pc.toNat]? != some 0x5b then return none
    if let some ⟨route,seen⟩ := (h.index.getD pc.toNat []).find? (fun r =>
        Loops.fitsLayout r.val.fixed slots) then
      if valid : route.pc = pc ∧ Loops.fitsLayout route.fixed slots = true then
        let back := {Sites.returnedWords with tree := .forwarded pc.toNat route.tag.toNat slots}
        let some body := Loops.forward? (src := src) h route seen slots valid.2
          | reject pc "different preserved register"
        return some ⟨valid.1 ▸ body,back⟩
  match ex : h.exit with
  | some q =>
    if e : pc = q.pc then
      if let some found ← arrival q slots then
        return some ⟨by rw [e]; exact BranchFacts.adapt found.exactStack (Loops.leaveLoop ex found.sent found.fixed),.leftLoop⟩
    return none
  | none => return none

private def active (args : List Arg) (saved : Saved) : List Arg :=
  if saved.args.isEmpty then args else args.take (args.length-saved.args.length)

private abbrev Successor (src : ByteArray) :=
  (port : Option Port) → Barriers → (pc : UInt256) → (args : List Arg) →
    Nat → Nat → Attempt (Block src pc args port)

@[specialize] private def resumeMessage {src pc start slots} (graph : SourceInfo src) (port : Option Port)
    (barriers : Barriers) (fresh fuel : Nat) (safe : floor port ≤ fresh) (recur : Successor src)
    (k : Message) (rest : List Arg)
    (emit : Reply src (pc+1) rest port → Region src start slots port) :
    Attempt (Block src start slots port) := do
  let row := sourceRow src pc k.op
  if yes : Fresh fresh rest ∧ Fresh (fresh+1) rest then
    if src[pc.toNat+1]? == some 0x50 then
      if ok : Valid src (pc+1) .POP none ∧ rest.length ≤ 1024 then
        spend pc (visitCost src (pc.toNat+1) (rest.length+1))
        let t ← recur port barriers (pc+1+1) rest fresh (fuel-1)
        let pop := sourceRow src (pc+1) .POP
        return ⟨emit (Reply.discard ok.1 ok.2 t.region),
          .message false row (.wire (meterInOperand t.region.body) pop t.sites)⟩
    if let some guard := Predicate.callGuard? graph pc rest fresh yes.1 then
      let inputs := Arg.literal guard.addr :: Arg.local fresh :: guard.yesArgs
      let key := Context.slotKey graph.targets guard.jumpPC.toNat inputs
      if let some pass := graph.guards.lookup key then
        let budget := fuel - (guard.leading.length+1)
        spend pc ((guard.leading.length+1) * stepCost (rest.length+3))
        let jump := sourceRow src guard.jumpPC .JUMPI
        if pass then
          if let .ok failure ← tried (recur none (barriers.enter port) (guard.jumpPC+1)
              guard.noArgs (fresh+1) budget) then
            let success ← recur port barriers guard.addr guard.yesArgs (fresh+1) (budget-failure.sites.weight)
            let reply := guard.lift safe true success.region failure.region
            return ⟨emit reply,
              .message false row (.shared (.branch jump .returnedWords failure.sites guard.leading) success.sites)⟩
        else
          if let .ok failure ← tried (recur none (barriers.enter port) guard.addr
              guard.yesArgs (fresh+1) budget) then
            let success ← recur port barriers (guard.jumpPC+1) guard.noArgs (fresh+1) (budget-failure.sites.weight)
            let reply := guard.lift safe false failure.region success.region
            return ⟨emit reply,
              .message false row (.shared (.branch jump failure.sites .returnedWords guard.leading) success.sites)⟩
    if graph.scaledTargets then
      let t ← recur port barriers (pc+1) (.bounded fresh 0 2::rest) (fresh+2) fuel
      return ⟨emit (Reply.bounded yes.1 yes.2 safe t.region),.message true row t.sites⟩
    let t ← recur port barriers (pc+1) (.local fresh::rest) (fresh+2) fuel
    let reply := Reply.numeric yes.1 yes.2 safe t.region
    return ⟨emit reply,.message true row t.sites⟩
  else reject pc "conflicting live binding"

@[specialize] private def message? {src pc slots} (graph : SourceInfo src) (port : Option Port)
    (barriers : Barriers) (fresh fuel : Nat) (safe : floor port ≤ fresh) (recur : Successor src)
    (k : Message) (site : Valid src pc k.op none)
    (cap : slots.length+k.op.pushArity ≤ 1024+k.op.popArity) : Attempt (Block src pc slots port) := do
  let args := slots.take k.op.popArity
  let rest := slots.drop k.op.popArity
  have partition : args++rest = slots := List.take_append_drop ..
  have fits : (args++rest).length+k.op.pushArity ≤ 1024+k.op.popArity := partition ▸ cap
  if ok : args.length = k.op.popArity then
    resumeMessage (pc := pc) graph port barriers fresh fuel safe recur k rest
      (fun reply => partition ▸ message k site args rest ok fits reply)
  else reject pc "operand stack underflow"

/-- Consume an adjacent GAS directly in the first operand. At an actual
    join or enclosing exit the ordinary walk must still see the boundary.
    The message uses one more EVM stack word even without a gas local. -/
@[specialize] private def gasMessage? {src pc slots} (graph : SourceInfo src) (port : Option Port)
    (barriers : Barriers) (fresh fuel : Nat) (safe : floor port ≤ fresh) (recur : Successor src)
    (head : Valid src pc .GAS none) (room : slots.length+1 ≤ 1024) :
    Option (Attempt (Block src pc slots port)) := do
  guard (fuel > 0)
  let some (op,none) := Fetch.decode src (pc+1).toNat | none
  let k ← Message.ofOp op
  guard (!(port.toList++barriers.ports).any (fun h => covers h (pc+1) (.local fresh::slots)))
  let n := k.op.popArity-1
  let args := slots.take n
  let rest := slots.drop n
  have part : args++rest = slots := List.take_append_drop ..
  if ok : Valid src (pc+1) k.op none ∧ args.length+1 = k.op.popArity ∧
      (args++rest).length+1+k.op.pushArity ≤ 1024+k.op.popArity then
    let emit : Reply src (pc+1+1) rest port → Region src pc slots port := fun reply => part ▸ (fedMessage Effect.gas.rule head rfl k ok.1 args rest ok.2.1
      (show (args++rest).length+1 ≤ 1024 from part ▸ room) ok.2.2 (port := port) reply)
    return do
      spend (pc+1) (visitCost src (pc+1).toNat (slots.length+1))
      let call ← resumeMessage (pc := pc+1) graph port barriers fresh (fuel-1) safe recur k rest emit
      return ⟨call.region,.firstInput (sourceRow src pc .GAS) call.sites⟩
  else none

/-- Both a plain word and a consumed comparison use the same region
    search. A retained result may specialize the two live stacks differently. -/
@[specialize] private def compileDecision {src pc slots} (graph : SourceInfo src) (port : Option Port)
    (barriers : Barriers) (fresh fuel : Nat) (safe : floor port ≤ fresh) (recur : Successor src)
    (d : Decision src pc slots) : Attempt (Block src pc slots port) := do
  -- The flag is consumed by JUMPI. The context key needs its stack
  -- position but does not require a new lexical binding.
  let inputs := Arg.literal d.addr :: Arg.local fresh :: d.yesArgs
  let jumpRow := sourceRow src d.jumpPC .JUMPI
  let budget := fuel - d.leading.length
  if !d.leading.isEmpty then
    spend pc ((d.leading.length-1) * stepCost (d.yesArgs.length+1) + stepCost (d.yesArgs.length+2))
  let arms (scope : Option Port) (stopBefore : Barriers) (start : Nat) : Attempt (Block src pc slots scope) := do
    let yes ← recur scope stopBefore d.addr d.yesArgs start budget
    let no ← recur scope stopBefore (d.jumpPC+1) d.noArgs start (budget-yes.sites.weight)
    return ⟨d.split yes.region no.region,
      .branch jumpRow yes.sites no.sites d.leading⟩
  let hints := suggestions graph port barriers.ports d.jumpPC.toNat inputs d.yesArgs
  if let some continueOnTrue := hints.1 then
    let stopBefore := barriers.enter port
    if continueOnTrue then
      if let .ok no ← tried (recur none stopBefore (d.jumpPC+1) d.noArgs fresh budget) then
        let yes ← recur port barriers d.addr d.yesArgs fresh (budget-no.sites.weight)
        return ⟨d.guardIf true yes.region no.region,
          .shared (.branch jumpRow .returnedWords no.sites d.leading) yes.sites⟩
    else
      if let .ok yes ← tried (recur none stopBefore d.addr d.yesArgs fresh budget) then
        let no ← recur port barriers (d.jumpPC+1) d.noArgs fresh (budget-yes.sites.weight)
        return ⟨d.guardIf false yes.region no.region,
          .shared (.branch jumpRow yes.sites .returnedWords d.leading) no.sites⟩
  if let some (target,guessed,kept) := hints.2 () then
    -- A closed error frame can consume the entire shared REVERT tail.
    -- Proposing a join there causes an empty return and a second walk
    -- of both arms. Skip just this proposal, never either successor.
    if !graph.errorExits.isEmpty &&
        (graph.errorExits[d.addr.toNat]? == some target ||
         graph.errorExits[(d.jumpPC+1).toNat]? == some target) then
      return ← arms port barriers fresh
    let plan (args : List Arg) (saved : Saved) (below : saved.limit ≤ fresh) :
        Attempt (Option (Block src pc slots port)) := do
      let layout := Loops.layoutAt graph.targets (UInt256.ofNat target) args fresh saved true
      let h := layout.1
      let p := layout.2
      let entry := {h with exit := port.bind Port.exit}
      match ← tried (arms (some entry) (barriers.enter port) (fresh+p.names.length)) with
      | .ok first =>
        if first.sites.returns then
          let resume := Loops.slotNames p.names h.fixed ++ h.saved.args
          match ← tried (recur port barriers h.pc resume
              (fresh + p.names.length) (budget-first.sites.weight)) with
          | .ok tail =>
            return some ⟨Loops.join p safe below first.region tail.region,.shared first.sites tail.sites⟩
          | .error issue =>
            if issue.lost.any p.names.contains then throw {issue with suspect := some h.pc.toNat}
            throw issue
      | .error issue =>
        if issue.changed == some h.toOutlet then return none
        unless issue.blocked == some entry || (issue.blocked.isSome && issue.blocked == port) do
          throw issue
      return some (← arms port barriers fresh)
    if let some (head,result,n) := Bounds.resultHint graph d target guessed then
      let shared := capture result n fresh
      if ok : shared.args.length = n ∧ shared.limit ≤ fresh then
        if let some block ← plan head shared ok.2 then return block
    let saved := capture (if kept > 0 then BranchFacts.merge d.yesArgs d.noArgs else d.yesArgs) kept fresh
    if ok : ¬saved.args.isEmpty = true ∧ saved.limit ≤ fresh then
      if let some block ← plan (active guessed saved) saved ok.2 then return block
    if let some block ← plan guessed .empty (Nat.zero_le fresh) then return block
  arms port barriers fresh

/-- Rejoin the paths of a one-result internal call at its saved return
    address. A proposed capture must be established independently by
    all returning paths, including the signed minimum case. -/
@[specialize] private def oneResult {src pc slots} (graph : SourceInfo src) (port : Option Port)
    (barriers : Barriers) (fresh fuel : Nat) (safe : floor port ≤ fresh) (recur : Successor src)
    (caller : List Arg)
    (arms : (scope : Option Port) → Barriers → Attempt (Block src pc slots scope)) :
    Attempt (Block src pc slots port) := do
  if let .literal dest::suffix := caller then
    if graph.targets.accepts dest.toNat && !graph.excluded.contains dest.toNat &&
        !(port.toList++barriers.ports).any (fun h => h.pc == dest || h.exit.any (·.pc == dest)) then
      let saved := capture suffix suffix.length fresh
      let keep (held : Saved) (below : held.limit ≤ fresh) : Attempt (Option (Block src pc slots port)) := do
        let chosen := Loops.layoutAt graph.targets dest (.local fresh::active suffix held) fresh held
        let h := chosen.1
        let p := chosen.2
        let entry := {h with exit := port.bind Port.exit}
        match ← tried (arms (some entry) (barriers.enter port)) with
        | .ok first =>
          if first.sites.returns then
            let args := Loops.slotNames p.names h.fixed ++ h.saved.args
            let tail ← recur port barriers h.pc args (fresh+p.names.length) (fuel-first.sites.weight)
            return some ⟨Loops.join p safe below first.region tail.region,.shared first.sites tail.sites⟩
        | .error issue =>
          if issue.changed == some h.toOutlet then return none
        return some (← arms port barriers)
      if ok : ¬saved.args.isEmpty = true ∧ saved.limit ≤ fresh then
        if let some result ← keep saved ok.2 then return result
      if let some result ← keep .empty (Nat.zero_le fresh) then return result
  arms port barriers

@[specialize] private def compileSign {src pc slots} (graph : SourceInfo src) (port : Option Port)
    (barriers : Barriers) (fresh fuel : Nat) (safe : floor port ≤ fresh) (recur : Successor src)
    (split : SignedBranch.Split src pc slots) : Attempt (Block src pc slots port) := do
  let extra := split.leading.length
  let budget := fuel-extra
  spend pc ((extra-1) * stepCost (slots.length-1) + stepCost slots.length)
  let arms (scope : Option Port) (stopBefore : Barriers) : Attempt (Block src pc slots scope) := do
    let yes ← recur scope stopBefore split.positive split.yesArgs fresh budget
    let low ← recur scope stopBefore split.negative split.lowArgs fresh (budget-yes.sites.weight)
    let neg ← recur scope stopBefore split.negative split.negArgs fresh (budget-yes.sites.weight-low.sites.weight)
    let sites := Sites.splitIndex (sourceRow src split.jump .JUMPI) [yes.sites,low.sites,neg.sites]
    return ⟨split.lift yes.region low.region neg.region,split.leading.foldr (Sites.wire false) sites⟩
  oneResult graph port barriers fresh fuel safe recur split.rest arms

@[specialize] private def boundedStep {src pc slots port} (row : Row) (fresh : Nat)
    (next : Next src (pc+1) port) (step : Bounds.Step src pc slots port) :
    Attempt (Block src pc slots port) := do
  let t ← next step.args (fresh+step.bind.toNat)
  let sites := if step.bind then Sites.calculate row t.sites
    else Sites.wired (meterInOperand t.region.body) row (Packed.elidedMask row slots) t.sites
  return ⟨step.lift t.region,sites⟩

/-- Index arithmetic is bound once, before its alternatives. A failed
    branch rejects the entire split. The literal arms must cover exactly
    the interval proved by the producing instruction. -/
@[specialize] private def indexedStep {src pc slots port} (row : Row) (fresh fuel : Nat)
    (recur : (stack : List Arg) → Nat → Nat → Attempt (Block src (pc+1) stack port))
    (step : Bounds.Step src pc slots port) : Attempt (Block src pc slots port) := do
  match hs : step.args with
  | .bounded id 0 count::rest =>
    if step.bind && 1 < count && count ≤ Context.indexLimit then
      let mut cases : List (IndexCases.Arm src (pc+1) rest port × Sites) := []
      let mut left := fuel
      for i in [:count] do
        let tail ← recur (.literal (.ofNat i)::rest) (fresh+1) left
        cases := (⟨.ofNat i,tail.region⟩,tail.sites)::cases
        left := left - tail.sites.weight
      let entries := cases.reverse
      let arms := entries.map Prod.fst
      if ok : arms.map IndexCases.Arm.index = (List.range count).map UInt256.ofNat then
        let region := IndexCases.bounded id count arms ok
        return ⟨step.lift (hs ▸ region),.calculate row (Sites.choices (entries.map Prod.snd))⟩
  | _ => pure ()
  boundedStep row fresh (fun args id => recur args id fuel) step

@[specialize] private def compileBounds {src pc slots} (graph : SourceInfo src) (port : Option Port)
    (barriers : Barriers) (fresh fuel : Nat) (safe : floor port ≤ fresh) (recur : Successor src)
    (row : Row) (plan : Bounds.Plan src pc slots port) : Attempt (Block src pc slots port) := do
  let arms (d : Decision src pc slots) (scope : Option Port) (stopBefore : Barriers) :
      Attempt (Block src pc slots scope) := do
    let zero ← recur scope stopBefore d.addr d.yesArgs fresh fuel
    let one ← recur scope stopBefore (d.jumpPC+1) d.noArgs fresh (fuel-zero.sites.weight)
    return ⟨d.split zero.region one.region,.branch row zero.sites one.sites⟩
  match plan with
  | .step step =>
    boundedStep row fresh (fun args n => recur port barriers (pc+1) args n fuel) step
  | .split d caller => oneResult graph port barriers fresh fuel safe recur caller (arms d)
  | .guard onZero d =>
    let bs := barriers.enter port
    if onZero then
      if let .ok one ← tried (recur none bs (d.jumpPC+1) d.noArgs fresh fuel) then
        let zero ← recur port barriers d.addr d.yesArgs fresh (fuel-one.sites.weight)
        return ⟨d.guardIf true zero.region one.region,.shared (.branch row .returnedWords one.sites) zero.sites⟩
    else
      if let .ok zero ← tried (recur none bs d.addr d.yesArgs fresh fuel) then
        let one ← recur port barriers (d.jumpPC+1) d.noArgs fresh (fuel-zero.sites.weight)
        return ⟨d.guardIf false zero.region one.region,.shared (.branch row zero.sites .returnedWords) one.sites⟩
    arms d port barriers

/-- A loop can carry just a changing prefix. Both the backedge and each
    exit are checked against the suffix visible at the original header. -/
@[specialize] private def compileDestination {src pc} {slots : List Arg} (graph : SourceInfo src) (port : Option Port)
    (barriers : Barriers) (fresh fuel : Nat) (safe : floor port ≤ fresh)
    (checked : Valid src pc .JUMPDEST none) (cap : slots.length ≤ 1024)
    (recur : Successor src) : Attempt (Block src pc slots port) := do
  let row := sourceRow src pc .JUMPDEST
  let hint := if graph.exits.isEmpty then none
    else graph.exits.lookupSlots graph.targets pc.toNat slots
  let buildLoop (after : Option Port) (saved : Saved) (start : Nat) : Attempt (Block src pc slots after) := do
    let init := active slots saved
    let chosen := Loops.layoutAt graph.targets pc init start saved
    let h := chosen.1
    let layout := chosen.2
    if good : slots = init ++ saved.args ∧ Loops.fitsLayout h.fixed init = true ∧
        h.fixed.length + saved.args.length ≤ 1024 ∧ floor (some (h.inLoop after)) ≤ start then
      let args := Loops.slotNames layout.names h.fixed ++ saved.args
      let inner ← recur (some (h.inLoop after)) (barriers.enter port) (pc+1) args
        (start+2*layout.names.length) fuel
      -- A propagated constant can remove the only latch. A body that only
      -- breaks or halts has type Never and cannot bind a next iteration.
      -- Recheck the ordinary path instead of inventing a returning edge.
      unless inner.sites.returns do
        let t ← recur after (barriers.enter port) (pc+1) slots start fuel
        return ⟨destination checked cap t.region,.wire (meterInOperand t.region.body) row t.sites⟩
      let loop := Loops.wrap layout checked good.2.2.1 good.2.2.2 init good.2.1 inner.region
      return ⟨by rw [good.1]; exact loop,.loop layout.names.isEmpty row inner.sites⟩
    else reject pc "invalid loop layout"
  let natural (saved : Saved) : Attempt (Block src pc slots port) := do
    match ← tried (buildLoop port saved fresh) with
    | .ok loop => return loop
    | .error failure =>
      match target : port.bind Port.exit with
      | some dest =>
        if failure.blocked.isSome && failure.pc == dest.pc.toNat then
          let loop ← buildLoop (some ⟨dest,none,[],{}⟩) saved fresh
          return ⟨Loops.passExit target loop.region,.outerExit loop.sites⟩
        else throw failure
      | none => throw failure
  if let some (exit,kept) := hint then
    let args := Context.operands exit.stack
    let plan (saved : Saved) (below : saved.limit ≤ fresh) : Attempt (Block src pc slots port) := do
      if graph.excluded.contains exit.pc ||
          port.any (fun h => h.pc.toNat == exit.pc && fits h.toOutlet args) then return ← natural saved
      let chosen := Loops.layoutAt graph.targets (.ofNat exit.pc) (active args saved) fresh saved
      let out := chosen.1
      let layout := chosen.2
      let prefixLoop ← buildLoop (some {out with exit := port.bind Port.exit}) saved (fresh+layout.names.length)
      let next ← recur port barriers out.pc (Loops.slotNames layout.names out.fixed ++ saved.args)
        (fresh + layout.names.length) (fuel-prefixLoop.sites.weight)
      return ⟨Loops.join layout safe below prefixLoop.region next.region,.shared prefixLoop.sites next.sites⟩
    let saved := capture slots kept fresh
    if ok : ¬saved.args.isEmpty = true ∧ saved.limit ≤ fresh then
      match ← tried (plan saved ok.2) with
      | .ok loop => return loop
      | .error issue =>
        unless issue.changed.any (fun q => (q.pc == pc || q.pc.toNat == exit.pc) && q.saved == saved) do
          throw issue
    return ← plan .empty (Nat.zero_le fresh)
  match ← tried (recur port barriers (pc+1) slots fresh fuel) with
  | .ok t => return ⟨destination checked cap t.region,.wire (meterInOperand t.region.body) row t.sites⟩
  | .error issue =>
    unless issue.again.any (fun k => k.1 == pc.toNat && k.2 == shapeKey graph.targets slots) do
      throw issue
    natural .empty

private structure Alternatives {src} (g : SourceInfo src) (a : Arg) (args : List Arg) (port : Option Port) where
  arms : List (Indirect.Arm src args port)
  complete : arms.map Indirect.Arm.addr = Indirect.destinations g a
  branches : List Sites

/-- Charge the label scan before exploring alternatives and share the
    remaining output budget across all arms. The failure leaf performs
    the original bad jump, including the instruction's own gas test. -/
@[specialize] private def alternatives {src} (g : SourceInfo src) (pc : UInt256) (a : Arg) (args : List Arg)
    (port : Option Port) (row : Row) (budget : Nat)
    (recur : (dest : UInt256) → Nat → Attempt (Block src dest args port)) :
    Attempt (Alternatives g a args port) := do
  spend pc (match a with | .choices _ labels => labels.length | _ => g.targets.index.size)
  let targets := Indirect.destinations g a
  -- A scaled sum can cover a dense interval of in-image offsets.
  -- Only in the last retry, allow the finite-switch cap for that
  -- case. The generic bad-jump leaf remains for all non-labels.
  let limit := match a with
    | .choices .. => 128
    | .bounded _ _ hi =>
      if g.scaledTargets && hi ≤ src.size && pc.toNat ≥ 2 &&
          src[pc.toNat-2]? == some 0x1b && src[pc.toNat-1]? == some 0x01 then 128 else 32
    | _ => 32
  if targets.length > limit then reject pc "too many computed jump destinations"
  let mut choices : List (Indirect.Arm src args port × Sites) := []
  let mut left := budget
  for addr in targets do
    if dest : g.targets.accepts addr.toNat then
      let t ← recur addr left
      let sites := Sites.wire (meterInOperand t.region.body) row t.sites
      choices := (⟨addr,g.target dest,t.region⟩,sites)::choices
      left := left - sites.weight
    else reject pc "invalid computed jump label"
  let entries := choices.reverse
  let arms := entries.map Prod.fst
  if ok : arms.map Indirect.Arm.addr = targets then
    return ⟨arms,ok,entries.map Prod.snd⟩
  else reject pc "incomplete computed jump destinations"

/-- Only a finite operand whose every label has survived physical
    validation can drop its failure leaf. The ordinary rule handles
    unknown or invalid destinations, including their fault priority. -/
@[specialize] private def indirectJump {src pc a rest port} (graph : SourceInfo src)
    (site : Valid src pc .JUMP none) (cap : (a::rest : List Arg).length ≤ 1024+1)
    (row : Row) (alt : Alternatives graph a rest port) : Block src pc (a::rest) port := Id.run do
  match eq : a with
  | .choices id labels =>
    if let some last := alt.arms.getLast? then
      let arms := alt.arms.dropLast
      let addresses := arms.map Indirect.Arm.addr
      if ok : ∀ n ∈ labels, UInt256.ofNat n ∈ addresses ∨ UInt256.ofNat n = last.addr then
        return ⟨by rw [eq]; exact Indirect.covered site cap arms last ok,Sites.choices alt.branches⟩
  | _ => pure ()
  return ⟨Indirect.jump graph site cap alt.arms alt.complete,Sites.choices (alt.branches ++ [.terminal row])⟩

/-- On a shared menu, keep the same code and provenance for disjoint
    caller refinements. The direct form only applies to a proved singleton. -/
@[specialize] private def checkedReturn? {src pc a rest port} (graph : SourceInfo src)
    (site : Valid src pc .JUMP none) (cap : (a::rest : List Arg).length ≤ 1024+1)
    (row : Row) (recur : (dest : UInt256) → Attempt (Block src dest rest port)) :
    Attempt (Option (Block src pc (a::rest) port)) := do
  match ae : a with
  | .choices id labels =>
    match he : port with
    | some h =>
      if let some menu := graph.sharedReturns[(pc.toNat,rest.length)]? then
        spend pc (labels.length + menu.length)
        if let some arms := ReturnCases.alternatives? graph h rest labels menu then
          if all : ∀ n ∈ labels, UInt256.ofNat n ∈ arms.map ReturnCases.Arm.addr then
            let sites := arms.map (fun arm => Sites.wire (meterInOperand arm.text) row
              {Sites.returnedWords with tree := .forwarded arm.addr.toNat arm.tag.toNat rest})
            return some ⟨by subst a; subst port; exact ReturnCases.jump site cap arms all,
              .choices sites⟩
    | none => pure ()
    match found : labels with
    | [n] =>
      let addr := UInt256.ofNat n
      if dest : graph.targets.accepts addr.toNat then
        spend pc 1
        let tail ← recur addr
        return some ⟨by subst a; subst labels; exact ReturnCases.singleton site cap (graph.target dest) tail.region,
          .wire (meterInOperand tail.region.body) row tail.sites⟩
    | _ => pure ()
    return none
  | _ => return none

@[specialize] private def indirectIf {src pc slots port} (graph : SourceInfo src)
    (site : Valid src pc .JUMPI none) (cap : slots.length ≤ 1024+2) (row : Row)
    (budget : Nat) (recur : (dest : UInt256) → (args : List Arg) → Nat → Attempt (Block src dest args port)) :
    Attempt (Block src pc slots port) := do
  match h : slots with
  | a::c::rest =>
    let alt ← alternatives graph pc a rest port row budget (fun dest => recur dest rest)
    let sites := Sites.choices (alt.branches ++ [.terminal row])
    match k : c with
    | .literal cond =>
      if ne : cond.toNat ≠ 0 then
        return ⟨by
            subst slots; subst c
            exact Indirect.always graph site cap ne alt.arms alt.complete,sites⟩
      else reject pc "inconsistent literal branch"
    | _ =>
      let no ← recur (pc+1) rest (budget-sites.weight)
      let skip := Sites.wire (meterInOperand no.region.body) row no.sites
      return ⟨by subst slots; exact Indirect.conditional graph site cap alt.arms alt.complete no.region,
        Sites.choices [skip,sites]⟩
  | _ => reject pc "operand stack underflow"

@[inline] private def checkScope (pc : UInt256) (port : Option Port) (fresh : Nat) :
    Attempt (PLift (floor port ≤ fresh)) :=
  if ok : floor port ≤ fresh then pure ⟨ok⟩ else reject pc "conflicting captured binding"

/-- The checked site already reads the byte and computes its physical
    PUSH width. Keep both values available for the source row. -/
@[inline] private def siteRow? (src : ByteArray) (pc : UInt256) {op : Operation} {imm : Imm}
    (rd : DecompilerBase.Formal.decode src pc.toNat = some (op,imm)) :
    Option (PLift (Valid src pc op imm) × Row) :=
  match pos : src[pc.toNat]? with
  | none => none
  | some byte =>
    let n := pushWidth byte
    if complete : n ≤ src.size - (pc.toNat+1) then
      some (⟨by simp [Valid,pos,show pushWidth byte ≤ src.size - (pc.toNat+1) from complete,rd]⟩,
        ⟨pc.toNat,1+n,byte.toNat,Gas.baseCost .Osaka op⟩)
    else none

private theorem siteRow?_eq (src : ByteArray) (pc : UInt256) {op : Operation} {imm : Imm}
    (rd : DecompilerBase.Formal.decode src pc.toNat = some (op,imm)) :
    siteRow? src pc rd = (checkedSite? src pc rd).map (fun x => (x,sourceRow src pc op)) := by
  unfold siteRow? checkedSite?
  split <;> split <;> simp_all [sourceRow]
  rename_i a ha b hb
  cases Option.some.inj (ha.symm.trans hb)
  rfl

/-- SWAP always exchanges the first item with a deeper item. -/
private def swapTop (slots : List Arg) (i : Nat) := slots.exchange 0 (i+1)

@[inline] private def exchangeTop (slots : List Arg) (i : Nat) : Option (List Arg) := do
  let head::tail := slots | none
  let other ← tail[i]?
  return other::tail.set i head

@[csimp] private theorem swapTop_eq : swapTop = exchangeTop := by
  funext slots i
  cases slots with
  | nil => rfl
  | cons head tail =>
    simp [swapTop,List.exchange,exchangeTop]

private def advancePC (pc : UInt256) (n : Nat) := pc + UInt256.ofNat n

/-- The usual successor fits without modular reduction. Keep the
    reference addition whenever either the increment or the sum wraps. -/
@[inline] private def checkedPC (pc : UInt256) (n : Nat) : UInt256 :=
  if h : pc.toNat+n < UInt256.size then ⟨⟨pc.toNat+n,h⟩⟩ else pc + UInt256.ofNat n

@[csimp] private theorem advancePC_eq : advancePC = checkedPC := by
  funext pc n
  unfold advancePC checkedPC
  split
  · rename_i h
    have hn : n < UInt256.size := by omega
    apply congrArg UInt256.mk
    apply Fin.ext
    change (pc.toNat + n % UInt256.size) % UInt256.size = pc.toNat+n
    rw [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt h]
  · rfl

namespace Search

private def compileAt {src : ByteArray} (graph : SourceInfo src) (visited : Visited) (port : Option Port) (barriers : Barriers) (pc : UInt256) (slots : List Arg) (fresh : Nat) :
    Nat → Attempt (Block src pc slots port)
  | 0 => reject pc "structured instruction budget exhausted"
  | fuel+1 => do
    spend pc (visitCost src pc.toNat slots.length)
    let ⟨safe⟩ ← checkScope pc port fresh
    match hp : port with
    | some h =>
      if let some returned ← atPort src pc slots h then return hp ▸ returned
    | none => pure ()
    if let some outer := barriers.find? pc slots then
      throw {pc := pc.toNat,reason := "candidate crosses an enclosing continuation",blocked := some outer}
    if done : src.size ≤ pc.toNat ∧ slots.length ≤ 1024 then
      return ⟨Faults.implicitStop slots done.1 done.2,.implicitStop⟩
    let some ⟨(op,imm),rd⟩ := fetch? src pc.toNat | do
      if missing : DecompilerBase.Formal.decode src pc.toNat = none then
        return ⟨Faults.unknown slots missing,.terminal ⟨pc.toNat,1,(src[pc.toNat]?.getD 0).toNat,0⟩⟩
      else reject pc "inconsistent instruction metadata"
    let mut path := visited
    if let .StackMemFlow .JUMPDEST := op then
      let (again, next) := Recurrence.record graph.targets path pc.toNat slots
      if again then
        throw {
          pc := pc.toNat, reason := "unclosed recurrent control-flow context",
          again := some (pc.toNat,shapeKey graph.targets slots)}
      path := next
    if cap : slots.length+op.pushArity ≤ 1024+op.popArity then
      if let some (⟨checked⟩,row) := siteRow? src pc (op := op) (imm := imm) rd then
        if slots.length < op.popArity then
          if let some t := Faults.underflow? (port := port) checked cap then
            return ⟨t,.terminal row⟩
          else return ← reject pc "operand stack underflow in effectful instruction"
        let compileBranch := compileDecision (pc := pc) (slots := slots) graph port barriers fresh fuel safe
          (fun p bs point args id amount => compileAt graph path p bs point args id (min amount fuel))
        if comparisonCandidate op then
          if h : imm = none then
            if let some step := Bounds.fixedComparison? (port := port) (op := op) slots (h ▸ checked) then
              return ← boundedStep row fresh
                (fun stack id => compileAt graph path port barriers (advancePC pc 1) stack id fuel) step
        if let .CompBit .EQ := op then
          if let some gate := SelectorGuard.recognize graph pc slots fresh safe then
            let extra := gate.leading.length+3
            spend pc (extra * stepCost (slots.length+1))
            let yes ← compileAt graph path port barriers gate.addr gate.args (fresh+1) (fuel-extra)
            let no ← compileAt graph path port barriers (gate.jumpPC+1) gate.args (fresh+1)
              (fuel-extra-yes.sites.weight)
            let branch := Sites.branch (sourceRow src gate.jumpPC .JUMPI) yes.sites no.sites gate.leading
            let read := Sites.bind (sourceRow src (pc+1+2) .CALLDATASIZE) branch
            let push := sourceRow src (advancePC pc 1) (.Push ⟨1⟩)
            return ⟨gate.build yes.region no.region,.wire true row (.wire true push read)⟩
        if branchCandidate op then
          if let some d := Predicate.recognize graph pc op slots then
            -- A multi-entry menu stores its physical destinations in
            -- the route index. Fusing across one can bypass the only
            -- point where the stack and caller layout are checked.
            let reserved := d.leading.any fun r => r.opcode == 0x5b &&
              (port.toList++barriers.ports).any fun h =>
                h.pc.toNat == r.pc || h.exit.any (·.pc.toNat == r.pc) ||
                (graph.uniformReturns && h.index.contains r.pc)
            unless reserved do return ← compileBranch d
        if loadCandidate op then
          if let some plan := Calldata.recognize src pc op slots fresh then
            let n := plan.arithmetic.length
            for j in [:n] do spend pc (stepCost (plan.rest.length + n - j))
            let t ← compileAt graph path port barriers (plan.atLoad+1) (.local fresh::plan.rest)
              (fresh+1) (fuel-n)
            let sites := Sites.bind (sourceRow src plan.atLoad .CALLDATALOAD) t.sites
            return ⟨plan.lift safe t.region,plan.arithmetic.foldr (Sites.wire true) sites⟩
        let build : (o : Operation) → (arg : Imm) → Valid src pc o arg →
            slots.length+o.pushArity ≤ 1024+o.popArity → Attempt (Block src pc slots port) := fun
        | .StopArith .STOP,none,checked,cap => do
          return ⟨halt .stop slots checked cap,.terminal row⟩
        | .System .INVALID,none,checked,cap => do
          return ⟨halt .invalid slots checked cap,.terminal row⟩
        | .Push p,arg,checked,cap => do
          let some ⟨(v,w),rule⟩ := pushInput? p arg | reject pc "invalid PUSH encoding"
          if v == 1 || v == 31 then
            if let some plan := StorageLength.recognize src pc v w slots fresh then
              -- Heights at each remaining checkpoint above the unmodified stack.
              for height in plan.heights do spend pc (stepCost (plan.rest.length+height))
              let tail ← compileAt graph path port barriers plan.next (.local fresh::plan.rest)
                (fresh+1) (fuel-plan.leading.length)
              return ⟨plan.lift safe tail.region,.decoded plan.leading plan.last tail.sites⟩
          if !graph.nameWords.isEmpty && graph.nameWords.contains pc.toNat && v.toNat ≥ 2^128 then
            if free : Fresh fresh slots then
              if let .ok tail ← tried (compileAt graph path port barriers (advancePC pc w)
                  (.local fresh::slots) (fresh+1) fuel) then
                let named := WordNames.name v slots fresh free safe tail.region
                return ⟨push p arg checked cap v w rule named,.calculate row tail.sites⟩
          let tail ← compileAt graph path port barriers (advancePC pc w) (.literal v::slots) fresh fuel
          return ⟨push p arg checked cap v w rule tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
        | .StackMemFlow .JUMPDEST,none,checked,cap => do
          compileDestination (slots := slots) graph port barriers fresh fuel safe checked cap
            (fun p bs point args id amount => compileAt graph path p bs point args id (min amount fuel))

        | .StackMemFlow .PC,none,checked,cap => do
          let t ← compileAt graph path port barriers (advancePC pc 1) (.literal pc::slots) fresh fuel
          return ⟨sourcePC checked cap t.region,.wire (meterInOperand t.region.body) row t.sites⟩
        | .StackMemFlow .POP,none,checked,cap => do
          match hs : slots with
          | [] => reject pc "operand stack underflow"
          | _::rest =>
            let tail ← compileAt graph path port barriers (advancePC pc 1) rest fresh fuel
            return ⟨by subst slots; exact pop checked cap tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
        | .Dup d,none,checked,cap => do
          match found : slots[d.idx.val]? with
          | none => reject pc "operand stack underflow"
          | some a =>
            let tail ← compileAt graph path port barriers (advancePC pc 1) (a::slots) fresh fuel
            return ⟨dup d a found checked cap tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
        | .Swap d,none,checked,cap => do
          match found : swapTop slots d.idx.val with
          | none => reject pc "operand stack underflow"
          | some after =>
            let tail ← compileAt graph path port barriers (advancePC pc 1) after fresh fuel
            return ⟨swap d found checked cap tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
        | .StopArith .EXP,none,checked,cap => do
          match hs : slots with
          | .literal x::.literal y::rest =>
            let value := powerRule.value [x,y]
            let t ← compileAt graph path port barriers (advancePC pc 1) (.literal value::rest) fresh fuel
            return ⟨by
                subst slots
                exact constantMetered (static := [x,y]) powerRule checked [.literal x,.literal y] rest
                  rfl rfl cap t.region,
              .wire (meterInOperand t.region.body) row t.sites⟩
          | x::y::rest =>
            if freshOK : Fresh fresh rest then
              let t ← compileAt graph path port barriers (advancePC pc 1) (.local fresh::rest) (fresh+1) fuel
              return ⟨by subst slots; exact calculation powerRule checked [x,y] rest rfl cap fresh freshOK safe t.region,
                .calculate row t.sites⟩
            else reject pc "inconsistent instruction metadata"
          | _ => reject pc "operand stack underflow"
        | .StackMemFlow .JUMP,none,checked,cap => do
          match hs : slots with
          | .literal addr::rest =>
            if dest : graph.targets.accepts addr.toNat then
              if let some (layout,kept) := (if graph.joinAtBranch then none else graph.returnsAt (advancePC pc 1) rest) then
                if !(port.toList++barriers.ports).any (fun h => covers h (advancePC pc 1) layout) then
                  let plan (held : Saved) (below : held.limit ≤ fresh) :
                      Attempt (Option (Block src pc slots port)) := do
                    let chosen := Loops.layoutAt graph.targets (advancePC pc 1) (active layout held) fresh held
                    let h := chosen.1
                    let p := chosen.2
                    let entry := {h with exit := port.bind Port.exit}
                    match ← tried (compileAt graph path (some entry) (barriers.enter port) addr rest fresh fuel) with
                    | .ok first =>
                      if first.sites.returns then
                        let tail ← compileAt graph path port barriers h.pc (Loops.slotNames p.names h.fixed ++ h.saved.args)
                          (fresh+p.names.length) (fuel-first.sites.weight)
                        return some ⟨by subst slots; exact Loops.join p safe below (jump checked cap (graph.target dest) first.region) tail.region,
                          .shared (.wire (meterInOperand first.region.body) row first.sites) tail.sites⟩
                    | .error issue =>
                      if issue.changed == some h.toOutlet then return none
                      if issue.changed.isSome then throw issue
                    return none
                  -- A call may have a large stack of suspended callers.
                  -- Only return its own results if every path preserves
                  -- those callers. A changed suffix requires the full tuple.
                  let held := capture layout kept fresh
                  if ok : ¬held.args.isEmpty = true ∧ held.limit ≤ fresh then
                    if let some block ← plan held ok.2 then return block
                  if let some block ← plan .empty (Nat.zero_le fresh) then return block
              let tail ← compileAt graph path port barriers addr rest fresh fuel
              return ⟨by subst slots; exact jump checked cap (graph.target dest) tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
            else
              return ⟨by subst slots; exact Faults.badJump checked cap (graph.notTarget dest),.terminal row⟩
          | a::rest =>
            unless graph.allowIndirect do
              throw {pc := pc.toNat,reason := "unresolved jump destination",lost := a.binding}
            if !graph.sharedReturns.isEmpty then
              if let some plan ← checkedReturn? (a := a) (rest := rest) (port := port) graph checked
                  (by subst slots; exact cap) row
                  (fun addr => compileAt graph path port barriers addr rest fresh fuel) then
                return hs ▸ plan
            let alt ← alternatives graph pc a rest port row fuel
              (fun addr left => compileAt graph path port barriers addr rest fresh (min left fuel))
            return hs ▸ indirectJump graph checked (by subst slots; exact cap) row alt
          | [] => reject pc "operand stack underflow"
        | .StackMemFlow .JUMPI,none,checked,cap => do
          match hs : slots with
          | a::c::rest =>
            if zero : (Bounds.interval c).2 ≤ 1 then
              let no ← compileAt graph path port barriers (advancePC pc 1) rest fresh fuel
              return ⟨by subst slots; exact Indirect.skip checked cap zero no.region,
                .wire (meterInOperand no.region.body) row no.sites⟩
            match ha : a with
            | .literal addr =>
              if dest : graph.targets.accepts addr.toNat then
                if nz : 0 < (Bounds.interval c).1 then
                  let yes ← compileAt graph path port barriers addr rest fresh fuel
                  return ⟨by subst slots; subst a; exact Indirect.direct checked cap (graph.target dest) nz yes.region,
                    .wire (meterInOperand yes.region.body) row yes.sites⟩
                compileBranch (by subst slots; subst a; exact Predicate.word checked cap (graph.target dest))
              else
                if nz : 0 < (Bounds.interval c).1 then
                  return ⟨by subst slots; subst a; exact Indirect.invalid checked cap (graph.notTarget dest) nz,
                    .terminal row⟩
                let no ← compileAt graph path port barriers (advancePC pc 1) rest fresh fuel
                return ⟨by subst slots; subst a; exact Faults.badIf checked cap (graph.notTarget dest) no.region,
                  .badIf row no.sites⟩
            | _ =>
              if graph.allowIndirect then
                indirectIf (slots := slots) graph checked cap row fuel
                  (fun dest args left => compileAt graph path port barriers dest args fresh (min left fuel))
              else reject pc "unresolved conditional destination"
          | _ => reject pc "operand stack underflow"
        | .System .SELFDESTRUCT,none,checked,cap => do
          match hs : slots with
          | addr::rest => return ⟨by subst slots; exact destroy addr rest checked cap,.terminal row⟩
          | [] => reject pc "operand stack underflow"
        | .System .RETURN,none,checked,cap => do
          match hs : slots with
          | p::n::rest =>
            if zero : n = .literal 0 then
              return ⟨by subst slots; subst n; exact emptyWindow .returned p rest checked cap,.terminal row⟩
            return ⟨by subst slots; exact window .returned p n rest checked cap,.terminal row⟩
          | _ => reject pc "operand stack underflow"
        | .System .REVERT,none,checked,cap => do
          match hs : slots with
          | p::n::rest =>
            if zero : n = .literal 0 then
              return ⟨by subst slots; subst n; exact emptyWindow .reverted p rest checked cap,.terminal row⟩
            return ⟨by subst slots; exact window .reverted p n rest checked cap,.terminal row⟩
          | _ => reject pc "operand stack underflow"
        | .StackMemFlow .MSIZE,none,checked,cap => do
          if free : Fresh fresh slots then
            let t ← compileAt graph path port barriers (advancePC pc 1) (.local fresh::slots) (fresh+1) fuel
            return ⟨Bytes.paidSize slots checked cap fresh free safe t.region,.calculate row t.sites⟩
          else reject pc "conflicting live binding"
        | .StackMemFlow .MLOAD,none,checked,_ => do
          if let some frame := Packed.lookup graph.errors pc.toNat then
            if let some plan := Immutable.errorFrame? graph frame sourceRow (visitCost src) pc slots fresh (fuel+1) then
              spend pc (plan.work-stepCost slots.length)
              return ⟨plan.suffix.region,⟨.immutable plan.sites,plan.count,false,false,0⟩⟩
          if let some plan := Packed.reload? graph sourceRow (visitCost src) pc slots fresh (fuel+1) port false then
            spend pc (plan.work - stepCost slots.length)
            let t ← compileAt graph path port barriers plan.next plan.args plan.fresh (fuel - (plan.count - 1))
            let writes := plan.sites.any fun s => match s with | .charge true .. => true | _ => false
            let sites := if writes then
                ⟨.packed plan.sites t.sites.tree,plan.count+t.sites.count,t.sites.returns,t.sites.breaks,t.sites.grouped⟩
              else Sites.simplified plan.sites t.region.body t.sites
            return ⟨Packed.resume (plan.lift t.region),sites⟩
          match hs : slots with
          | p::rest =>
            if good : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
              let t ← compileAt graph path port barriers (advancePC pc 1) (.local fresh::rest) (fresh+1) fuel
              return ⟨by subst slots; exact Bytes.readWord p rest checked good.1 fresh good.2 safe t.region,
                .calculate row t.sites⟩
            else reject pc "invalid stack or live binding"
          | _ => reject pc "operand stack underflow"
        | .Keccak .KECCAK256,none,checked,_ => do
          match hs : slots with
          | p::n::rest =>
            if good : rest.length+2 ≤ 1024 ∧ Fresh fresh rest then
              let t ← compileAt graph path port barriers (advancePC pc 1) (.local fresh::rest) (fresh+1) fuel
              let fields := (graph.packed.packets[pc.toNat]?.map Packed.layout).getD []
              return ⟨by subst slots; exact Bytes.hash p n rest checked good.1 fresh good.2 safe t.region fields,
                .calculate row t.sites⟩
            else reject pc "invalid stack or live binding"
          | _ => reject pc "operand stack underflow"
        | .StackMemFlow .MSTORE,none,checked,_ => do
          if !graph.tableWindows.isEmpty then
            if let some (packet,load) := Packed.table? graph barriers.ports (visitCost src) pc slots fresh (fuel+1) port then
              spend pc (packet.work-stepCost slots.length)
              let t ← compileAt graph path port barriers packet.next packet.args packet.fresh
                (fuel - (packet.count - 1))
              let suffix := Sites.calculate load t.sites
              return ⟨Packed.resume (packet.lift t.region),
                ⟨.packed packet.sites suffix.tree,packet.count+t.sites.count,t.sites.returns,t.sites.breaks,t.sites.grouped⟩⟩
          if let some packet := Packed.recognize src graph.packed graph.frames graph.keys sourceRow
              (visitCost src) pc slots fresh (fuel+1) port <|>
              Packed.reload? graph sourceRow (visitCost src) pc slots fresh (fuel+1) port true then
            spend pc (packet.work - stepCost slots.length)
            let t ← compileAt graph path port barriers packet.next packet.args packet.fresh
              (fuel - (packet.count - 1))
            return ⟨Packed.resume (packet.lift t.region),
              ⟨.packed packet.sites t.sites.tree,packet.count+t.sites.count,t.sites.returns,t.sites.breaks,t.sites.grouped⟩⟩
          write? false checked fresh (fuel+1) (fun args id => compileAt graph path port barriers (advancePC pc 1) args id fuel)
        | .StackMemFlow .MSTORE8,none,checked,_ =>
          write? true checked fresh (fuel+1) (fun args id => compileAt graph path port barriers (advancePC pc 1) args id fuel)
        | operation,none,checked,cap => do
          if let some plan := Bounds.recognize graph slots checked fresh safe then
            return ← compileBounds graph port barriers fresh fuel safe
              (fun p bs point args id amount => compileAt graph path p bs point args id (min amount fuel)) row plan
          if cmp : operation = .SLT then
            match hs : slots with
            | .signed id false::.literal z::rest =>
              if good : z = 0 ∧ rest.length+1 ≤ 1024 then
                let after := Arg.literal 0::rest
                let t ← compileAt graph path port barriers (advancePC pc 1) (after.map SignedBranch.plain) fresh fuel
                let region := SignedBranch.foldTest id rest (cmp ▸ checked) good.2 (SignedBranch.forget after t.region)
                return ⟨by rw [hs,good.1]; exact region,.wire (meterInOperand t.region.body) row t.sites⟩
            | _ => pure ()
            if let some split := SignedBranch.split? graph pc slots (cmp ▸ checked) then
              return ← compileSign graph port barriers fresh fuel safe
                (fun p bs point args id amount => compileAt graph path p bs point args id (min amount fuel)) split
          if sub : operation = .SUB then
            match hs : slots with
            | .literal z::.signed id true::rest =>
              if good : z = 0 ∧ rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
                let t ← compileAt graph path port barriers (advancePC pc 1) (.signed fresh false::rest) (fresh+1) fuel
                let region := SignedBranch.negate id rest (sub ▸ checked) good.2.1 fresh good.2.2 safe t.region
                return ⟨by rw [hs,good.1]; exact region,.calculate row t.sites⟩
            | _ => pure ()
          if shl : operation = .SHL then
            if graph.allowIndirect then
              if graph.scaledTargets then
                if let some step := Bounds.stride? (port := port) slots (shl ▸ checked) fresh safe then
                  return ← boundedStep row fresh
                    (fun args id => compileAt graph path port barriers (advancePC pc 1) args id fuel) step
              if let some plan := CodeTable.shifted? (port := port) (shl ▸ checked) slots fresh safe then
                let extra := plan.beforeCopy.length + plan.beforeShift.length + 1
                spend pc (plan.entries + extra * stepCost (slots.length+1))
                let t ← compileAt graph path port barriers plan.jumpPC plan.args (fresh+1) (fuel-extra)
                let read := plan.beforeShift.foldr (Sites.wire true) (Sites.calculate plan.shift t.sites)
                let sites := plan.beforeCopy.foldr (Sites.wire true) (Sites.buffer plan.copy read)
                return ⟨plan.lift t.region,sites⟩
          if copy : operation = .CODECOPY then
            match hs : slots with
            | .literal dst::.literal off::.literal len::rest =>
              if ok : dst = 30 ∧ len = 2 ∧ rest.length+1 ≤ 1024 then
                if let some shape := CodeTable.dispatch? src pc then
                  spend pc (stepCost rest.length + stepCost (rest.length+1))
                  let dest := CodeTable.target src off
                  let tail ← compileAt graph path port barriers (shape.loadPC+1) (.literal dest::rest) fresh (fuel-2)
                  let region := CodeTable.lift off (copy ▸ checked) shape ok.2.2 tail.region
                  let push := sourceRow src (advancePC pc 1) (.Push shape.zero.op)
                  let read := sourceRow src shape.loadPC .MLOAD
                  let fault := Sites.terminal (sourceRow src (shape.loadPC+1) .JUMP)
                  return ⟨by rw [hs,ok.1,ok.2.1]; exact region,
                    .buffer row (.wire false push (.branch read tail.sites fault))⟩
            | _ => pure ()
            if let some plan := TableValue.recognize (copy ▸ checked) slots fresh safe then
              let extra := plan.leading.length+1
              spend pc (extra * stepCost (slots.length-2))
              let tail ← compileAt graph path port barriers (plan.atLoad+1) plan.args (fresh+1) (fuel-extra)
              let read := Sites.calculate (sourceRow src plan.atLoad .MLOAD) tail.sites
              return ⟨plan.lift tail.region,.buffer row (plan.leading.foldr (Sites.wire true) read)⟩
          if let some bit := Predicate.bitPlan? slots checked fresh safe then
            spend pc (stepCost slots.length)
            let t ← compileAt graph path port barriers (pc+1+1) bit.args (fresh+1) (fuel-1)
            return ⟨bit.lift t.region,.decoded [row] (sourceRow src (advancePC pc 1) .ISZERO) t.sites⟩
          if zero : operation = .ISZERO then
            match hs : slots with
            | a::b::rest =>
              if fits : b = a ∧ a.binding.isSome ∧ rest.length+3 ≤ 1024 then
                if let some z := ZeroBranch.at? graph pc then
                  spend pc (stepCost slots.length + stepCost (slots.length+1))
                  let yes ← compileAt graph path port barriers z.addr (.literal 0::rest) fresh (fuel-2)
                  let no ← compileAt graph path port barriers (z.jumpPC+1) (BranchFacts.tighten a (1,UInt256.size)::rest) fresh
                    (fuel-2-yes.sites.weight)
                  let region := ZeroBranch.lift z a rest (zero ▸ checked) fits.2.2 yes.region no.region
                  let pushRow := sourceRow src (advancePC pc 1) (.Push z.push)
                  let jumpRow := sourceRow src z.jumpPC .JUMPI
                  return ⟨by rw [hs,fits.1]; exact region,
                    .wire false row (.wire false pushRow (.branch jumpRow yes.sites no.sites))⟩
            | _ => pure ()
          let next : Next src (advancePC pc 1) port := fun stack id => compileAt graph path port barriers (advancePC pc 1) stack id fuel
          if shr : operation = .SHR then
            if let some field := TableValue.field? (port := port) slots (shr ▸ checked) then
              spend pc (2*stepCost slots.length)
              let tail ← compileAt graph path port barriers (field.atAnd+1) field.args fresh (fuel-2)
              let wire := Sites.wire (meterInOperand tail.region.body)
              let band := sourceRow src field.atAnd .AND
              return ⟨field.lift tail.region,wire row (wire field.literal (wire band tail.sites))⟩
          if graph.scaledTargets then
            if let some step := Bounds.indexWord? slots checked fresh safe <|>
                Bounds.baseStep? slots checked fresh safe then
              return ← boundedStep row fresh next step
          if let some step := TableValue.arithmetic? slots checked fresh safe then
            return ← boundedStep row fresh next step
          if operation ∈ [Operation.MCOPY,.CALLDATACOPY,.CODECOPY,.RETURNDATACOPY,.EXTCODECOPY] then
            if slots.length < operation.popArity then reject pc "operand stack underflow"
            let t ← next (slots.drop operation.popArity) fresh
            let some region := Transfers.compile? operation checked cap t.region | reject pc "invalid copy operands"
            return ⟨region,.buffer row t.sites⟩
          if returned : operation = .RETURNDATASIZE then
            if let some plan := Reply.recognize src pc then
              if good : slots.length+3 ≤ 1024 ∧ Fresh fresh slots ∧ 6 ≤ fuel then
                spend pc (6 * stepCost (slots.length+3))
                let sites := plan.rows.map (Immutable.Site.charge false false) ++ [.terminal plan.last]
                return ⟨Reply.lift plan (returned ▸ checked) slots good.1 fresh good.2.1,
                  .bind row ⟨.immutable sites,6,false,false,4⟩⟩
          if let some a := Read.ofOp operation then
            if Packed.addressRead a then
              if ok : a.op = operation ∧ Fresh fresh slots then
                let t ← next (Packed.readArg a fresh::slots) (fresh+1)
                return ⟨Packed.direct a (ok.1 ▸ checked) slots (by rw [ok.1]; exact cap) fresh ok.2 safe t.region,
                  .bind row t.sites⟩
          if let some plan := Packed.simplify? graph barriers.ports sourceRow (visitCost src) pc operation slots fresh (fuel+1) port then
            spend pc (plan.work-stepCost slots.length)
            let t ← compileAt graph path port barriers plan.next plan.args plan.fresh
              (fuel - (plan.count-1))
            return ⟨Packed.resume (plan.lift t.region),.simplified plan.sites t.region.body t.sites⟩
          let range := if mask : operation = .AND then
              Bounds.mask? slots (mask ▸ checked) fresh safe graph.uniformReturns
            else Bounds.arithmetic? slots checked fresh safe
          if let some step := range then
            if (operation == .MOD || operation == .AND) && Context.indexed src pc.toNat then
              -- A shifted lookup needs the *bounded variable* at SHL.
              -- Splitting it here into literal indices destroys that
              -- evidence and duplicates the entire table lookup.
              if src[pc.toNat+1]? == some 0x60 then
                if let .ok block ← tried (boundedStep row fresh next step) then return block
              return ← indexedStep row fresh fuel
                (fun args id left => compileAt graph path port barriers (advancePC pc 1) args id (min left fuel)) step
            return ← boundedStep row fresh next step
          if let some o := operator? operation then
            if exactOp : o.op = operation then
              return ← scalar? o (exactOp ▸ checked) fresh safe (exactOp ▸ cap) next
            else reject pc "inconsistent instruction metadata"
          if let some k := Creation.ofOp operation then
            if exactOp : k.op = operation then
              return ← creation? k (exactOp ▸ checked) fresh safe (exactOp ▸ cap) next
            else reject pc "inconsistent instruction metadata"
          if isGas : operation = .GAS then
            if let some run := gasMessage? (slots := slots) graph port barriers fresh fuel safe
                (fun p bs point args id amount => compileAt graph path p bs point args id (min amount fuel))
                (isGas ▸ checked) (show slots.length + 1 ≤ 1024 by subst operation; exact cap) then
              return ← run
          if let some k := Message.ofOp operation then
            if exactOp : k.op = operation then
              return ← message? (slots := slots) graph port barriers fresh fuel safe
                (fun p bs point args id amount => compileAt graph path p bs point args id (min amount fuel))
                k (exactOp ▸ checked) (exactOp ▸ cap)
            else reject pc "inconsistent instruction metadata"
          let some ⟨_,o⟩ := intrins? operation | reject pc s!"unsupported operation {reprStr operation}"
          if exactOp : o.op = operation then
            primitive? o (exactOp ▸ checked) fresh safe (exactOp ▸ cap) next
          else reject pc "inconsistent instruction metadata"
        | _,_,_,_ => reject pc "unsupported instruction encoding"
        build op imm checked cap
      else if let some t := Faults.shortPush? src pc slots (port := port) then
        let r := sourceRow src pc op
        return ⟨t,.wire false {r with width := src.size-pc.toNat} .implicitStop⟩
      else reject pc "invalid byte boundary"
    else reject pc "EVM stack capacity exceeded"

termination_by fuel => fuel
decreasing_by all_goals omega

end Search

/-- Seed the bound once. Recursion updates it only when a new port is suspended. -/
def compileAt {src : ByteArray} (graph : SourceInfo src) (visited : Visited) (port : Option Port) (barriers : List Port) (pc : UInt256) (slots : List Arg) (fresh : Nat) :
    Nat → Attempt (Block src pc slots port) :=
  Search.compileAt graph visited port ⟨barriers, ceiling barriers, rfl⟩ pc slots fresh

end Decompiler.High.Flow
