import Decompiler.High.Flow.Relative.Walk
import Decompiler.High.Flow.FramePlan
import Decompiler.High.Flow.Regions

/-!
Validated propagation across regions with fixed memory requirements.
The checked walker rebuilds each block from its full stack and memory
interface. Operations outside this pass's vocabulary may use the normal
compiler with no memory assumptions, including for all outgoing edges.
-/
namespace Decompiler.High.Flow.FrameCompile
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Row Imm)
open Dispatcher (Valid)
open FrameWords (Code image fresh)
open Immutable (wire)

private structure Part (src : ByteArray) (pc : UInt256) (args : List Arg) (port : Option Port)
    (cells : Cells) where
  code : Code src pc args port cells
  sites : Sites

private abbrev Next (src : ByteArray) (port : Option Port) :=
  (pc : UInt256) → (args : List Arg) → (cells : Cells) → Nat → Nat → Attempt (Part src pc args port cells)

private def reject {α} (pc : UInt256) (reason : String) : Attempt α :=
  throw {pc := pc.toNat,reason}

private def ordinary {src} (graph : SourceInfo src) (port : Option Port) (pc : UInt256)
    (args : List Arg) (cells : Cells) (n budget : Nat) : Attempt (Part src pc args port cells) := do
  let b ← compileAt graph {} port [] pc args n budget
  return ⟨FrameWords.asCode (b.region.frame cells),b.sites⟩

private def after {src pc args port cells} (t : Part src pc args port cells) (row : Row) :=
  Sites.wire (meterInOperand t.code.body) row t.sites

/-- No jump target is selected by memory or stack shape alone. Every
    transfer also checks the actual tag, all live words, and the physical
    JUMPDEST. A padded register is never a memory fact. -/
private def send {src} (h : Port) (pc : UInt256) (args : List Arg) (cells : Cells) :
    Attempt (Part src pc args (some h) cells) := do
  let some ⟨r,mem⟩ := (h.index.getD pc.toNat []).find? fun r =>
      r.val.cells == cells && Loops.fitsLayout r.val.fixed args |
    reject pc "memory or stack mismatch at shared entry"
  if ok : r.pc = pc ∧ r.cells = cells ∧ Loops.fitsLayout r.fixed args = true then
    let some transfer := Loops.forwardCells? (src := src) h r mem args ok.2.2 |
      reject pc "different retained frame registers"
    let code := FrameWords.asCode transfer
    return ⟨by rw [← ok.1,← ok.2.1]; exact code,
      {Sites.returnedWords with tree := .forwarded pc.toNat r.tag.toNat args}⟩
  else reject pc "inconsistent memory frame"

private def scalar {src pc port args} (cells : Cells) (o : Metered) (site : Valid src pc o.op none)
    (cap : args.length+o.op.pushArity ≤ 1024+o.op.popArity)
    (n budget : Nat) (safe : floor port ≤ n) (next : Next src port) :
    Attempt (Part src pc args port cells) := do
  let input := args.take o.op.popArity
  let rest := args.drop o.op.popArity
  have eq : input++rest = args := List.take_append_drop ..
  have room : (input++rest).length+o.op.pushArity ≤ 1024+o.op.popArity := eq ▸ cap
  let row := sourceRow src pc o.op
  if arity : input.length = o.op.popArity then
    match fixed : constants input with
    | some vs =>
      let t ← next (pc+1) (.literal (o.value vs)::rest) cells n budget
      let code := FrameWords.metered (port := port) (cells := cells) o site input rest arity room
        t.code.body (by
          intro d s env ks xs ws r inputs kept facts sc inside
          cases (constants_read fixed env).symm.trans inputs
          exact (FrameWords.framed t.code).closes d s env ks _ r
            (by rw [arguments_cons,kept]; rfl) facts sc inside)
      return ⟨eq ▸ code,after t row⟩
    | none =>
      if free : Fresh n rest then
        let t ← next (pc+1) (.local n::rest) cells (n+1) budget
        let code := FrameWords.calculate o site input rest arity room n free safe t.code
        return ⟨eq ▸ code,.calculate row t.sites⟩
      else reject pc "frame binding in use"
  else reject pc "missing scalar operands"

private def effect {src pc port args} (cells : Cells) (a : Effect) (site : Valid src pc a.op none)
    (cap : args.length+a.op.pushArity ≤ 1024+a.op.popArity)
    (n budget : Nat) (safe : floor port ≤ n) (next : Next src port) :
    Attempt (Part src pc args port cells) := do
  let input := args.take a.op.popArity
  let rest := args.drop a.op.popArity
  have eq : input++rest = args := List.take_append_drop ..
  have room : (input++rest).length+a.op.pushArity ≤ 1024+a.op.popArity := eq ▸ cap
  let row := sourceRow src pc a.op
  if ok : input.length = a.op.popArity ∧ Fresh n rest then
    let t ← next (pc+1) (a.shape.slots n rest) cells (n+1) budget
    let sites := Sites.effect a.shape row t.sites
    if independent : Packed.independent a = true then
      let code := Packed.effect a independent site input rest ok.1 room n ok.2 (fresh cells n) safe t.code
      return ⟨eq ▸ code,sites⟩
    if query : a.op = .BALANCE ∨ a.op = .GAS ∨ a.op = .EXTCODESIZE then
      let code := applyFramed a.rule site input rest ok.1 room n ok.2 safe (by
        intro s vs facts
        change HoldsCells cells (runOp a.op (raw s pc vs) none).memory
        rw [FrameCall.query_memory _ query]
        exact facts) (FrameWords.framed t.code)
      return ⟨eq ▸ FrameWords.asCode code,sites⟩
    match logging : a.op with
    | .Log op =>
      let code := FrameWords.log a op logging site input rest ok.1 room n ok.2 safe t.code
      return ⟨eq ▸ code,sites⟩
    | _ => reject pc "untracked frame effect"
  else reject pc "missing effect operands"

private def transfer {src pc args port} (graph : SourceInfo src) (cells : Cells)
    (site : Valid src pc .JUMPI none) (cap : args.length ≤ 1024+2)
    (n budget : Nat) (next : Next src port) : Attempt (Part src pc args port cells) := do
  let row := sourceRow src pc .JUMPI
  match stack : args with
  | .literal addr::c::rest =>
    if valid : graph.targets.accepts addr.toNat then
      have good := graph.target valid
      match ce : c with
      | .literal cond =>
        let t ← next (if cond.toNat = 0 then pc+1 else addr) rest cells n budget
        let code := wire (slots := .literal addr::.literal cond::rest) site
          (by rw [stack,ce] at cap; exact cap) (fun _ _ => rfl) (fun s env vs r vals _ => by
            rw [arguments_cons,arguments_cons] at vals
            cases kept : arguments env rest <;> simp [kept,Arg.word] at vals
            subst vs
            refine ⟨_,rfl,?_⟩
            simp only [callOperation,stepF.stackMemFlow,raw,r.code]
            by_cases z : cond.toNat = 0
            · simp only [ite_eq_left z]; rfl
            · rw [ite_eq_right z,ite_eq_left good,ite_eq_right z]; rfl) t.code
        return ⟨by rw [stack,ce]; exact code,after t row⟩
      | _ =>
        let yes ← next addr rest cells n budget
        let no ← next (pc+1) rest cells n (budget-yes.sites.weight)
        let code := branchFramed (c := c) site (by rw [stack] at cap; exact cap) good
          (FrameWords.framed yes.code) (FrameWords.framed no.code)
        return ⟨stack ▸ FrameWords.asCode code,.branch row yes.sites no.sites⟩
    else
      let no ← next (pc+1) rest cells n budget
      let code := Faults.badIfFramed (c := c) site (by rw [stack] at cap; exact cap)
        (graph.notTarget valid) (FrameWords.framed no.code)
      return ⟨stack ▸ FrameWords.asCode code,.badIf row no.sites⟩
  | _ => reject pc "indirect conditional frame transfer"

private def spend (pc : UInt256) (height : Nat) (cells : Cells) : Attempt Unit := do
  let cost := 1 + height/16 + cells.length
  let remain ← get
  if cost > remain then reject pc "frame search work limit"
  set (remain-cost)

private def invoke {src pc port args} (cells : Cells) (k : Message) (site : Valid src pc k.op none)
    (cap : args.length+k.op.pushArity ≤ 1024+k.op.popArity)
    (n budget : Nat) (safe : floor port ≤ n) (next : Next src port) :
    Attempt (Part src pc args port cells) := do
  let input := args.take k.op.popArity
  let rest := args.drop k.op.popArity
  have eq : input++rest = args := List.take_append_drop ..
  have room : (input++rest).length+k.op.pushArity ≤ 1024+k.op.popArity := eq ▸ cap
  let row := sourceRow src pc k.op
  if ok : input.length = k.op.popArity ∧ Fresh n rest then
    let saved := FrameCall.callCells cells input
    if src[pc.toNat+1]? == some 0x50 then
      if pop : Valid src (pc+1) .POP none ∧ rest.length ≤ 1024 then
        spend (pc+1) (rest.length+1) saved
        let t ← next (pc+1+1) rest saved n (budget-1)
        let resume := FrameReply.discard pop.1 pop.2 (FrameWords.framed t.code)
        let code := FrameCall.invoke (cells := cells) k site input rest ok.1 room resume
        return ⟨eq ▸ FrameWords.asCode code,.message false row (after t (sourceRow src (pc+1) .POP))⟩
    if !FramePlan.splitReply src pc.toNat saved then
      if free : Fresh (n+1) rest then
        let t ← next (pc+1) (.local n::rest) saved (n+2) budget
        let resume := FrameReply.numeric ok.2 free safe (FrameWords.framed t.code)
        let code := FrameCall.invoke (cells := cells) k site input rest ok.1 room resume
        return ⟨eq ▸ FrameWords.asCode code,.message true row t.sites⟩
      else reject pc "frame reply binding in use"
    let yes ← next (pc+1) (.literal 1::rest) saved (n+1) budget
    let no ← next (pc+1) (.literal 0::rest) saved (n+1) (budget-yes.sites.weight)
    let resume := FrameCall.reply n ok.2 safe (FrameWords.framed yes.code) (FrameWords.framed no.code)
    let code := FrameCall.invoke (cells := cells) k site input rest ok.1 room resume
    let a := yes.sites
    let b := no.sites
    let branches := Sites.mk (.choice a.tree b.tree) (a.count+b.count) (a.returns || b.returns)
      (a.breaks || b.breaks) (a.grouped+b.grouped)
    return ⟨eq ▸ FrameWords.asCode code,.message false row branches⟩
  else reject pc "unverified frame call inputs"

private def build {src pc args port} (g : SourceInfo src) (policy : FramePlan.Policy)
    (cells : Cells) (n budget : Nat) (safe : floor port ≤ n) (next : Next src port) :
    (op : Operation) → (imm : Imm) → Valid src pc op imm →
    args.length+op.pushArity ≤ 1024+op.popArity → Attempt (Part src pc args port cells)
  | .Push p,arg,site,cap => do
    let some ⟨(v,w),rule⟩ := pushInput? p arg | reject pc "invalid frame PUSH"
    let t ← next (pc+UInt256.ofNat w) (.literal v::args) cells n budget
    let code := wire site cap (fun _ _ => rfl) (fun s env vs _ vals h => by
      refine ⟨v::vs,?_,paidPush p arg v w rule s pc vs h⟩
      rw [arguments_cons,vals]; rfl) t.code
    return ⟨code,after t (sourceRow src pc (.Push p))⟩
  | .Dup d,none,site,cap => do
    match found : args[d.idx.val]? with
    | some x =>
      let t ← next (pc+1) (x::args) cells n budget
      return ⟨wire site cap (fun _ _ => rfl) (dupStep d x found) t.code,after t (sourceRow src pc (.Dup d))⟩
    | none => reject pc "missing DUP argument"
  | .Swap d,none,site,cap => do
    match found : args.exchange 0 (d.idx.val+1) with
    | some stack =>
      let t ← next (pc+1) stack cells n budget
      return ⟨wire site cap (fun _ _ => rfl) (swapStep d found) t.code,after t (sourceRow src pc (.Swap d))⟩
    | none => reject pc "missing SWAP argument"
  | .StackMemFlow .POP,none,site,cap => do
    match stack : args with
    | _::rest =>
      let t ← next (pc+1) rest cells n budget
      return ⟨by subst args; exact wire site cap (fun _ _ => rfl) popStep t.code,after t (sourceRow src pc .POP)⟩
    | _ => reject pc "missing POP argument"
  | .StackMemFlow .JUMPDEST,none,site,cap => do
    let t ← next (pc+1) args cells n budget
    return ⟨wire site cap (fun _ _ => rfl) (fun _ _ vs _ vals _ => ⟨vs,vals,rfl⟩) t.code,
      after t (sourceRow src pc .JUMPDEST)⟩
  | .StackMemFlow .PC,none,site,cap => do
    let t ← next (pc+1) (.literal pc::args) cells n budget
    return ⟨wire site cap (fun _ _ => rfl) (fun _ _ vs _ vals _ => by
      refine ⟨pc::vs,?_,rfl⟩
      rw [arguments_cons,vals]; rfl) t.code,after t (sourceRow src pc .PC)⟩
  | .StackMemFlow .JUMP,none,site,cap => do
    match stack : args with
    | .literal addr::rest =>
      if valid : g.targets.accepts addr.toNat then
        let t ← next addr rest cells n budget
        return ⟨by subst args; exact wire site cap (fun _ _ => rfl) (jumpStep (g.target valid)) t.code,
          after t (sourceRow src pc .JUMP)⟩
      else ordinary g port pc args cells n budget
    | _ => reject pc "missing checked return word"
  | .StackMemFlow .JUMPI,none,site,cap => transfer g cells site cap n budget next
  | .StopArith .EXP,none,site,cap => scalar cells powerRule site cap n budget safe next
  | .StackMemFlow .MSTORE,none,site,_ => do
    match stack : args with
    | p::v::rest =>
      if room : rest.length+2 ≤ 1024 then
        let keep := policy.keep g.targets pc.toNat p v
        let t ← next (pc+1) rest (FrameWords.update keep cells p v) n budget
        return ⟨stack ▸ FrameWords.store keep p v rest site (by omega) t.code,
          .buffer (sourceRow src pc .MSTORE) t.sites⟩
      else reject pc "invalid frame store stack"
    | _ => reject pc "missing frame store arguments"
  | .StackMemFlow .MSTORE8,none,site,_ => do
    match stack : args with
    | p::v::rest =>
      if room : rest.length+2 ≤ 1024 then
        let t ← next (pc+1) rest (FrameCall.narrow cells p) n budget
        return ⟨stack ▸ FrameCall.byte p v rest site (by omega) t.code,
          .buffer (sourceRow src pc .MSTORE8) t.sites⟩
      else reject pc "invalid frame byte store stack"
    | _ => reject pc "missing frame byte store arguments"
  | .StackMemFlow .MLOAD,none,site,cap => do
    match stack : args with
    | p::rest =>
      match found : FrameWords.stored? cells p with
      | some v =>
        let t ← next (pc+1) (.literal v::rest) cells n budget
        let code := FrameWords.recall p rest site (by subst args; exact cap) found t.code
        -- Keep the memory price separate in the fixed-fee count.
        let info := after t (sourceRow src pc .MLOAD)
        return ⟨stack ▸ code,{info with grouped := t.sites.grouped}⟩
      | none => pure ()
      if free : Fresh n args then
        let t ← next (pc+1) (.local n::rest) cells (n+1) budget
        return ⟨by subst args; exact FrameWords.load p rest site cap n free safe t.code,
          .calculate (sourceRow src pc .MLOAD) t.sites⟩
      else reject pc "frame load binding in use"
    | _ => reject pc "missing frame load position"
  | .Keccak .KECCAK256,none,site,cap => do
    match stack : args with
    | .literal p::.literal len::rest =>
      if free : Fresh n rest then
        let t ← next (pc+1) (.local n::rest) cells (n+1) budget
        return ⟨by subst args; exact FrameWords.hash p len rest site cap n free safe t.code,
          .calculate (sourceRow src pc .KECCAK256) t.sites⟩
      else reject pc "frame digest binding in use"
    | p::len::rest =>
      if ok : rest.length+2 ≤ 1024 ∧ Fresh n rest then
        let t ← next (pc+1) (.local n::rest) cells (n+1) budget
        let region := Bytes.hashFramed p len rest site ok.1 n ok.2 safe (FrameWords.framed t.code)
        return ⟨stack ▸ FrameWords.asCode region,
          .calculate (sourceRow src pc .KECCAK256) t.sites⟩
      else ordinary g port pc args cells n budget
    | _ => ordinary g port pc args cells n budget
  | op,none,site,cap => do
    if let some a := Read.ofOp op then
      if ok : a.op = op ∧ Fresh n args then
        let t ← next (pc+1) (Packed.readArg a n::args) cells (n+1) budget
        return ⟨Packed.sample a (ok.1 ▸ site) args (by rw [ok.1]; exact cap) n ok.2 (fresh cells n) safe t.code,
          .bind (sourceRow src pc op) t.sites⟩
    if let some o := operator? op then
      if same : o.metered.op = op then return ← scalar cells o.metered (same ▸ site) (same ▸ cap) n budget safe next
    if let some k := Message.ofOp op then
      if same : k.op = op then
        return ← invoke cells k (same ▸ site) (same ▸ cap) n budget safe next
    if op ∈ [Operation.MCOPY,.CALLDATACOPY,.CODECOPY,.RETURNDATACOPY,.EXTCODECOPY] then
      let t ← next (pc+1) (args.drop op.popArity) (FrameCall.copyCells cells op args) n budget
      let some region := Transfers.compileFramed? cells op site cap (FrameWords.framed t.code) |
        reject pc "invalid frame copy operands"
      return ⟨FrameWords.asCode region,.buffer (sourceRow src pc op) t.sites⟩
    if size : op = .MSIZE then
      if free : Fresh n args then
        let t ← next (pc+1) (.local n::args) cells (n+1) budget
        let region := Bytes.paidSizeFramed args (size ▸ site) (by subst op; exact cap)
          n free safe (FrameWords.framed t.code)
        return ⟨FrameWords.asCode region,.calculate (sourceRow src pc op) t.sites⟩
    if let some a := Effect.ofOp op then
      let logging := match op with | .Log _ => true | _ => false
      if logging || Packed.independent a || op == .BALANCE || op == .GAS || op == .EXTCODESIZE then
        if same : a.op = op then return ← effect cells a (same ▸ site) (same ▸ cap) n budget safe next
    ordinary g port pc args cells n budget
  | _,_,_,_ => ordinary g port pc args cells n budget

private def walk {src} (g : SourceInfo src) (policy : FramePlan.Policy) (port : Option Port)
    (pc : UInt256) (args : List Arg) (cells : Cells) (n : Nat) :
    Nat → Attempt (Part src pc args port cells)
  | 0 => reject pc "frame instruction budget exhausted"
  | budget+1 => do
    spend pc args.length cells
    if policy.byBytes.any (fun b => b.start.contains pc.toNat) then
      let t ← Relative.inMenu (port := port) g pc args n (budget+1)
      return ⟨FrameWords.asCode (t.region.frame cells),t.sites⟩
    if !policy.guardedCursors.isEmpty && policy.guardedCursors.contains pc.toNat then
      let t ← Relative.compile (port := port) g pc args n (budget+1)
      return ⟨FrameWords.asCode (t.region.frame cells),t.sites⟩
    -- Falling through the last instruction halts without fetching a
    -- byte. The caller's memory facts remain available up to that point.
    if done : src.size ≤ pc.toNat ∧ args.length ≤ 1024 then
      let halt := Faults.implicitStop (port := port) args done.1 done.2
      return ⟨FrameWords.asCode (halt.frame cells),.implicitStop⟩
    if g.targets.accepts pc.toNat && !policy.guards.contains pc.toNat &&
        !policy.inlineAt.contains (pc.toNat,args.length) then
      if FramePlan.shortExit src pc.toNat then return ← ordinary g port pc args cells n budget
      match hp : port with
      | some h =>
        let t ← send h pc args (policy.entryCells cells)
        return hp ▸ ⟨policy.fromEntry cells t.code,t.sites⟩
      | none => return ← reject pc "unexpected frame successor"
    let some ⟨(op,imm),rd⟩ := fetch? src pc.toNat | ordinary g port pc args cells n budget
    if ok : floor port ≤ n ∧ args.length+op.pushArity ≤ 1024+op.popArity then
      if let some ⟨site⟩ := checkedSite? src pc (op := op) (imm := imm) rd then
        return ← build g policy cells n budget ok.1
          (fun q slots facts id left => walk g policy port q slots facts id (min left budget)) op imm site ok.2
    reject pc "unchecked frame instruction"
termination_by fuel => fuel
decreasing_by omega

open Routes (Group Window Arm parameters)

private def arm {src} (graph : SourceInfo src) (policy : FramePlan.Policy) (g : Group) (r : Route)
    (targets : List {t : Route // t ∈ g.entries}) (keep left : Nat) :
    Attempt (Routes.Code src g r × Sites) := do
  let n := 2*(g.width+1)
  let dispatch (w : Window g) : Attempt (Routes.Code src g r × Sites) := do
    let t ← walk graph policy (some w.port) (r.pc+1) (parameters r) r.cells n left
    unless t.sites.returns do reject r.pc "no visible frame transfer"
    let info := {t.sites with tree := .shared t.sites.tree .returnedWords}
    return (.dispatch w (FrameWords.framed t.code),info)
  if keep > 0 then
    if let some w := Window.select targets keep then
      if let .ok result ← tried (dispatch w) then return result
  if let some w := Window.select targets then return ← dispatch w
  let t ← walk graph policy none (r.pc+1) (parameters r) r.cells n left
  return (.terminal (FrameWords.framed t.code),t.sites)

/-- Check each entry independently, even when the worklist proposed
    several combinations of stack and memory at one physical location. -/
def check {src} (graph : SourceInfo src) (plan : FramePlan.Plan) (budget : Nat) :
    Attempt (Block src 0 []) := do
  if plan.entries.isEmpty then
    let direct ← walk graph plan.policy none 0 [] [] 0 budget
    return ⟨(FrameWords.framed direct.code).region,direct.sites⟩
  let some g := plan.group? | reject 0 "invalid memory frame group"
  let first ← walk graph plan.policy (some g.port) 0 [] [] 0 budget
  unless first.sites.returns do reject 0 "no frame entry"
  let mut left := budget-first.sites.weight
  let mut rev : List (Arm src g × Sites) := []
  let index := g.entries.attach.foldl (fun m r => m.insert r.val.tag.toNat r)
    ({} : Std.HashMap Nat {r : Route // r ∈ g.entries})
  for r in g.entries do
    if site : Valid src r.pc .JUMPDEST none then
      let neighbors := (plan.edges.getD r.tag.toNat []).filterMap fun id => index[id]?
      let (code,sites) ← arm graph plan.policy g r neighbors (plan.held.getD r.tag.toNat 0) left
      let row := sourceRow src r.pc .JUMPDEST
      let kept := match code with | .dispatch w _ => some w.keep | .terminal _ => none
      let info := {sites with tree := .routed row r.tag.toNat kept sites.tree,count := sites.count+1}
      let cost := info.weight + 16
      if cost > left then reject r.pc "memory frame menu size limit"
      left := left-cost
      rev := (⟨r,site,code⟩,info)::rev
    else reject r.pc "invalid memory frame label"
  let some tree := Routes.menu? (fun pair => pair.1.entry.tag) rev | reject 0 "no memory frame interface"
  let arms := tree.map Prod.fst
  if full : ∀ r ∈ g.entries, (arms.pick r.tag).entry = r then
    let second := Routes.origins Prod.snd tree
    let program := Routes.connect (Routes.Menu.distinct arms full) (FrameWords.framed first.code).region
    let all := first.sites.shared second
    return ⟨program,{all with tree := .multiEntry first.sites.tree second.tree,returns := false}⟩
  else reject 0 "incomplete memory frame menu"

private def rebuild {src} (graph : SourceInfo src) (plan : FramePlan.Plan) :
    Option (Block src 0 []) := do
  let plain : SourceInfo src := {targets := graph.targets,compiled := graph.compiled,contexts := {}}
  let attempt := do
    if let .ok block ← tried (check plain plan.bundle 131072) then return block
    check plain plan 131072
  let .ok block _ := attempt 786432 | none
  return block

def recover {src} (graph : SourceInfo src) (lost : Nat) : Option (Block src 0 []) :=
  FramePlan.discover src graph.targets lost (rebuild graph)

/-- Offer the complete checker, without running it or allocating a second
    work budget. The proposed entries do not themselves justify an edge. -/
def relative? {src} (graph : SourceInfo src) (lost : Nat) :
    Option (Nat → Attempt (Block src 0 [])) := do
  let policy ← FramePlan.relative? src lost
  let plan ← FramePlan.propose src graph.targets policy
  let plain : SourceInfo src := {targets:=graph.targets,compiled:=graph.compiled,contexts:={}}
  return check plain plan.bundle

def masked? {src} (graph : SourceInfo src) (lost : Nat) :
    Option (Nat → Attempt (Block src 0 [])) := do
  let policy ← FramePlan.masked? src graph.targets lost
  let plan ← FramePlan.propose src graph.targets policy
  let plain : SourceInfo src := {targets:=graph.targets,compiled:=graph.compiled,contexts:={}}
  return check plain plan.bundle

end Decompiler.High.Flow.FrameCompile
