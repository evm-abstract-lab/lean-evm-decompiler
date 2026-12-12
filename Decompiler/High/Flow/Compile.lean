import Decompiler.High.Flow.Join
import Decompiler.High.Flow.Candidates
import Decompiler.High.Flow.Power
import Decompiler.High.Flow.Effects
import Decompiler.High.Flow.Message
import Decompiler.High.Flow.Environment
import Decompiler.High.Flow.Branch
import Decompiler.High.Flow.Predicate
import Decompiler.High.Flow.Calldata
import Decompiler.High.Flow.StorageLength
import Decompiler.High.Flow.WordResult
import Decompiler.High.Flow.StoreBytes
import Decompiler.High.Flow.ReadBytes
import Decompiler.High.Flow.PaidSize
import Decompiler.High.Flow.Transfers
import Decompiler.High.Flow.ZeroBranch
import Decompiler.High.Flow.CodeTable
import Decompiler.High.Flow.SignedBranch
import Decompiler.High.Flow.Creation
import Decompiler.High.Flow.SelfDestruct
import Decompiler.High.Flow.Faults
import Decompiler.High.Flow.ImmutableCompile
import Decompiler.High.Flow.PackedCompile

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
  | leftLoop
  | outerExit (inner : SiteTree)
  | shared (first tail : SiteTree)
  | loop (noOperands : Bool) (row : Row) (tail : SiteTree)
  | wordResult (store length address exit : Row)
  | immutable (sites : List Immutable.Site)
  | packed (sites : List Packed.Site) (tail : SiteTree)
  | terminal (row : Row)
  | wire (atOperand : Bool) (row : Row) (tail : SiteTree)
  | bind (row : Row) (tail : SiteTree)
  | buffer (row : Row) (tail : SiteTree)
  | calculate (row : Row) (tail : SiteTree)
  | decoded (leading : List Row) (row : Row) (tail : SiteTree)
  | message (row : Row) (tail : SiteTree)
  | branch (leading : List Row) (row : Row) (yes no : SiteTree)
  | choice (yes no : SiteTree)

/-- The score and exit information accompany each subtree while we build
    it. Speculative branches can account for both arms in constant time. -/
structure Sites where
  tree : SiteTree
  count : Nat
  returns : Bool
  breaks : Bool

namespace Sites

def implicitStop : Sites := ⟨.implicitStop,0,false,false⟩
def returnedWords : Sites := ⟨.returnedWords,0,true,false⟩
def leftLoop : Sites := ⟨.leftLoop,0,false,true⟩
def terminal (r : Row) : Sites := ⟨.terminal r,1,false,false⟩
def wordResult (store length addr exit : Row) : Sites := ⟨.wordResult store length addr exit,4,false,false⟩

private def before (make : SiteTree → SiteTree) (tail : Sites) : Sites :=
  {tail with tree := make tail.tree, count := tail.count+1}

def badIf (r : Row) := before (.badIf r)
def wire (operand : Bool) (r : Row) := before (.wire operand r)
def bind (r : Row) := before (.bind r)
def buffer (r : Row) := before (.buffer r)
def calculate (r : Row) := before (.calculate r)
def decoded (leading : List Row) (r : Row) (t : Sites) : Sites :=
  {t with tree := .decoded leading r t.tree, count := t.count+leading.length+1}
def message (r : Row) := before (.message r)

def outerExit (t : Sites) : Sites := ⟨.outerExit t.tree,t.count,false,t.returns⟩
def loop (empty : Bool) (r : Row) (t : Sites) : Sites := ⟨.loop empty r t.tree,t.count+1,t.breaks,false⟩

def shared (a b : Sites) : Sites :=
  ⟨.shared a.tree b.tree,a.count+b.count,a.returns && b.returns,a.breaks || (a.returns && b.breaks)⟩

def branch (r : Row) (a b : Sites) (leading : List Row := []) : Sites :=
  ⟨.branch leading r a.tree b.tree,leading.length+1+a.count+b.count,a.returns || b.returns,a.breaks || b.breaks⟩

private def choices : List Sites → Sites
  | [] => .returnedWords
  | [one] => one
  | a::as =>
    let b := choices as
    ⟨.choice a.tree b.tree,a.count+b.count,a.returns || b.returns,a.breaks || b.breaks⟩

def splitIndex (row : Row) : List Sites → Sites
  | a::b::as => branch row a (choices (b::as))
  | xs => wire false row (choices xs)

/-- Reuse the existing scalar and metering locations. A discarded value
    has exactly its own physical resource row. A retained expression
    remains mapped to the instruction which produced it. -/
def simplified (steps : List Packed.Site) (body : Expr) (tail : Sites) : Sites :=
  (steps.foldr (fun step (atOperand,next) => match step with
    | .charge _ r => (atOperand,wire atOperand r next)
    | .value r => (true,calculate r next)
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
  deriving Repr

/-- Keep one work counter across failed attempts. The output size bound
    in compileAt also charges both arms, even for mutually exclusive paths. -/
private abbrev Attempt := EStateM Failure Nat

/-- Inspect a speculative result without refunding its spent work. -/
private def tried {α} (job : Attempt α) : Attempt (Except Failure α) := fun state =>
  match job state with
  | .ok a next => .ok (.ok a) next
  | .error issue next => .ok (.error issue) next

/-- A step includes a small charge per group of live operands. Candidate
    layouts use disjoint name ranges and only need linear stack checks. -/
private def stepCost (height : Nat) : Nat := 1 + height / 8

private def spend (pc : UInt256) (cost : Nat) : Attempt Unit := fun state =>
  if cost > state then .error {pc := pc.toNat,reason := "structured search work limit"} 0
  else .ok () (state-cost)

private def proposal {src} (graph : SourceInfo src) (port : Option Port) (barriers : List Port)
    (pc : UInt256) (slots rest : List Arg) : Option (Nat × List Arg) := do
  -- Tuple layouts retain destination literals. A sign fact also has
  -- to survive until the next comparison, so avoid cutting across it.
  guard (!rest.any SignedBranch.refined)
  let c ← graph.contexts[Context.key graph.targets ⟨pc.toNat,Context.words slots⟩]?
  guard (!graph.excluded.contains c.pc)
  let args := Context.operands c.stack
  let hit (dest : UInt256) (fixed : List (Option UInt256)) :=
    dest.toNat == c.pc && Loops.fitsLayout fixed args
  guard (!(port.toList++barriers).any (fun h => hit h.pc h.fixed || h.exit.any (fun e => hit e.1 e.2)))
  return (c.pc,args)

private def reject {α} (pc : UInt256) (why : String) : Attempt α := throw {pc := pc.toNat,reason := why}

/-- Alpha-normalize the live stack on the active path. Keep known
    jump destinations distinct and preserve the equality of word aliases. -/
private def shapeKey (targets : IR.Targets) (slots : List Arg) : List Nat := Id.run do
  let mut names : Std.HashMap Nat Nat := {}
  let mut result := []
  for slot in slots do
    match slot with
    | .literal v => result := (if targets.accepts v.toNat then 3*v.toNat+2 else 0)::result
    | .local n | .signed n _ =>
      let index := names[n]?.getD names.size
      names := names.insert n index
      result := (3*index+1)::result
  return result.reverse

private abbrev Visited := Std.HashSet (Nat × List Nat)

private abbrev Next (src : ByteArray) (pc : UInt256) (port : Option Port) :=
  (slots : List Arg) → (fresh : Nat) → Attempt (Block src pc slots port)

private def scalar? {src pc slots port} (o : Operator) (site : Valid src pc o.op none) (fresh : Nat)
    (cap : slots.length+o.op.pushArity ≤ 1024+o.op.popArity) (next : Next src (pc+1) port) :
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
        return ⟨partition ▸ calculation o.metered site args rest arity fits fresh free t.region,.calculate row t.sites⟩
      else reject pc "conflicting live binding"
  else reject pc "operand stack underflow"

private def primitive? {src pc slots shape port} (o : Rule shape) (site : Valid src pc o.op none) (fresh : Nat)
    (cap : slots.length+o.op.pushArity ≤ 1024+o.op.popArity) (next : Next src (pc+1) port) :
    Attempt (Block src pc slots port) := do
  let args := slots.take o.op.popArity
  let rest := slots.drop o.op.popArity
  have partition : args++rest = slots := List.take_append_drop ..
  have fits : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity := partition ▸ cap
  if arity : args.length = o.op.popArity then
    if free : Fresh fresh rest then
      let t ← next (shape.slots fresh rest) (fresh+1)
      return ⟨partition ▸ applyRule o site args rest arity fits fresh free t.region,.bind (sourceRow src pc o.op) t.sites⟩
    else reject pc "conflicting live binding"
  else reject pc "operand stack underflow"

private def write? {src pc slots port} (narrow : Bool)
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
      | .local _ | .signed .. => pure ()
      unless narrow do
        if let some plan := Immutable.recognize src sourceRow stepCost pc slots fresh budget then
          spend pc (plan.work-stepCost slots.length)
          return ⟨plan.suffix.region,⟨.immutable plan.sites,plan.count,false,false⟩⟩
      let t ← next rest fresh
      let row := sourceRow src pc (if narrow then .MSTORE8 else .MSTORE)
      return ⟨by subst slots; exact Bytes.store narrow p value rest site (by omega) t.region,.buffer row t.sites⟩
    else reject pc "EVM stack capacity exceeded"
  | _ => reject pc "operand stack underflow"

private def creation? {src pc slots port} (k : Creation) (site : Valid src pc k.op none) (fresh : Nat)
    (cap : slots.length+k.op.pushArity ≤ 1024+k.op.popArity) (next : Next src (pc+1) port) :
    Attempt (Block src pc slots port) := do
  let args := slots.take k.op.popArity
  let rest := slots.drop k.op.popArity
  have partition : args++rest = slots := List.take_append_drop ..
  have fits : (args++rest).length+k.op.pushArity ≤ 1024+k.op.popArity := partition ▸ cap
  if ok : args.length = k.op.popArity ∧ Fresh fresh rest then
    let t ← next (.local fresh::rest) (fresh+1)
    return ⟨partition ▸ creation k site args rest ok.1 fits fresh ok.2 t.region,.bind (sourceRow src pc k.op) t.sites⟩
  else reject pc "invalid creation operands"

private def message? {src pc slots port} (k : Message) (site : Valid src pc k.op none) (fresh : Nat)
    (cap : slots.length+k.op.pushArity ≤ 1024+k.op.popArity) (next : Next src (pc+1) port) :
    Attempt (Block src pc slots port) := do
  let args := slots.take k.op.popArity
  let rest := slots.drop k.op.popArity
  have partition : args++rest = slots := List.take_append_drop ..
  have fits : (args++rest).length+k.op.pushArity ≤ 1024+k.op.popArity := partition ▸ cap
  if yes : args.length = k.op.popArity ∧ Fresh fresh rest ∧ Fresh (fresh+1) rest then
    let t ← next (.local fresh::rest) (fresh+2)
    return ⟨partition ▸ message k site args rest yes.1 fits fresh yes.2.1 yes.2.2 t.region,
      .message (sourceRow src pc k.op) t.sites⟩
  else reject pc (if args.length < k.op.popArity then "operand stack underflow" else "conflicting live binding")

private def intrins? (op : Operation) : Option ((shape : Result) × Rule shape) := do
  if let some read := Read.ofOp op then return ⟨.word,read.rule⟩
  let effect ← Effect.ofOp op
  return ⟨effect.shape,effect.rule⟩

private def atPort (src : ByteArray) (pc : UInt256) (slots : List Arg) :
    (port : Option Port) → Option (Block src pc slots port)
  | none => none
  | some h =>
    if eq : pc = h.pc ∧ Loops.fitsLayout h.fixed slots = true then
      some ⟨eq.1 ▸ Loops.back h slots eq.2,.returnedWords⟩
    else
      match ex : h.exit with
      | some (dest,fixed) =>
        if matchEnd : pc = dest ∧ Loops.fitsLayout fixed slots = true then
          some ⟨matchEnd.1 ▸ Loops.leaveLoop ex slots matchEnd.2,.leftLoop⟩
        else none
      | none => none

private def covers (p : Port) (pc : UInt256) (slots : List Arg) : Bool :=
  (p.pc == pc && Loops.fitsLayout p.fixed slots) ||
    p.exit.any (fun (dest,fixed) => dest == pc && Loops.fitsLayout fixed slots)

private abbrev Successor (src : ByteArray) :=
  (port : Option Port) → List Port → (pc : UInt256) → (args : List Arg) →
    Nat → Nat → Attempt (Block src pc args port)

/-- Both a plain word and a consumed comparison use the same region
    search. A retained result may specialize the two live stacks differently. -/
private def compileDecision {src pc slots} (graph : SourceInfo src) (port : Option Port)
    (barriers : List Port) (fresh fuel : Nat) (recur : Successor src)
    (d : Decision src pc slots) : Attempt (Block src pc slots port) := do
  -- The flag is consumed by JUMPI. The context key needs its stack
  -- position but does not require a new lexical binding.
  let inputs := Arg.literal d.addr :: Arg.local fresh :: d.yesArgs
  let jumpRow := sourceRow src d.jumpPC .JUMPI
  let budget := fuel - d.leading.length
  if !d.leading.isEmpty then
    spend pc ((d.leading.length-1) * stepCost (d.yesArgs.length+1) + stepCost (d.yesArgs.length+2))
  let arms (scope : Option Port) (stopBefore : List Port) : Attempt (Block src pc slots scope) := do
    let yes ← recur scope stopBefore d.addr d.yesArgs fresh budget
    let no ← recur scope stopBefore (d.jumpPC+1) d.noArgs fresh (budget-yes.sites.count)
    return ⟨d.split yes.region no.region,
      .branch jumpRow yes.sites no.sites d.leading⟩
  unless graph.guards.isEmpty do
    let key := Context.key graph.targets ⟨d.jumpPC.toNat,Context.words inputs⟩
    if let some continueOnTrue := graph.guards[key]? then
      let stopBefore := port.toList++barriers
      if continueOnTrue then
        if let .ok no ← tried (recur none stopBefore (d.jumpPC+1) d.noArgs fresh budget) then
          let yes ← recur port barriers d.addr d.yesArgs fresh (budget-no.sites.count)
          return ⟨d.guardIf true yes.region no.region,
            .shared (.branch jumpRow .returnedWords no.sites d.leading) yes.sites⟩
      else
        if let .ok yes ← tried (recur none stopBefore d.addr d.yesArgs fresh budget) then
          let no ← recur port barriers (d.jumpPC+1) d.noArgs fresh (budget-yes.sites.count)
          return ⟨d.guardIf false yes.region no.region,
            .shared (.branch jumpRow yes.sites .returnedWords d.leading) no.sites⟩
  if let some (target,guessed) := proposal graph port barriers d.jumpPC inputs d.yesArgs then
    let ⟨h,p⟩ := Loops.layoutAt graph.targets (UInt256.ofNat target) guessed fresh
    let entry := {h with exit := port.bind Port.exit}
    match ← tried (arms (some entry) (port.toList++barriers)) with
    | .ok first =>
      if first.sites.returns then
        match ← tried (recur port barriers h.pc (Loops.slotNames p.names h.fixed)
            (fresh + p.names.length) (budget-first.sites.count)) with
        | .ok tail => return ⟨Loops.join p first.region tail.region,.shared first.sites tail.sites⟩
        | .error issue =>
          if issue.lost.any p.names.contains then throw {issue with suspect := some h.pc.toNat}
          throw issue
    | .error issue =>
      unless issue.blocked == some entry || (issue.blocked.isSome && issue.blocked == port) do
        throw issue
  arms port barriers

private def compileAt {src : ByteArray} (graph : SourceInfo src) (visited : Visited) (port : Option Port) (barriers : List Port) (pc : UInt256) (slots : List Arg) (fresh : Nat) :
    Nat → Attempt (Block src pc slots port)
  | 0 => reject pc "structured instruction budget exhausted"
  | fuel+1 => do
    spend pc (stepCost slots.length)
    if let some returned := atPort src pc slots port then return returned
    if let some outer := barriers.find? (fun h => covers h pc slots) then
      throw {pc := pc.toNat,reason := "candidate crosses an enclosing continuation",blocked := some outer}
    if done : src.size ≤ pc.toNat ∧ slots.length ≤ 1024 then
      return ⟨Faults.implicitStop slots done.1 done.2,.implicitStop⟩
    let some (op,imm) := DecompilerBase.Formal.decode src pc.toNat | do
      if missing : DecompilerBase.Formal.decode src pc.toNat = none then
        return ⟨Faults.unknown slots missing,.terminal ⟨pc.toNat,1,(src[pc.toNat]?.getD 0).toNat,0⟩⟩
      else reject pc "inconsistent instruction metadata"
    let mut path := visited
    if op == .JUMPDEST then
      let key := (pc.toNat,shapeKey graph.targets slots)
      if path.contains key then throw {pc := pc.toNat,reason := "unclosed recurrent control-flow context",again := some key}
      path := path.insert key
    if cap : slots.length+op.pushArity ≤ 1024+op.popArity then
      if checked : Valid src pc op imm then
        let row := sourceRow src pc op
        if slots.length < op.popArity then
          if let some t := Faults.underflow? (port := port) checked cap then
            return ⟨t,.terminal row⟩
          else return ← reject pc "operand stack underflow in effectful instruction"
        let compileBranch := compileDecision (pc := pc) (slots := slots) graph port barriers fresh fuel
          (fun p bs point args id amount => compileAt graph path p bs point args id (min amount fuel))
        if let some d := Predicate.recognize graph pc op slots then
          -- Do not swallow a cut that belongs to an enclosing region.
          let reserved := d.leading.any fun r => r.opcode == 0x5b &&
            (port.toList++barriers).any fun h => h.pc.toNat == r.pc || h.exit.any (·.1.toNat == r.pc)
          unless reserved do return ← compileBranch d
        if let some plan := Calldata.recognize src pc op slots fresh then
          let n := plan.arithmetic.length
          for j in [:n] do spend pc (stepCost (plan.rest.length + n - j))
          let t ← compileAt graph path port barriers (plan.atLoad+1) (.local fresh::plan.rest)
            (fresh+1) (fuel-n)
          let sites := Sites.bind (sourceRow src plan.atLoad .CALLDATALOAD) t.sites
          return ⟨plan.lift t.region,plan.arithmetic.foldr (Sites.wire true) sites⟩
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
              return ⟨plan.lift tail.region,.decoded plan.leading plan.last tail.sites⟩
          let tail ← compileAt graph path port barriers (pc+UInt256.ofNat w) (.literal v::slots) fresh fuel
          return ⟨push p arg checked cap v w rule tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
        | .StackMemFlow .JUMPDEST,none,checked,cap => do
          let loopHint := if graph.exits.isEmpty then none
            else graph.exits[Context.key graph.targets ⟨pc.toNat,Context.words slots⟩]?
          let buildLoop (after : Option Port) : Attempt (Block src pc slots after) := do
            let ⟨h,layout⟩ := Loops.layoutAt graph.targets pc slots fresh
            if good : h.pc = pc ∧ Loops.fitsLayout h.fixed slots = true ∧ layout.names.length ≤ 1024 then
              have physical : Valid src h.pc .JUMPDEST none := good.1 ▸ checked
              let inner ← compileAt graph path (some (h.inLoop after)) (port.toList++barriers) (h.pc+1)
                (Loops.slotNames layout.names h.fixed) (fresh+2*slots.length) fuel
              let loop := Loops.wrap layout physical good.2.2 slots good.2.1 inner.region
              return ⟨good.1 ▸ loop,.loop layout.names.isEmpty row inner.sites⟩
            else reject pc "invalid loop layout"
          let natural : Attempt (Block src pc slots port) := do
            match ← tried (buildLoop port) with
            | .ok loop => return loop
            | .error failure =>
              match target : port.bind Port.exit with
              | some (dest,fixed) =>
                if failure.blocked.isSome && failure.pc == dest.toNat then
                  let loop ← buildLoop (some ⟨dest,fixed,none⟩)
                  return ⟨Loops.passExit target loop.region,.outerExit loop.sites⟩
                else throw failure
              | none => throw failure
          if let some exit := loopHint then
            if graph.excluded.contains exit.pc then return ← natural
            if port.any (fun h => h.pc.toNat == exit.pc && Loops.fitsLayout h.fixed (Context.operands exit.stack)) then return ← natural
            let ⟨out,layout⟩ := Loops.layoutAt graph.targets (.ofNat exit.pc) (Context.operands exit.stack) fresh
            let prefixLoop ← buildLoop (some {out with exit := port.bind Port.exit})
            let next ← compileAt graph path port barriers out.pc (Loops.slotNames layout.names out.fixed)
              (fresh + layout.names.length) (fuel-prefixLoop.sites.count)
            return ⟨Loops.join layout prefixLoop.region next.region,.shared prefixLoop.sites next.sites⟩
          match ← tried (compileAt graph path port barriers (pc+1) slots fresh fuel) with
          | .ok t => return ⟨destination checked cap t.region,.wire (meterInOperand t.region.body) row t.sites⟩
          | .error issue =>
            unless issue.again == some (pc.toNat,shapeKey graph.targets slots) do throw issue
            natural
        | .StackMemFlow .PC,none,checked,cap => do
          let t ← compileAt graph path port barriers (pc+1) (.literal pc::slots) fresh fuel
          return ⟨sourcePC checked cap t.region,.wire (meterInOperand t.region.body) row t.sites⟩
        | .StackMemFlow .POP,none,checked,cap => do
          match hs : slots with
          | [] => reject pc "operand stack underflow"
          | _::rest =>
            let tail ← compileAt graph path port barriers (pc+1) rest fresh fuel
            return ⟨by subst slots; exact pop checked cap tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
        | .Dup d,none,checked,cap => do
          match found : slots[d.idx.val]? with
          | none => reject pc "operand stack underflow"
          | some a =>
            let tail ← compileAt graph path port barriers (pc+1) (a::slots) fresh fuel
            return ⟨dup d a found checked cap tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
        | .Swap d,none,checked,cap => do
          match found : slots.exchange 0 (d.idx.val+1) with
          | none => reject pc "operand stack underflow"
          | some after =>
            let tail ← compileAt graph path port barriers (pc+1) after fresh fuel
            return ⟨swap d found checked cap tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
        | .StopArith .EXP,none,checked,cap => do
          match hs : slots with
          | x::y::rest =>
            if freshOK : Fresh fresh rest then
              let t ← compileAt graph path port barriers (pc+1) (.local fresh::rest) (fresh+1) fuel
              return ⟨by subst slots; exact calculation powerRule checked [x,y] rest rfl cap fresh freshOK t.region,
                .calculate row t.sites⟩
            else reject pc "inconsistent instruction metadata"
          | _ => reject pc "operand stack underflow"
        | .StackMemFlow .JUMP,none,checked,cap => do
          match hs : slots with
          | .literal addr::rest =>
            if dest : graph.targets.accepts addr.toNat then
              if let some layout := graph.returnsAt (pc+1) rest then
                if !(port.toList++barriers).any (fun h => covers h (pc+1) layout) then
                  let ⟨h,p⟩ := Loops.layoutAt graph.targets (pc+1) layout fresh
                  let entry := {h with exit := port.bind Port.exit}
                  if let .ok first ← tried (compileAt graph path (some entry) (port.toList++barriers) addr rest fresh fuel) then
                    if first.sites.returns then
                      let tail ← compileAt graph path port barriers h.pc (Loops.slotNames p.names h.fixed)
                        (fresh+p.names.length) (fuel-first.sites.count)
                      return ⟨by subst slots; exact Loops.join p (jump checked cap (graph.target dest) first.region) tail.region,
                        .shared (.wire (meterInOperand first.region.body) row first.sites) tail.sites⟩
              let tail ← compileAt graph path port barriers addr rest fresh fuel
              return ⟨by subst slots; exact jump checked cap (graph.target dest) tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
            else
              return ⟨by subst slots; exact Faults.badJump checked cap (graph.notTarget dest),.terminal row⟩
          | .local n::_ | .signed n _::_ => throw {pc := pc.toNat,reason := "unresolved jump destination",lost := some n}
          | [] => reject pc "operand stack underflow"
        | .StackMemFlow .JUMPI,none,checked,cap => do
          match hs : slots with
          | .literal addr::.literal v::rest =>
            if dest : v.toNat = 0 ∨ graph.targets.accepts addr.toNat = true then
              let to := if v.toNat = 0 then pc+1 else addr
              let tail ← compileAt graph path port barriers to rest fresh fuel
              return ⟨by subst slots; exact knownIf checked cap (dest.imp_right graph.target) tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
            else
              have bad := fun h => dest (Or.inr h)
              return ⟨by subst slots; exact Faults.badTaken checked cap (graph.notTarget bad) (fun h => dest (Or.inl h)),
                .terminal row⟩
          | .literal addr::c::rest =>
            if dest : graph.targets.accepts addr.toNat then
              compileBranch (by subst slots; exact Decision.ofWord checked cap (graph.target dest))
            else
              let no ← compileAt graph path port barriers (pc+1) rest fresh fuel
              return ⟨by subst slots; exact Faults.badIf checked cap (graph.notTarget dest) no.region,
                .badIf row no.sites⟩
          | _ => reject pc "unresolved conditional destination"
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
            let t ← compileAt graph path port barriers (pc+1) (.local fresh::slots) (fresh+1) fuel
            return ⟨Bytes.paidSize slots checked cap fresh free t.region,.calculate row t.sites⟩
          else reject pc "conflicting live binding"
        | .StackMemFlow .MLOAD,none,checked,_ => do
          if let some frame := graph.errors[pc.toNat]? then
            if let some plan := Immutable.errorFrame? src frame sourceRow stepCost pc slots fresh (fuel+1) then
              spend pc (plan.work-stepCost slots.length)
              return ⟨plan.suffix.region,⟨.immutable plan.sites,plan.count,false,false⟩⟩
          match hs : slots with
          | p::rest =>
            if good : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
              let t ← compileAt graph path port barriers (pc+1) (.local fresh::rest) (fresh+1) fuel
              return ⟨by subst slots; exact Bytes.readWord p rest checked good.1 fresh good.2 t.region,
                .calculate row t.sites⟩
            else reject pc "invalid stack or live binding"
          | _ => reject pc "operand stack underflow"
        | .Keccak .KECCAK256,none,checked,_ => do
          match hs : slots with
          | p::n::rest =>
            if good : rest.length+2 ≤ 1024 ∧ Fresh fresh rest then
              let t ← compileAt graph path port barriers (pc+1) (.local fresh::rest) (fresh+1) fuel
              let fields := (graph.packed.packets[pc.toNat]?.map Packed.layout).getD []
              return ⟨by subst slots; exact Bytes.hash p n rest checked good.1 fresh good.2 t.region fields,
                .calculate row t.sites⟩
            else reject pc "invalid stack or live binding"
          | _ => reject pc "operand stack underflow"
        | .StackMemFlow .MSTORE,none,checked,_ => do
          if let some packet := Packed.recognize src graph.packed graph.frames sourceRow stepCost pc slots fresh (fuel+1) then
            spend pc (packet.work - stepCost slots.length)
            let t ← compileAt graph path port barriers packet.next packet.args packet.fresh
              (fuel - (packet.count - 1))
            return ⟨Packed.resume (packet.lift t.region),
              ⟨.packed packet.sites t.sites.tree,packet.count+t.sites.count,t.sites.returns,t.sites.breaks⟩⟩
          write? false checked fresh (fuel+1) (fun args id => compileAt graph path port barriers (pc+1) args id fuel)
        | .StackMemFlow .MSTORE8,none,checked,_ =>
          write? true checked fresh (fuel+1) (fun args id => compileAt graph path port barriers (pc+1) args id fuel)
        | operation,none,checked,cap => do
          if cmp : operation = .SLT then
            match hs : slots with
            | .signed id false::.literal z::rest =>
              if good : z = 0 ∧ rest.length+1 ≤ 1024 then
                let after := Arg.literal 0::rest
                let t ← compileAt graph path port barriers (pc+1) (after.map SignedBranch.plain) fresh fuel
                let region := SignedBranch.foldTest id rest (cmp ▸ checked) good.2 (SignedBranch.forget after t.region)
                return ⟨by rw [hs,good.1]; exact region,.wire (meterInOperand t.region.body) row t.sites⟩
            | .local id::.literal z::saved::.local again::rest =>
              if good : z = 0 ∧ again = id ∧ rest.length + 4 ≤ 1024 then
                if let some b := SignedBranch.at? graph pc then
                  spend pc (2 * stepCost (slots.length-1) + stepCost slots.length)
                  let arms (scope : Option Port) (stopBefore : List Port) : Attempt (Block src pc slots scope) := do
                    let yes ← compileAt graph path scope stopBefore b.test.addr (saved::.local id::rest) fresh (fuel-3)
                    let low ← compileAt graph path scope stopBefore (b.test.jumpPC+1)
                      (saved::.literal SignedBranch.minimum::rest) fresh (fuel-3-yes.sites.count)
                    let neg ← compileAt graph path scope stopBefore (b.test.jumpPC+1)
                      (saved::.signed id true::rest) fresh (fuel-3-yes.sites.count-low.sites.count)
                    let region := SignedBranch.lift b id saved rest (cmp ▸ checked) good.2.2 yes.region low.region neg.region
                    let inv := sourceRow src (pc+1) .ISZERO
                    let pushed := sourceRow src (pc+1+1) (.Push b.test.push)
                    let branch := sourceRow src b.test.jumpPC .JUMPI
                    let sites := Sites.splitIndex branch [yes.sites,low.sites,neg.sites]
                    return ⟨by rw [hs,good.1,good.2.1]; exact region,.wire false row (.wire false inv (.wire false pushed sites))⟩
                  -- A one-result internal call may converge at the return
                  -- label below its input. Each actual arm must fit.
                  if let .literal dest::suffix := rest then
                    if graph.targets.accepts dest.toNat && !graph.excluded.contains dest.toNat &&
                        !(port.toList++barriers).any (fun h => h.pc == dest || h.exit.any (·.1 == dest)) then
                      let ⟨h,p⟩ := Loops.layoutAt graph.targets dest (.local fresh::suffix) fresh
                      let entry := {h with exit := port.bind Port.exit}
                      if let .ok first ← tried (arms (some entry) (port.toList++barriers)) then
                        if first.sites.returns then
                          let tail ← compileAt graph path port barriers h.pc (Loops.slotNames p.names h.fixed)
                            (fresh+p.names.length) (fuel-first.sites.count)
                          return ⟨Loops.join p first.region tail.region,.shared first.sites tail.sites⟩
                  return ← arms port barriers
            | _ => pure ()
          if sub : operation = .SUB then
            match hs : slots with
            | .literal z::.signed id true::rest =>
              if good : z = 0 ∧ rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
                let t ← compileAt graph path port barriers (pc+1) (.signed fresh false::rest) (fresh+1) fuel
                let region := SignedBranch.negate id rest (sub ▸ checked) good.2.1 fresh good.2.2 t.region
                return ⟨by rw [hs,good.1]; exact region,.calculate row t.sites⟩
            | _ => pure ()
          if mod : operation = .MOD then
            match hs : slots with
            | a::.literal n::rest =>
              if limit : 0 < n.toNat ∧ n.toNat ≤ 16 ∧ rest.length+1 ≤ 1024 then
                if CodeTable.candidate src pc.toNat then
                  let mut cases : List (IndexCases.Arm src (pc+1) rest port × Sites) := []
                  let mut left := fuel
                  for i in [:n.toNat] do
                    let tail ← compileAt graph path port barriers (pc+1) (.literal (.ofNat i)::rest)
                      fresh (min left fuel)
                    cases := (⟨.ofNat i,tail.region⟩,tail.sites)::cases
                    left := left - tail.sites.count
                  let entries := cases.reverse
                  let arms := entries.map Prod.fst
                  if ok : arms.map IndexCases.Arm.index = (List.range n.toNat).map UInt256.ofNat then
                    let region := IndexCases.lift a n arms (mod ▸ checked) limit.2.2 limit.1 ok
                    return ⟨by rw [hs]; exact region,.splitIndex row (entries.map Prod.snd)⟩
            | _ => pure ()
          if copy : operation = .CODECOPY then
            match hs : slots with
            | .literal dst::.literal off::.literal len::rest =>
              if ok : dst = 30 ∧ len = 2 ∧ rest.length+1 ≤ 1024 ∧ CodeTable.Matches src pc then
                spend pc (stepCost rest.length + stepCost (rest.length+1))
                let dest := CodeTable.target src off
                let tail ← compileAt graph path port barriers (pc+1+1+1) (.literal dest::rest) fresh (fuel-2)
                let region := CodeTable.lift off (copy ▸ checked) ok.2.2.2 ok.2.2.1 tail.region
                let push := sourceRow src (pc+1) (.Push ⟨0⟩)
                let read := sourceRow src (pc+1+1) .MLOAD
                let fault := Sites.terminal (sourceRow src (pc+1+1+1) .JUMP)
                return ⟨by rw [hs,ok.1,ok.2.1]; exact region,
                  .buffer row (.wire false push (.branch read tail.sites fault))⟩
            | _ => pure ()
          if zero : operation = .ISZERO then
            match hs : slots with
            | .local n::b::rest =>
              if fits : b = .local n ∧ rest.length+3 ≤ 1024 then
                if let some z := ZeroBranch.at? graph pc then
                  spend pc (stepCost slots.length + stepCost (slots.length+1))
                  let yes ← compileAt graph path port barriers z.addr (.literal 0::rest) fresh (fuel-2)
                  let no ← compileAt graph path port barriers (z.jumpPC+1) (.local n::rest) fresh
                    (fuel-2-yes.sites.count)
                  let region := ZeroBranch.lift z (.local n) rest (zero ▸ checked) fits.2 yes.region no.region
                  let pushRow := sourceRow src (pc+1) (.Push z.push)
                  let jumpRow := sourceRow src z.jumpPC .JUMPI
                  return ⟨by rw [hs,fits.1]; exact region,
                    .wire false row (.wire false pushRow (.branch jumpRow yes.sites no.sites))⟩
            | _ => pure ()
          let next : Next src (pc+1) port := fun stack id => compileAt graph path port barriers (pc+1) stack id fuel
          if operation ∈ [Operation.MCOPY,.CALLDATACOPY,.CODECOPY,.RETURNDATACOPY,.EXTCODECOPY] then
            if slots.length < operation.popArity then reject pc "operand stack underflow"
            let t ← next (slots.drop operation.popArity) fresh
            let some region := Transfers.compile? operation checked cap t.region | reject pc "invalid copy operands"
            return ⟨region,.buffer row t.sites⟩
          if let some plan := Packed.simplify? src sourceRow stepCost pc operation slots fresh (fuel+1) then
            spend pc (plan.work-stepCost slots.length)
            let t ← compileAt graph path port barriers plan.next plan.args plan.fresh
              (fuel - (plan.count-1))
            return ⟨Packed.resume (plan.lift t.region),.simplified plan.sites t.region.body t.sites⟩
          if let some o := operator? operation then
            if exactOp : o.op = operation then
              return ← scalar? o (exactOp ▸ checked) fresh (exactOp ▸ cap) next
            else reject pc "inconsistent instruction metadata"
          if let some k := Creation.ofOp operation then
            if exactOp : k.op = operation then
              return ← creation? k (exactOp ▸ checked) fresh (exactOp ▸ cap) next
            else reject pc "inconsistent instruction metadata"
          if let some k := Message.ofOp operation then
            if exactOp : k.op = operation then
              return ← message? k (exactOp ▸ checked) fresh (exactOp ▸ cap) next
            else reject pc "inconsistent instruction metadata"
          let some ⟨_,o⟩ := intrins? operation | reject pc s!"unsupported operation {reprStr operation}"
          if exactOp : o.op = operation then
            primitive? o (exactOp ▸ checked) fresh (exactOp ▸ cap) next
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

/-- A speculative join can hide an enclosing exit or merge the word used
    for an internal return. Retry only after locating the responsible site. -/
private def refineJoins {src} (graph : SourceInfo src) (budget : Nat) :
    Nat → Attempt (Block src 0 [])
  | 0 => compileAt graph {} none [] 0 [] 0 budget
  | n+1 => do
    match ← tried (compileAt graph {} none [] 0 [] 0 budget) with
    | .ok block => return block
    | .error failure =>
      let suspect := failure.suspect <|> failure.blocked.map (fun h => h.pc.toNat)
      match suspect with
      | some target =>
        let skip := graph.excluded.insert target
        let skip := if failure.blocked.isSome then skip.insert failure.pc else skip
        let skip := match failure.blocked.bind Port.exit with
          | some (dest,_) => skip.insert dest.toNat
          | none => skip
        if skip.size == graph.excluded.size then throw failure
        else refineJoins {graph with excluded := skip} budget n
      | none => throw failure

/-- A saved return address can also justify a cut at the call site.
    Passing a large tuple at every call can obscure small functions, so
    only try this when the ordinary region tree has grown large or run out
    of space. The alternative has a separate, smaller search bound. -/
def analyze (src : ByteArray) : Except Failure (Block src 0 []) := Id.run do
  let targets := IR.Targets.compile src
  let (contexts,exits,guards,continuations,parents) := Context.regions src targets
  -- HIR scanners propose physical instruction groups once per source.
  -- A context can consume one only after checking the actual stack, bytes,
  -- writers, metering and continuation in the structured producer.
  let img := Graph.index src (decode src.data.toList)
  let errors : Std.HashMap Nat MemoryPresentation.ErrorFrame.Frame :=
    (MemoryPresentation.ErrorFrame.analyze img).fold (fun acc _ frame => acc.insert frame.firstPC frame) {}
  let packed := MemoryPresentation.PackedHash.analyze img
  let frames := Packed.callFrames img parents errors packed
  let graph : SourceInfo src := {targets,compiled := rfl,contexts,exits,guards,errors,packed,frames}
  let budget := min 262144 (max 4096 (32 * src.size))
  let work := min 1200000 (max 32768 (512 * src.size))
  let primary := match refineJoins graph budget 5 work with
    | .ok block _ => Except.ok block
    | .error issue _ => Except.error issue
  match primary with
  | .ok block => if block.sites.count ≤ 131072 then return primary
  | .error e => if e.reason != "structured instruction budget exhausted" then return primary
  if !continuations.isEmpty then
    match refineJoins {graph with continuations} (min budget 65536) 2 (min work 393216) with
    | .ok compact _ => return .ok compact
    | .error .. => pure ()
  return primary

def compile (src : ByteArray) : Option (Block src 0 []) := (analyze src).toOption

def Block.evidence {src} (a : Block src 0 []) : Evidence :=
  ⟨src,⟨[],a.region.body,src.data.toList,.evm64⟩,startRegion a.region⟩

end Decompiler.High.Flow
