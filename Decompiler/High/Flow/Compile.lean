import Decompiler.High.Flow.Join
import Decompiler.High.Flow.Candidates
import Decompiler.High.Flow.Power
import Decompiler.High.Flow.Effects
import Decompiler.High.Flow.Message
import Decompiler.High.Flow.Environment
import Decompiler.High.Flow.Branch
import Decompiler.High.Flow.WordResult
import Decompiler.High.Flow.StoreBytes
import Decompiler.High.Flow.ReadBytes
import Decompiler.High.Flow.PaidSize
import Decompiler.High.Flow.Transfers

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Imm Row)
open Dispatcher (Valid)

/-- Branch copies have distinct occurrences but the same physical origin.
    Wiring has no visible expression; its paid checkpoint remains in the file. -/
inductive SiteTree where
  | returnedWords
  | leftLoop
  | outerExit (inner : SiteTree)
  | shared (first tail : SiteTree)
  | loop (noOperands : Bool) (row : Row) (tail : SiteTree)
  | wordResult (store length address exit : Row)
  | terminal (row : Row)
  | wire (atOperand : Bool) (row : Row) (tail : SiteTree)
  | bind (row : Row) (tail : SiteTree)
  | buffer (row : Row) (tail : SiteTree)
  | calculate (row : Row) (tail : SiteTree)
  | message (row : Row) (tail : SiteTree)
  | branch (row : Row) (yes no : SiteTree)

/-- The score and exit information accompany each subtree while we build
    it. Speculative branches can account for both arms in constant time. -/
structure Sites where
  tree : SiteTree
  count : Nat
  returns : Bool
  breaks : Bool

namespace Sites

def returnedWords : Sites := ⟨.returnedWords,0,true,false⟩
def leftLoop : Sites := ⟨.leftLoop,0,false,true⟩
def terminal (r : Row) : Sites := ⟨.terminal r,1,false,false⟩
def wordResult (store length addr exit : Row) : Sites := ⟨.wordResult store length addr exit,4,false,false⟩

private def before (make : SiteTree → SiteTree) (tail : Sites) : Sites :=
  {tail with tree := make tail.tree, count := tail.count+1}

def wire (operand : Bool) (r : Row) := before (.wire operand r)
def bind (r : Row) := before (.bind r)
def buffer (r : Row) := before (.buffer r)
def calculate (r : Row) := before (.calculate r)
def message (r : Row) := before (.message r)

def outerExit (t : Sites) : Sites := ⟨.outerExit t.tree,t.count,false,t.returns⟩
def loop (empty : Bool) (r : Row) (t : Sites) : Sites := ⟨.loop empty r t.tree,t.count+1,t.breaks,false⟩

def shared (a b : Sites) : Sites :=
  ⟨.shared a.tree b.tree,a.count+b.count,a.returns && b.returns,a.breaks || (a.returns && b.breaks)⟩

def branch (r : Row) (a b : Sites) : Sites :=
  ⟨.branch r a.tree b.tree,1+a.count+b.count,a.returns || b.returns,a.breaks || b.breaks⟩

end Sites

structure Block (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port := none) where
  region : Region src pc slots port
  sites : Sites

private def sourceRow (src : ByteArray) (pc : UInt256) (op : Operation) : Row :=
  let b := src[pc.toNat]?.getD 0
  ⟨pc.toNat,1+pushWidth b,b.toNat,Gas.baseCost .Osaka op⟩

private def input? (p : Operation.PushOp) (imm : Imm) :
    Option { result : UInt256 × Nat //
      if p.width.val = 0 then result.1 = 0 ∧ result.2 = 1
      else ∃ n, imm = some (result.1,n) ∧ result.2 = n+1 } := do
  if empty : p.width.val = 0 then
    return ⟨(0,1),by simp [empty]⟩
  else
    match h : imm with
    | none => none
    | some (v,n) => return ⟨(v,n+1),by simp [empty,h]⟩

structure Failure where
  pc : Nat
  reason : String
  again : Option (Nat × List Nat) := none
  blocked : Option Port := none
  lost : Option Nat := none
  suspect : Option Nat := none
  deriving Repr

private abbrev ConventionKey := Nat × Nat × List Nat

private structure SearchState where
  remaining : Nat
  conventions : Std.HashMap ConventionKey (Option (List Arg)) := {}

private abbrev Attempt := EStateM Failure SearchState

/-- Inspect a speculative result while retaining its spent work and its
    reusable incoming-stack proposals, even when the region is rejected. -/
private def tried {α} (job : Attempt α) : Attempt (Except Failure α) := fun state =>
  match job state with
  | .ok a next => .ok (.ok a) next
  | .error issue next => .ok (.error issue) next

private def spend (pc : UInt256) (cost : Nat) : Attempt Unit := fun state =>
  if cost > state.remaining then
    .error {pc := pc.toNat,reason := "structured search work limit"} {state with remaining := 0}
  else .ok () {state with remaining := state.remaining-cost}

private def proposal {src} (graph : SourceInfo src) (port : Option Port) (barriers : List Port)
    (pc addr : UInt256) (slots rest : List Arg) : Attempt (Option (Nat × List Arg)) := do
  let busy (target : Nat) := graph.excluded.contains target || (port.toList++barriers).any
    (fun h => h.pc.toNat == target || h.exit.any (fun e => e.1.toNat == target))
  unless graph.contexts.isEmpty do
    if let some c := graph.contexts[Context.key graph.targets ⟨pc.toNat,Context.words slots⟩]? then
      return if busy c.pc then none else some (c.pc,Context.operands c.stack)
  let some target := graph.joins[pc.toNat]? | return none
  if busy target then return none
  let key : ConventionKey := (pc.toNat,target,rest.map (fun a =>
    match a with | .literal v => v.toNat+1 | .local _ => 0))
  let state ← get
  if let some hit := state.conventions[key]? then return hit.map (fun ws => (target,ws))
  let (guess,visits) := incoming src graph.targets target addr.toNat (pc+1).toNat rest
  spend pc visits
  modify fun state => {state with conventions := state.conventions.insert key guess}
  return guess.map (fun ws => (target,ws))

private def reject {α} (pc : UInt256) (why : String) : Attempt α := throw {pc := pc.toNat,reason := why}

/-- Alpha-normalize the live stack on the active path. Keep known
    jump destinations distinct and preserve the equality of word aliases. -/
private def shapeKey (targets : IR.Targets) (slots : List Arg) : List Nat := Id.run do
  let mut names : Std.HashMap Nat Nat := {}
  let mut result := []
  for slot in slots do
    match slot with
    | .literal v => result := (if targets.accepts v.toNat then 3*v.toNat+2 else 0)::result
    | .local n =>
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
      if free : Arg.local fresh ∉ rest then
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
    if free : Arg.local fresh ∉ rest then
      let t ← next (shape.slots fresh rest) (fresh+1)
      return ⟨partition ▸ applyRule o site args rest arity fits fresh free t.region,.bind (sourceRow src pc o.op) t.sites⟩
    else reject pc "conflicting live binding"
  else reject pc "operand stack underflow"

private def write? {src pc slots port} (narrow : Bool)
    (site : Valid src pc (if narrow then .MSTORE8 else .MSTORE) none)
    (fresh : Nat) (next : Next src (pc+1) port) : Attempt (Block src pc slots port) := do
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
      | .local _ => pure ()
      let t ← next rest fresh
      let row := sourceRow src pc (if narrow then .MSTORE8 else .MSTORE)
      return ⟨by subst slots; exact Bytes.store narrow p value rest site (by omega) t.region,.buffer row t.sites⟩
    else reject pc "EVM stack capacity exceeded"
  | _ => reject pc "operand stack underflow"

private def message? {src pc slots port} (k : Message) (site : Valid src pc k.op none) (fresh : Nat)
    (cap : slots.length+k.op.pushArity ≤ 1024+k.op.popArity) (next : Next src (pc+1) port) :
    Attempt (Block src pc slots port) := do
  let args := slots.take k.op.popArity
  let rest := slots.drop k.op.popArity
  have partition : args++rest = slots := List.take_append_drop ..
  have fits : (args++rest).length+k.op.pushArity ≤ 1024+k.op.popArity := partition ▸ cap
  if yes : args.length = k.op.popArity ∧ Arg.local fresh ∉ rest ∧ Arg.local (fresh+1) ∉ rest then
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

private def compileAt {src : ByteArray} (graph : SourceInfo src) (visited : Visited) (port : Option Port) (barriers : List Port) (pc : UInt256) (slots : List Arg) (fresh : Nat) :
    Nat → Attempt (Block src pc slots port)
  | 0 => reject pc "structured instruction budget exhausted"
  | fuel+1 => do
    spend pc (1+slots.length/8)
    if let some returned := atPort src pc slots port then return returned
    if let some outer := barriers.find? (fun h => covers h pc slots) then
      throw {pc := pc.toNat,reason := "candidate crosses an enclosing continuation",blocked := some outer}
    let some (op,imm) := DecompilerBase.Formal.decode src pc.toNat | reject pc "invalid or unavailable Osaka opcode"
    let mut path := visited
    if op == .JUMPDEST then
      let key := (pc.toNat,shapeKey graph.targets slots)
      if path.contains key then throw {pc := pc.toNat,reason := "unclosed recurrent control-flow context",again := some key}
      path := path.insert key
    if cap : slots.length+op.pushArity ≤ 1024+op.popArity then
      if checked : Valid src pc op imm then
        let row := sourceRow src pc op
        let build : (o : Operation) → (arg : Imm) → Valid src pc o arg →
            slots.length+o.pushArity ≤ 1024+o.popArity → Attempt (Block src pc slots port) := fun
        | .StopArith .STOP,none,checked,cap => do
          return ⟨halt .stop slots checked cap,.terminal row⟩
        | .System .INVALID,none,checked,cap => do
          return ⟨halt .invalid slots checked cap,.terminal row⟩
        | .Push p,arg,checked,cap => do
          let some ⟨(v,w),rule⟩ := input? p arg | reject pc "invalid PUSH encoding"
          let tail ← compileAt graph path port barriers (pc+UInt256.ofNat w) (.literal v::slots) fresh fuel
          return ⟨push p arg checked cap v w rule tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
        | .StackMemFlow .JUMPDEST,none,checked,cap => do
          match ← tried (compileAt graph path port barriers (pc+1) slots fresh fuel) with
          | .ok t => return ⟨destination checked cap t.region,.wire (meterInOperand t.region.body) row t.sites⟩
          | .error issue =>
            unless issue.again == some (pc.toNat,shapeKey graph.targets slots) do throw issue
            let some ⟨h,layout⟩ := Loops.layoutAt graph.targets pc slots fresh | throw issue
            if good : h.pc = pc ∧ Loops.fitsLayout h.fixed slots = true ∧ layout.names.length ≤ 1024 then
              have physical : Valid src h.pc .JUMPDEST none := good.1 ▸ checked
              let buildLoop (after : Option Port) : Attempt (Block src pc slots after) := do
                let inner ← compileAt graph path (some (h.inLoop after)) (port.toList++barriers) (h.pc+1)
                  (Loops.slotNames layout.names h.fixed) (fresh+2*slots.length) fuel
                let loop := Loops.wrap layout physical good.2.2 slots good.2.1 inner.region
                return ⟨good.1 ▸ loop,.loop layout.names.isEmpty row inner.sites⟩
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
            else throw issue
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
            if freshOK : Arg.local fresh ∉ rest then
              let t ← compileAt graph path port barriers (pc+1) (.local fresh::rest) (fresh+1) fuel
              return ⟨by subst slots; exact calculation powerRule checked [x,y] rest rfl cap fresh freshOK t.region,
                .calculate row t.sites⟩
            else reject pc "inconsistent instruction metadata"
          | _ => reject pc "operand stack underflow"
        | .StackMemFlow .JUMP,none,checked,cap => do
          match hs : slots with
          | .literal addr::rest =>
            if dest : graph.targets.accepts addr.toNat then
              let tail ← compileAt graph path port barriers addr rest fresh fuel
              return ⟨by subst slots; exact jump checked cap (graph.target dest) tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
            else reject pc "invalid jump destination"
          | .local n::_ => throw {pc := pc.toNat,reason := "unresolved jump destination",lost := some n}
          | [] => reject pc "operand stack underflow"
        | .StackMemFlow .JUMPI,none,checked,cap => do
          match hs : slots with
          | .literal addr::.literal v::rest =>
            if dest : v.toNat = 0 ∨ graph.targets.accepts addr.toNat = true then
              let to := if v.toNat = 0 then pc+1 else addr
              let tail ← compileAt graph path port barriers to rest fresh fuel
              return ⟨by subst slots; exact knownIf checked cap (dest.imp_right graph.target) tail.region,.wire (meterInOperand tail.region.body) row tail.sites⟩
            else reject pc "invalid taken jump destination"
          | .literal addr::c::rest =>
            if dest : graph.targets.accepts addr.toNat then
              let arms (scope : Option Port) (stopBefore : List Port) : Attempt (Block src pc slots scope) := do
                let yes ← compileAt graph path scope stopBefore addr rest fresh fuel
                let no ← compileAt graph path scope stopBefore (pc+1) rest fresh (fuel-yes.sites.count)
                return ⟨by subst slots; exact jumpIf checked cap (graph.target dest) yes.region no.region,
                  .branch row yes.sites no.sites⟩
              if let some (target,guessed) ← proposal graph port barriers pc addr slots rest then
                if let some ⟨h,p⟩ := Loops.layoutAt graph.targets (UInt256.ofNat target) guessed fresh then
                  let entry := {h with exit := port.bind Port.exit}
                  match ← tried (arms (some entry) (port.toList++barriers)) with
                  | .ok first =>
                    if first.sites.returns then
                      match ← tried (compileAt graph path port barriers h.pc (Loops.slotNames p.names h.fixed)
                          (fresh + p.names.length) (fuel-first.sites.count)) with
                      | .ok tail => return ⟨Loops.join p first.region tail.region,.shared first.sites tail.sites⟩
                      | .error issue =>
                        if issue.lost.any p.names.contains then throw {issue with suspect := some h.pc.toNat}
                        throw issue
                  | .error issue =>
                    unless issue.blocked == some entry || (issue.blocked.isSome && issue.blocked == port) do
                      throw issue
              arms port barriers
            else reject pc "invalid taken jump destination"
          | _ => reject pc "unresolved conditional destination"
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
          if free : Arg.local fresh ∉ slots then
            let t ← compileAt graph path port barriers (pc+1) (.local fresh::slots) (fresh+1) fuel
            return ⟨Bytes.paidSize slots checked cap fresh free t.region,.calculate row t.sites⟩
          else reject pc "conflicting live binding"
        | .StackMemFlow .MLOAD,none,checked,_ => do
          match hs : slots with
          | p::rest =>
            if good : rest.length+1 ≤ 1024 ∧ Arg.local fresh ∉ rest then
              let t ← compileAt graph path port barriers (pc+1) (.local fresh::rest) (fresh+1) fuel
              return ⟨by subst slots; exact Bytes.readWord p rest checked good.1 fresh good.2 t.region,
                .calculate row t.sites⟩
            else reject pc "invalid stack or live binding"
          | _ => reject pc "operand stack underflow"
        | .Keccak .KECCAK256,none,checked,_ => do
          match hs : slots with
          | p::n::rest =>
            if good : rest.length+2 ≤ 1024 ∧ Arg.local fresh ∉ rest then
              let t ← compileAt graph path port barriers (pc+1) (.local fresh::rest) (fresh+1) fuel
              return ⟨by subst slots; exact Bytes.hash p n rest checked good.1 fresh good.2 t.region,
                .calculate row t.sites⟩
            else reject pc "invalid stack or live binding"
          | _ => reject pc "operand stack underflow"
        | .StackMemFlow .MSTORE,none,checked,_ =>
          write? false checked fresh (fun args id => compileAt graph path port barriers (pc+1) args id fuel)
        | .StackMemFlow .MSTORE8,none,checked,_ =>
          write? true checked fresh (fun args id => compileAt graph path port barriers (pc+1) args id fuel)
        | operation,none,checked,cap => do
          let next : Next src (pc+1) port := fun stack id => compileAt graph path port barriers (pc+1) stack id fuel
          if operation ∈ [Operation.MCOPY,.CALLDATACOPY,.CODECOPY,.RETURNDATACOPY,.EXTCODECOPY] then
            if slots.length < operation.popArity then reject pc "operand stack underflow"
            let t ← next (slots.drop operation.popArity) fresh
            let some region := Transfers.compile? operation checked cap t.region | reject pc "invalid copy operands"
            return ⟨region,.buffer row t.sites⟩
          if let some o := operator? operation then
            if exactOp : o.op = operation then
              return ← scalar? o (exactOp ▸ checked) fresh (exactOp ▸ cap) next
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
      else reject pc (if pc.toNat ≥ src.size then "missing explicit terminal instruction" else "truncated PUSH or invalid byte boundary")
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
        if skip.size == graph.excluded.size then throw failure
        else refineJoins {graph with excluded := skip} budget n
      | none => throw failure

private def plan (src : ByteArray) : Attempt (Block src 0 []) := do
  let graph : SourceInfo src := ⟨IR.Targets.compile src,rfl,{},{},{}⟩
  let simple ← tried (compileAt graph {} none [] 0 [] 0 (min (src.size+1) 4096))
  match simple with
  | .ok result => return result
  | .error err =>
    if err.again.isSome || err.reason == "structured instruction budget exhausted" || err.reason == "unresolved jump destination" then
      let budget := min (4*(src.size+1)) 24576
      let hinted := {graph with joins := joins src}
      match ← tried (compileAt hinted {} none [] 0 [] 0 budget) with
      | .ok complete => return complete
      | .error refined =>
        if refined.reason == "structured search work limit" then throw refined
        let contexts := Context.joins src graph.targets
        match ← tried (refineJoins {hinted with contexts} (min (16*(src.size+1)) 98304) 8) with
        | .ok complete => return complete
        | .error contextual =>
          if refined.again.isSome || refined.blocked.isSome then
            compileAt graph {} none [] 0 [] 0 budget
          else throw contextual
    else throw err


def analyze (src : ByteArray) : Except Failure (Block src 0 []) :=
  match plan src ⟨min 1200000 (max 32768 (512*src.size)),{}⟩ with
  | .ok block _ => .ok block
  | .error issue _ => .error issue

def compile (src : ByteArray) : Option (Block src 0 []) := (analyze src).toOption

def Block.evidence {src} (a : Block src 0 []) : Evidence :=
  ⟨src,⟨[],a.region.body,src.data.toList⟩,startRegion a.region⟩

end Decompiler.High.Flow
