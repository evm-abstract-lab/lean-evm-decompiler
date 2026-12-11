import Decompiler.High.Flow.Join
import Decompiler.High.Flow.Candidates
import Decompiler.High.Flow.Power
import Decompiler.High.Flow.Effects
import Decompiler.High.Flow.Message
import Decompiler.High.Flow.Environment
import Decompiler.High.Flow.Branch
import Decompiler.High.Flow.Exit

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Imm Row)
open Dispatcher (Valid)

/-- Branch copies have distinct occurrences but the same physical origin.
    Wiring has no visible expression; its paid checkpoint remains in the file. -/
inductive Sites where
  | returnedWords
  | shared (first tail : Sites)
  | loop (noOperands : Bool) (row : Row) (tail : Sites)
  | terminal (row : Row)
  | wire (row : Row) (tail : Sites)
  | bind (row : Row) (tail : Sites)
  | calculate (row : Row) (tail : Sites)
  | message (row : Row) (tail : Sites)
  | branch (row : Row) (yes no : Sites)

private def Sites.count : Sites → Nat
  | .returnedWords => 0
  | .terminal _ => 1
  | .wire _ t | .bind _ t | .calculate _ t | .message _ t | .loop _ _ t => 1+t.count
  | .branch _ yes no => 1+yes.count+no.count
  | .shared first tail => first.count+tail.count

private def Sites.yields : Sites → Bool
  | .returnedWords => true
  | .terminal _ | .loop .. => false
  | .wire _ t | .bind _ t | .calculate _ t | .message _ t | .shared _ t => t.yields
  | .branch _ yes no => yes.yields || no.yields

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
  deriving Repr

private abbrev Attempt := Except Failure

private def reject {α} (pc : UInt256) (why : String) : Attempt α := .error {pc := pc.toNat,reason := why}

/-- Alpha-normalize the live stack on the active path. Preserve every known
    constant (including return destinations) and the equality of word aliases. -/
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
      return ⟨partition ▸ constantCalculation o site args rest known arity fits t.region,.wire row t.sites⟩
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
    else none

private def compileAt {src : ByteArray} (graph : SourceInfo src) (visited : Visited) (port : Option Port) (barriers : List Port) (pc : UInt256) (slots : List Arg) (fresh : Nat) :
    Nat → Attempt (Block src pc slots port)
  | 0 => reject pc "structured instruction budget exhausted"
  | fuel+1 => do
    if let some returned := atPort src pc slots port then return returned
    if let some outer := barriers.find? (fun h => h.pc == pc && Loops.fitsLayout h.fixed slots) then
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
          return ⟨push p arg checked cap v w rule tail.region,.wire row tail.sites⟩
        | .StackMemFlow .JUMPDEST,none,checked,cap => do
          match compileAt graph path port barriers (pc+1) slots fresh fuel with
          | .ok t => return ⟨destination checked cap t.region,.wire row t.sites⟩
          | .error issue =>
            unless issue.again == some (pc.toNat,shapeKey graph.targets slots) do throw issue
            let some ⟨h,layout⟩ := Loops.layoutAt graph.targets pc slots fresh | throw issue
            if good : h.pc = pc ∧ Loops.fitsLayout h.fixed slots = true ∧ layout.names.length ≤ 1024 then
              let inner ← compileAt graph path (some h) (port.toList++barriers) (h.pc+1) (Loops.slotNames layout.names h.fixed)
                (fresh+2*slots.length) fuel
              have physical : Valid src h.pc .JUMPDEST none := good.1 ▸ checked
              let loop := Loops.wrap layout physical good.2.2 slots good.2.1 inner.region
              return ⟨good.1 ▸ loop,.loop layout.names.isEmpty row inner.sites⟩
            else throw issue
        | .StackMemFlow .PC,none,checked,cap => do
          let t ← compileAt graph path port barriers (pc+1) (.literal pc::slots) fresh fuel
          return ⟨sourcePC checked cap t.region,.wire row t.sites⟩
        | .StackMemFlow .POP,none,checked,cap => do
          match hs : slots with
          | [] => reject pc "operand stack underflow"
          | _::rest =>
            let tail ← compileAt graph path port barriers (pc+1) rest fresh fuel
            return ⟨by subst slots; exact pop checked cap tail.region,.wire row tail.sites⟩
        | .Dup d,none,checked,cap => do
          match found : slots[d.idx.val]? with
          | none => reject pc "operand stack underflow"
          | some a =>
            let tail ← compileAt graph path port barriers (pc+1) (a::slots) fresh fuel
            return ⟨dup d a found checked cap tail.region,.wire row tail.sites⟩
        | .Swap d,none,checked,cap => do
          match found : slots.exchange 0 (d.idx.val+1) with
          | none => reject pc "operand stack underflow"
          | some after =>
            let tail ← compileAt graph path port barriers (pc+1) after fresh fuel
            return ⟨swap d found checked cap tail.region,.wire row tail.sites⟩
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
              return ⟨by subst slots; exact jump checked cap (graph.target dest) tail.region,.wire row tail.sites⟩
            else reject pc "invalid jump destination"
          | _ => reject pc "unresolved jump destination"
        | .StackMemFlow .JUMPI,none,checked,cap => do
          match hs : slots with
          | .literal addr::.literal v::rest =>
            if dest : v.toNat = 0 ∨ graph.targets.accepts addr.toNat = true then
              let to := if v.toNat = 0 then pc+1 else addr
              let tail ← compileAt graph path port barriers to rest fresh fuel
              return ⟨by subst slots; exact knownIf checked cap (dest.imp_right graph.target) tail.region,.wire row tail.sites⟩
            else reject pc "invalid taken jump destination"
          | .literal addr::c::rest =>
            if dest : graph.targets.accepts addr.toNat then
              let arms (scope : Option Port) (stopBefore : List Port) : Attempt (Block src pc slots scope) := do
                let yes ← compileAt graph path scope stopBefore addr rest fresh fuel
                let no ← compileAt graph path scope stopBefore (pc+1) rest fresh (fuel-yes.sites.count)
                return ⟨by subst slots; exact jumpIf checked cap (graph.target dest) yes.region no.region,
                  .branch row yes.sites no.sites⟩
              if let some target := graph.joins[pc.toNat]? then
                if !(port.any (fun h => h.pc.toNat == target)) then
                  if let some guessed := incoming src graph.targets target addr.toNat (pc+1).toNat rest then
                    if let some ⟨h,p⟩ := Loops.layoutAt graph.targets (UInt256.ofNat target) guessed fresh then
                      match arms (some h) (port.toList++barriers) with
                      | .ok first =>
                        if first.sites.yields then
                          let tail ← compileAt graph path port barriers h.pc (Loops.slotNames p.names h.fixed)
                            (fresh + p.names.length) (fuel-first.sites.count)
                          return ⟨Loops.join p first.region tail.region,.shared first.sites tail.sites⟩
                      | .error issue =>
                        unless issue.blocked == some h || (issue.blocked.isSome && issue.blocked == port) do
                          throw issue
              arms port barriers
            else reject pc "invalid taken jump destination"
          | _ => reject pc "unresolved conditional destination"
        | .System .RETURN,none,checked,cap => do
          match hs : slots with
          | p::n::rest => return ⟨by subst slots; exact window .returned p n rest checked cap,.terminal row⟩
          | _ => reject pc "operand stack underflow"
        | .System .REVERT,none,checked,cap => do
          match hs : slots with
          | p::n::rest => return ⟨by subst slots; exact window .reverted p n rest checked cap,.terminal row⟩
          | _ => reject pc "operand stack underflow"
        | operation,none,checked,cap => do
          let next : Next src (pc+1) port := fun stack id => compileAt graph path port barriers (pc+1) stack id fuel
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

def analyze (src : ByteArray) : Except Failure (Block src 0 []) :=
  let graph : SourceInfo src := ⟨IR.Targets.compile src,rfl,{}⟩
  let simple := compileAt graph {} none [] 0 [] 0 (min (src.size+1) 4096)
  match simple with
  | .ok result => .ok result
  | .error err =>
    if err.again.isSome || err.reason == "structured instruction budget exhausted" then
      let budget := min (4*(src.size+1)) 24576
      match compileAt {graph with joins := joins src} {} none [] 0 [] 0 budget with
      | .ok complete => .ok complete
      | .error refined =>
        if refined.again.isSome || refined.blocked.isSome then compileAt graph {} none [] 0 [] 0 budget else .error refined
    else .error err


def compile (src : ByteArray) : Option (Block src 0 []) := (analyze src).toOption

def Block.evidence {src} (a : Block src 0 []) : Evidence :=
  ⟨src,⟨[],a.region.body,src.data.toList⟩,startRegion a.region⟩

end Decompiler.High.Flow
