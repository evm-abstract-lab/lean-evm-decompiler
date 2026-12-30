import Decompiler.High.Flow.Quotient
import Decompiler.High.Flow.SharedReturns
import Decompiler.High.Flow.Demand

/-!
A short scalar window can establish bounds that are lost at ordinary
joins. Split only the proof of the unsigned calculation, never the
emitted operation or its charges. The final menu uses the same region
builder and verifies every proposed return.
-/
namespace Decompiler.High.Flow.Routes.Scaled
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)
open private visitCost spend scalar? boundedStep from Decompiler.High.Flow.Engine
open _root_.Decompiler.High.Flow.Routes.Quotient (signedDiv zeroStep unsignedStep finishStep upper cover)
open Bounds (interval)

private def failAt {α : Type} (pc : UInt256) (reason : String) : Attempt α :=
  throw {pc := pc.toNat,reason}

/-- Reuse the scalar and stack proofs for the short section between the
    first DIV and the rounded product. Only the ordinary checker may
    compile an error arm or the continuation after the product. -/
private def arithmetic {src} (g : SourceInfo src) (port : Option Port) (last : Nat)
    (pc : UInt256) (slots : List Arg) (fresh : Nat) :
    Nat → Attempt (Block src pc slots port)
  | 0 => failAt pc "short arithmetic window exhausted"
  | fuel+1 => do
    spend pc (visitCost src pc.toNat slots.length)
    let some ⟨(op,imm),site⟩ := fetchSite? src pc | failAt pc "arithmetic site"
    if safe : floor port ≤ fresh then
      if cap : slots.length + op.pushArity ≤ 1024 + op.popArity then
        let row := sourceRow src pc op
        let next := fun args id => arithmetic g port last (pc+1) args id fuel
        let build : (o : Operation) → (arg : DecompilerBase.Formal.Imm) → Valid src pc o arg →
            slots.length + o.pushArity ≤ 1024 + o.popArity → Attempt (Block src pc slots port) := fun
          | .Push p,arg,h,room => do
            let some ⟨(v,w),rule⟩ := pushInput? p arg | failAt pc "push"
            let t ← arithmetic g port last (pc+UInt256.ofNat w) (.literal v::slots) fresh fuel
            return ⟨push p arg h room v w rule t.region,.wire (meterInOperand t.region.body) row t.sites⟩
          | .Dup d,none,h,room => do
            match found : slots[d.idx.val]? with
            | none => failAt pc "dup"
            | some v =>
              let t ← next (v::slots) fresh
              return ⟨dup d v found h room t.region,.wire (meterInOperand t.region.body) row t.sites⟩
          | .Swap d,none,h,room => do
            match found : slots.exchange 0 (d.idx.val+1) with
            | none => failAt pc "swap"
            | some args =>
              let t ← next args fresh
              return ⟨swap d found h room t.region,.wire (meterInOperand t.region.body) row t.sites⟩
          | .StackMemFlow .JUMPDEST,none,h,room => do
            let t ← next slots fresh
            return ⟨destination h room t.region,.wire (meterInOperand t.region.body) row t.sites⟩
          | .StackMemFlow .JUMP,none,h,room => do
            match hs : slots with
            | .literal dest::rest =>
              if ok : g.targets.accepts dest.toNat then
                let t ← arithmetic g port last dest rest fresh fuel
                return ⟨by subst slots; exact jump h room (g.target ok) t.region,
                  .wire (meterInOperand t.region.body) row t.sites⟩
              else failAt pc "bad literal jump"
            | _ => failAt pc "dynamic jump"
          | .StackMemFlow .JUMPI,none,h,room => do
            match hs : slots with
            | .literal dest::c::rest =>
              if ok : g.targets.accepts dest.toNat then
                let d := Predicate.word (c := c) (rest := rest) h (by subst slots; exact room) (g.target ok)
                let yes ← compileAt g {} port [] d.addr d.yesArgs fresh fuel
                let no ← arithmetic g port last (d.jumpPC+1) d.noArgs fresh (fuel-yes.sites.weight)
                return ⟨hs ▸ d.split yes.region no.region,.branch row yes.sites no.sites⟩
              else failAt pc "bad guard"
            | _ => failAt pc "dynamic guard"
          | o,none,h,room => do
            match hs : slots with
            | a::b::rest =>
              if fits : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
                if div : o = .DIV then
                  let step := unsignedStep a b rest (div ▸ h) fits.1 fresh fits.2 safe
                  return ← boundedStep row fresh next (hs ▸ step)
                if pc.toNat == last then
                  if good : o = .MUL ∧ ((interval a).2-1) * ((interval b).2-1) < Bounds.half then
                    let step := finishStep a b rest (good.1 ▸ h) fits.1 fresh fits.2 safe good.2
                    return ← boundedStep row fresh (fun args id => compileAt g {} port [] (pc+1) args id fuel) (hs ▸ step)
                  else return ← failAt pc "product exceeds signed range"
            | _ => pure ()
            if zero : o = .ISZERO then
              match hs : slots with
              | a::rest =>
                if fits : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
                  let step := zeroStep a rest (zero ▸ h) fits.1 fresh fits.2 safe
                  return ← boundedStep row fresh next (hs ▸ step)
              | _ => pure ()
            let range := if mask : o = .AND then Bounds.mask? slots (mask ▸ h) fresh safe
              else Bounds.arithmetic? slots h fresh safe
            if let some step := range then return ← boundedStep row fresh next step
            let some rule := operator? o | failAt pc "unknown arithmetic operation"
            if agree : rule.op = o then
              scalar? rule (agree ▸ h) fresh safe (agree ▸ room) next
            else failAt pc "wrong operator"
          | _,_,_,_ => failAt pc "immediate"
        build op imm site cap
      else failAt pc "capacity"
    else failAt pc "scope"
termination_by fuel => fuel
decreasing_by all_goals omega

open private sameOrigins from Decompiler.High.Flow.SharedReturns

/-- Each case consumes search work. Only equal bodies with equal source
    locations are allowed to share one copy in the result.

    For A = 0 the mask clears the product. For A = 1 or 2 the
    numerator before division is small. For A ≥ 3 the divisor A+B
    is at least three. Interval transfer checks the nonwrapping sums
    and products before using these bounds. -/
private def proveRatio {src} (g : SourceInfo src) (port : Option Port) (last : Nat)
    (pc : UInt256) (slots : List Arg) (fresh budget : Nat) : Attempt (Block src pc slots port) := do
  spend pc (visitCost src pc.toNat slots.length)
  match hs : slots with
  | a::b::rest =>
    if ok : Valid src pc .DIV none ∧ rest.length+1 ≤ 1024 ∧ Fresh fresh rest ∧ floor port ≤ fresh then
      let hi := upper a b
      let arm (lo high : Nat) := arithmetic g port last (pc+1)
        (.bounded fresh lo high::rest) (fresh+1) (min 512 (budget-1))
      let z ← arm 0 1
      let f ← arm 1 3
      let m ← arm 3 hi
      unless sameOrigins z.sites.tree f.sites.tree && sameOrigins z.sites.tree m.sites.tree do
        return ← failAt pc "different locations on proof split"
      if same : z.region.body = f.region.body ∧ z.region.body = m.region.body then
        let body := cover fresh hi rest z.region f.region m.region same
        let step := unsignedStep a b rest ok.1 ok.2.1 fresh ok.2.2.1 ok.2.2.2
        return ⟨hs ▸ step.lift body,.calculate (sourceRow src pc .DIV) z.sites⟩
      else failAt pc "different code on proof split"
    else failAt pc "invalid initial division"
  | _ => failAt pc "division arguments"

private def proveSign {src} (g : SourceInfo src) (port : Option Port)
    (pc : UInt256) (slots : List Arg) (fresh budget : Nat) : Attempt (Block src pc slots port) := do
  spend pc (visitCost src pc.toNat slots.length)
  match hs : slots with
  | a::.literal n::rest =>
    if ok : Valid src pc .SDIV none ∧ rest.length+1 ≤ 1024 ∧ Fresh fresh rest ∧ floor port ≤ fresh ∧
        2 ≤ n.toNat ∧ n.toNat < UInt256.size/2 then
      let yes ← compileAt g {} port [] (pc+1) (.signed fresh false::rest) (fresh+1) (budget-1)
      let neg ← compileAt g {} port [] (pc+1) (.signed fresh true::rest) (fresh+1) (budget-1-yes.sites.weight)
      let ⟨site,room,free,safe,lo,hi⟩ := ok
      let code := signedDiv a n rest site room lo hi fresh free safe yes.region neg.region
      let x := yes.sites
      let y := neg.sites
      let branches := Sites.mk (.choice x.tree y.tree) (x.count+y.count) (x.returns || y.returns)
        (x.breaks || y.breaks) (x.grouped+y.grouped)
      return ⟨hs ▸ code,.calculate (sourceRow src pc .SDIV) branches⟩
    else failAt pc "unproved signed divisor"
  | _ => failAt pc "signed division requires a fixed divisor"

private structure Hint where
  entry : Nat
  firstDiv : Nat
  rounded : Nat
  ratio : Nat
  signedDiv : Nat

/-- Follow fallthrough for a proposed join within a straight-line segment.
    A return into this layout still needs a proof of every constant. -/
private def inputs {src} (g : SourceInfo src) (pc : UInt256) (slots : List Arg) (finish : Nat) :
    Option (List Parameter) := do
  let mut c : Context.Cursor := ⟨pc.toNat,Context.words slots⟩
  for _ in [:128] do
    if c.pc == finish then
      return c.stack.map (fun v => v.elim .any Parameter.exactWord)
    let (op,imm) ← Fetch.decode src c.pc
    c ← (Context.next src g.targets c op imm).head?
  none

private def layout (pc : Nat) (fixed : List Parameter) (fresh : Nat) :
    (h : Port) × Loops.Layout h :=
  let width := Route.arity fixed
  let names := List.range' fresh width
  let temps := List.range' (fresh+width) width
  have apart : ∀ n ∈ names, n ∉ temps := by
    intro n left right
    exact (Nat.not_le.mpr (List.mem_range'_1.mp left).2) (List.mem_range'_1.mp right).1
  ⟨⟨⟨.ofNat pc,fixed,.empty⟩,none,[],{}⟩,⟨names,temps,by simp [names,width],by simp [names,temps],
    List.nodup_range' 1,List.nodup_range' 1,apart,fresh,fun _ m => (List.mem_range'_1.mp m).1⟩⟩

private def runAt {src} (plan : Hint) (g : SourceInfo src) (port : Option Port)
    (pc : UInt256) (slots : List Arg) (fresh budget : Nat) : Attempt (Block src pc slots port) := do
  if pc.toNat == plan.signedDiv then return ← proveSign g port pc slots fresh budget
  if pc.toNat != plan.entry+1 then return ← compileAt g {} port [] pc slots fresh budget
  let some fixed := inputs g pc slots plan.firstDiv | failAt pc "division join not found"
  let chosen := layout plan.firstDiv fixed fresh
  let h := chosen.1
  let p := chosen.2
  if ok : floor port ≤ p.start ∧ h.saved.limit ≤ p.start then
    let entry := {h with exit := port.bind Port.exit,routes := [],index := {}}
    let head ← compileAt g {} (some entry) [] pc slots fresh budget
    unless head.sites.returns do return ← failAt pc "no division join arrival"
    let tail ← proveRatio g port plan.rounded h.pc (Loops.slotNames p.names h.fixed ++ h.saved.args)
      (fresh+p.names.length) (budget-head.sites.weight)
    return ⟨Loops.join p ok.1 ok.2 head.region tail.region,.shared head.sites tail.sites⟩
  else failAt pc "layout scope"

open private literalAt from Decompiler.High.Flow.ControlContext

/-- An out-of-line reciprocal with a literal numerator between SWAP2
    and the push of the division helper. The tests on the actual
    denominator, dividend and comparison remain in the compiler. -/
private def reciprocal? (src : ByteArray) (targets : IR.Targets) (pc : Nat) :
    Option Context.Reciprocal := do
  let (dest,jump) ← literalAt src (pc+1)
  guard (src[jump]? == some 0x57 && targets.accepts dest)
  let (resume,second) ← literalAt src (dest+1)
  let (label,swap) ← literalAt src second
  guard (src[swap]? == some 0x91 && targets.accepts label && targets.accepts resume)
  let (_,call) ← literalAt src (swap+1)
  let (helper,atJump) ← literalAt src call
  guard (targets.accepts helper && src[atJump]? == some 0x56 && atJump+1 == resume)
  let (back,tail) ← literalAt src (resume+1)
  guard (back < pc && targets.accepts back && src[tail]? == some 0x56 && tail+1 == label)
  return ⟨jump,label,true⟩

private def hints (src : ByteArray) (targets : IR.Targets) : Context.Divisions := Id.run do
  let mut ratios := Context.divisions src
  let mut pc := 0
  for _ in [:src.size] do
    let some byte := src[pc]? | break
    if byte == 0x12 then
      if let some r := reciprocal? src targets pc then
        ratios := ⟨ratios.tests.insert pc,ratios.branches.insert r.jump r⟩
    pc := pc+1+pushWidth byte
  return ratios

/-- Two scaled products followed by a masked rounded quotient, and a
    separate SDIV that tail-calls a sign test. All addresses are read
    from the image. The patterns only select cuts. -/
private def scan (src : ByteArray) (targets : IR.Targets) : Option Hint := do
  let mut start := 0
  let mut prior := none
  let mut latest := none
  let mut pair := none
  let mut signed := none
  let mut prev := 0
  let mut before := 0
  let mut p := 0
  for _ in [:src.size] do
    let some b := src[p]? | break
    if b == 0x5b then start := p
    if b == 4 && prev == 2 && before == 2 then
      prior := latest
      latest := some (start,p)
    if b == 2 && prev == 0x15 && before == 0x15 then
      if let some (entry,first) := prior then
        if p < first+256 && targets.accepts entry then
          if let some (dest,jump) := literalAt src (p+1) then
            if src[jump]? == some 0x56 && targets.accepts dest then
              pair := some (entry,first,p,dest)
    if b == 5 && prev == 0x5b then
      if let some (v,jump) := literalAt src (p+1) then
        if src[jump]? == some 0x56 && targets.accepts v && src[v+1]? == some 0x5f &&
            src[v+2]? == some 0x81 && src[v+3]? == some 0x12 then
          signed := some p
    before := prev
    prev := b
    p := p + 1 + pushWidth b
  let (entry,first,rounded,ratio) ← pair
  return ⟨entry,first,rounded,ratio,← signed⟩

def recover {src} (graph : SourceInfo src)
    (frames : SourceInfo src → Std.HashMap Nat (List Nat) → SourceInfo src) :
    Option (Block src 0 []) := do
  let plan ← scan src graph.targets
  let ratios := hints src graph.targets
  guard (!ratios.tests.isEmpty)
  let (_,_,_,_,parents,points) := Context.regions src graph.targets ratios
  let g := frames {
    targets := graph.targets, compiled := graph.compiled, contexts := {},ratios,allowIndirect := true
    excluded := ({} : Std.HashSet Nat).insertMany graph.targets.pcs} parents
  specialize g points [plan.entry,plan.ratio,plan.signedDiv-1] (runAt plan g)

end Decompiler.High.Flow.Routes.Scaled
