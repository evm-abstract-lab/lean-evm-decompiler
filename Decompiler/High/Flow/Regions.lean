import Decompiler.High.Flow.Engine
import Decompiler.High.Flow.MultiEntry

namespace Decompiler.High.Flow.Routes
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

private def choices : List Sites → Sites
  | [] => .returnedWords
  | [s] => s
  | s::ss =>
    let t := choices ss
    ⟨.choice s.tree t.tree,s.count+t.count,s.returns || t.returns,s.breaks || t.breaks,s.grouped+t.grouped⟩

/-- Check the whole family, including entry payments, before using it.
    Every arm incurs work and output cost, also on an exceptional path. -/
def build {src} (graph : SourceInfo src) (g : Group) (budget : Nat) :
    Attempt (Block src 0 []) := do
  let p := some g.port
  let first ← compileAt graph {} p [] 0 [] 0 budget
  unless first.sites.returns do throw {pc := 0,reason := "no route from entry"}
  let mut left := budget-first.sites.weight
  let mut rev : List (Arm src g × Sites) := []
  for r in g.entries do
    if site : Dispatcher.Valid src r.pc .JUMPDEST none then
      let t ← compileAt graph {} p [] (r.pc+1) (parameters r) (2*(g.width+1)) left
      let row := sourceRow src r.pc .JUMPDEST
      let info := {t.sites with tree := .routed row t.sites.tree,count := t.sites.count+1}
      left := left - info.weight
      rev := (⟨r,site,t.region⟩,info)::rev
    else throw {pc := r.pc.toNat,reason := "invalid route label"}
  let checked := rev.reverse
  let arms := checked.map Prod.fst
  if full : arms.map Arm.entry = g.entries then
    let second := choices (checked.map Prod.snd)
    let program := connect ⟨arms,full⟩ first.region
    let all := first.sites.shared second
    return ⟨program,{all with tree := .multiEntry first.sites.tree second.tree,returns := false}⟩
  else throw {pc := 0,reason := "incomplete set of regions"}

end Decompiler.High.Flow.Routes
