import Decompiler.High.Flow.Suffix
import Decompiler.High.Flow.ReturnPlan

/-!
Recover a finite family of internal returns without taking a Cartesian
product of unrelated callers. One menu tag denotes one physical label at
one height. Its different stack constraints must yield the same program
and source locations; the tag alone is never evidence for a jump.
-/
namespace Decompiler.High.Flow.Routes.SharedReturns
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open ReturnPlan (Plan)

deriving instance BEq for Immutable.Site
deriving instance BEq for Packed.Site

/-- The slot refinements on a forward are used in discovery only. The
    public jump is identified by its destination, tag and expression path.
    Require agreement on every row, instruction role and tree edge. -/
private def sameOrigins : SiteTree → SiteTree → Bool
  | .implicitStop, .implicitStop | .returnedWords, .returnedWords | .leftLoop, .leftLoop => true
  | .forwarded p t _, .forwarded q u _ => p == q && t == u
  | .outerExit a, .outerExit b => sameOrigins a b
  | .shared a b, .shared c d | .choice a b, .choice c d | .multiEntry a b, .multiEntry c d =>
    sameOrigins a c && sameOrigins b d
  | .routed r t k a, .routed s u l b => r == s && t == u && k == l && sameOrigins a b
  | .loop m r a, .loop n s b | .action m r a, .action n s b =>
    m == n && r == s && sameOrigins a b
  | .wordResult a b c d, .wordResult e f g h => a == e && b == f && c == g && d == h
  | .immutable xs, .immutable ys => xs == ys
  | .packed xs a, .packed ys b => xs == ys && sameOrigins a b
  | .terminal r, .terminal s => r == s
  | .wire x r m a, .wire y s n b => x == y && r == s && m == n && sameOrigins a b
  | .badIf r a, .badIf s b | .bind r a, .bind s b | .buffer r a, .buffer s b
  | .calculate r a, .calculate s b | .firstInput r a, .firstInput s b => r == s && sameOrigins a b
  | .decoded xs r a, .decoded ys s b => xs == ys && r == s && sameOrigins a b
  | .branch xs r a b, .branch ys s c d => xs == ys && r == s && sameOrigins a c && sameOrigins b d
  | _, _ => false

private def group? (p : Plan) : Option Group :=
  let width := p.height
  let rs : List Route := p.shapes.map (fun r => {r with padding := width - Route.arity r.fixed})
  if valid : rs ≠ [] ∧
      (∀ r ∈ rs, Route.arity r.fixed + r.padding = width ∧ r.fixed.length ≤ 1024) then
    some ⟨width,rs,valid.1,valid.2⟩
  else none

/-- Build the destination lookup once per emitted branch. All callers
    at that label still supply their own arguments to compileAt. -/
private structure Cached (g : Group) where
  window : Window g
  port : Port
  exactPort : port = window.port

private def cached {g} (w : Window g) : Cached g := ⟨w,w.port,rfl⟩

private def checkCode {src} (memo : Std.HashMap Nat (Series.Entry src)) (graph : SourceInfo src) (g : Group) (r : Route)
    (w : Option (Cached g)) (left : Nat) (cache : List (Suffix.Entry src)) (share : Bool) :
    Attempt (Code src g r × Sites × List (Suffix.Entry src)) := do
  let fresh := 2*(g.width+1)
  match w with
  | some window =>
    let (t,updated) ← if share then
        Suffix.compile graph cache window.port (r.pc+1) (parameters r) fresh left
      else if memo.isEmpty then do
        pure (← compileAt graph {} (some window.port) [] (r.pc+1) (parameters r) fresh left,cache)
      else do
        pure (← Series.compile graph memo window.port (r.pc+1) (parameters r) fresh left,cache)
    unless t.sites.returns do throw {pc := r.pc.toNat, reason := "no visible successor"}
    let info := {t.sites with tree := .shared t.sites.tree .returnedWords}
    return (.dispatch window.window (window.exactPort ▸ t.region.frame _),info,updated)
  | none =>
    let t ← compileAt graph {} none [] (r.pc+1) (parameters r) fresh left
    return (.terminal (t.region.frame _),t.sites,cache)

/-- Retain the original expression once, plus a proposition for each
    separately checked calling context. Duplicate ASTs can be released. -/
private structure Checked (src : ByteArray) (g : Group) where
  entry : Route
  expr : Expr
  correct : ∃ code : Code src g entry, expr = code.body

private def check {src} (graph : SourceInfo src) (g : Group) (p : Plan) (budget : Nat)
    (series : Option BranchSeries.Hint) : Attempt (Block src 0 []) := do
  let memo ← match series with
    | none => pure {}
    | some hint => Series.prepare hint.start hint.finish graph g budget
  let first ← compileAt graph {} (some g.port) [] 0 [] 0 budget
  unless first.sites.returns do throw {pc := 0,reason := "no entry"}
  let mut left := budget-first.sites.weight
  let index := g.entries.attach.foldl (fun m r => m.alter r.val.tag.toNat
    fun prior => some (r::prior.getD [])) ({} : Std.HashMap Nat (List {r : Route // r ∈ g.entries}))
  let mut rev : List (Arm src g × Sites) := []
  let mut evidence : List (Checked src g) := []
  let mut cache := []
  let mut share := false
  let mut window : Option (Cached g) := none
  let mut limit := left
  for r in g.entries do
    let tag := r.tag.toNat
    let same := evidence.head?.any (·.entry.tag == r.tag)
    unless same do
      -- The same tag fixes the physical address, register bank and
      -- instruction allowance. Drop the cache before changing any of them.
      cache := []
      share := !graph.exits.isEmpty && (index.getD tag []).length ≥ 3
      let (k,dests) := p.edges.getD tag (0,[])
      let neighbors := dests.flatMap (fun t => index.getD t [])
      window := (Window.select neighbors k).map cached
      limit := left
    let (code,sites,updated) ← checkCode memo graph g r window limit cache share
    cache := updated
    let body := code.body
    if same then
      let some prev := evidence.head? | throw {pc := r.pc.toNat,reason := "no checked body"}
      let some (_,{tree := .routed _ _ _ tree,..}) := rev.head? |
        throw {pc := r.pc.toNat,reason := "no checked origin"}
      unless sameOrigins tree sites.tree do throw {pc := r.pc.toNat,reason := "different origins"}
      if eq : prev.expr = body then
        evidence := ⟨r,prev.expr,code,eq⟩::evidence
      else throw {pc := r.pc.toNat,reason := "different return code"}
    else if site : Dispatcher.Valid src r.pc .JUMPDEST none then
      let row := sourceRow src r.pc .JUMPDEST
      let kept := match code with | .dispatch win _ => some win.keep | .terminal _ => none
      let info := {sites with
        tree := .routed row tag kept sites.tree
        count := sites.count+1}
      -- Account for the tag test and tuple machinery as well as the
      -- instruction occurrences. Each witness spends real search work.
      let cost := info.weight + 16
      if cost > left then throw {pc := r.pc.toNat, reason := "return menu size limit"}
      left := left-cost
      evidence := ⟨r,body,code,rfl⟩::evidence
      rev := (⟨r,site,code⟩,info)::rev
    else throw {pc := r.pc.toNat,reason := "invalid route label"}
  let some tree := menu? (fun pair => pair.1.entry.tag) rev |
    throw {pc := 0,reason := "no reachable interface"}
  let arms := tree.map Prod.fst
  let checked := evidence.reverse
  if keys : checked.map Checked.entry = g.entries then
    if all : ∀ a ∈ checked,
        let selected := arms.pick a.entry.tag
        entryShape selected.entry = entryShape a.entry ∧ selected.body.body = a.expr then
      let menu : Menu src g := ⟨arms,by
        intro r mem
        rw [← keys] at mem
        obtain ⟨a,seen,eq⟩ := List.mem_map.mp mem
        subst r
        obtain ⟨code,valid⟩ := a.correct
        have agree := all a seen
        exact ⟨agree.1,code,agree.2.trans valid⟩⟩
      let second := origins Prod.snd tree
      let program := connect menu first.region
      let both := first.sites.shared second
      return ⟨program,{both with tree := .multiEntry first.sites.tree second.tree,returns := false}⟩
    else throw {pc := 0,reason := "coverage mismatch"}
  else throw {pc := 0,reason := "bad keys"}

/-- Keep the independent return search within the existing recovery
    envelope. Local joins are omitted so each boundary is checked against
    the menu. A failed check leaves the original diagnosis available. -/
private def attempt {src} (graph : SourceInfo src) (plan : Plan) (budget : Nat) : Attempt (Block src 0 []) := do
  let some g := group? plan | throw {pc := 0,reason := "invalid return menu"}
  let input : SourceInfo src := {
    targets := graph.targets, compiled := graph.compiled, contexts := {},
    allowIndirect := true, sharedReturns := plan.calls, uniformReturns := plan.uniform}
  check input g plan budget none

def recover {src} (graph : SourceInfo src) (points : Context.Points) : Option (Block src 0 []) := do
  guard (points.within 96)
  let plan ← ReturnPlan.propose src graph.targets
  let .ok block _ := attempt graph plan 131072 786432 | none
  return block

/-- Last chance for a large, finite family. Do not spend the extra
    budget on an observed growing stack. Even with the larger set of
    proposed cuts, every interface is checked by the same builder. -/
def extended {src} (graph : SourceInfo src) (points : Context.Points)
    (budget work : Nat) : Option (Except (ReturnPlan.Saturation src) (Block src 0 [])) := do
  guard (budget > 131072 && points.within 128)
  match ← ReturnPlan.extended src graph.targets with
  | .error count => return .error count
  | .ok plan =>
    let .ok block _ := attempt graph plan budget work | none
    return .ok block

/-- A signed normalization can return through a long run of balanced
    arithmetic branches. Keep their local joins separate from the
    outer return menu. Check all callers under the same extended limits. -/
def series {src} (graph : SourceInfo src) (points : Context.Points)
    (budget work : Nat) : Option (Block src 0 []) := do
  guard (budget > 131072 && points.within 128)
  let hint ← BranchSeries.recognize src graph.targets
  let (plan,contexts) ← ReturnPlan.proposeSeries src graph.targets hint
  let g ← group? plan
  let joins := hint.spans.foldl (fun (s : Std.HashSet Nat) a => s.insert a.2.1) {}
  let input : SourceInfo src := {
    targets := graph.targets,compiled := graph.compiled,contexts,allowIndirect := true
    sharedReturns := plan.calls,uniformReturns := true
    excluded := ({} : Std.HashSet Nat).insertMany (graph.targets.pcs.filter (!joins.contains ·))}
  let .ok block _ := check input g plan budget (some hint) work | none
  return block

/-- Try a smaller set of call contexts only after all other recovery
    attempts have failed on a saturated graph. Reuse the extended
    builder and the same limits for work and output. -/
def helpers {src} (graph : SourceInfo src) (count : ReturnPlan.Saturation src)
    (budget work : Nat) : Option (Block src 0 []) := do
  guard (graph.targets.index.size ≤ 4096)
  if let some plan := ReturnPlan.proposeHelpers src graph.targets count then
    let .ok block _ := attempt graph plan budget work | none
    return block
  let (plan,exits) ← ReturnPlan.proposeLoops src graph.targets count
  let g ← group? plan
  let input : SourceInfo src := {
    targets := graph.targets,compiled := graph.compiled,contexts := {},exits,
    allowIndirect := true,sharedReturns := plan.calls,uniformReturns := plan.uniform}
  let .ok block _ := check input g plan budget none work | none
  return block

/-- Retain the same reciprocal tests in the proposal and in compileAt.
    Each passing guard, arithmetic range and forwarded stack is proved
    by the original region builder under the usual extended limits. -/
def reentry {src} (graph : SourceInfo src) (points : Context.Points) (budget work : Nat) :
    Option (Block src 0 []) := do
  guard (!graph.ratios.tests.isEmpty && budget > 131072 && points.within 128 &&
    graph.targets.index.size ≤ 4096)
  let plan ← ReturnPlan.proposeReentry src graph.targets graph.ratios
  let g ← group? plan
  let input : SourceInfo src := {
    targets := graph.targets, compiled := graph.compiled, contexts := {}, ratios := graph.ratios
    allowIndirect := true, sharedReturns := plan.calls, uniformReturns := plan.uniform
    excluded := ({} : Std.HashSet Nat).insertMany graph.targets.pcs}
  let .ok block _ := check input g plan budget none work | none
  return block

end Decompiler.High.Flow.Routes.SharedReturns
