import Decompiler.High.Flow.PrefixTransfer

/-!
Close a finite family of mutually reachable regions in one value loop.
An iteration includes the real destination checkpoint before its body,
so returning immediately to another region still makes positive progress
in the reference program. Arguments of the next region are installed
simultaneously after unwinding the previous lexical scope.
-/
namespace Decompiler.High.Flow.Routes
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured Loops
open Dispatcher (Valid)

variable {src : ByteArray} {g : Group}

/-- All nonterminal arms return unit after installing their outputs.
    The loop owns the single continuation, including for tag-only edges. -/
def Menu.program (m : Menu src g) :=
  Expr.seq (prependFee (.fixed 1) (choose m.arms)) .nextIter

def Menu.control (m : Menu src g) (s : State) (env : Locals) (ks : List Kont) (xs : List UInt256) :=
  machine s (locals g.layout.names xs ++ env) (outerStack g.layout ks) (.runLoop (.repeatBody m.program))

private def Next (m : Menu src g) (d : Document) (env : Locals) (ks : List Kont)
    (x : State) (y : Machine) : Prop :=
  ∃ s r vs spare result, Ready src s ∧ r ∈ g.entries ∧ Port.accepts r.fixed vs ∧
    HoldsCells r.cells s.memory ∧ (spare : List UInt256).length = r.padding ∧ x = raw s r.pc vs ∧
    y.control = .values result ∧ Silent d y (m.control s env ks (incoming r vs spare))

/-- Each arrival is checked at its actual destination. The only
    interrupted evaluations are the lexical pops of the current arm. -/
private def boundary (m : Menu src g) (d : Document) (env base : Locals) (ks stack : List Kont)
    (send : ∀ s, Ready src s → ∀ ws, g.layout.names.length = ws.length →
      Silent d (machine s base stack (.values (yielded ws))) (m.control s env ks ws)) :
    Scope src (some g.port) d where
  cut := Next m d env ks
  values _ _ atEnd := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,control,_⟩ := atEnd
    exact ⟨_,control⟩
  valid := Locally base stack
  extend added _ _ inside _ := .extend added inside
  arrive p same ordinary := by cases same; exact (g.active ordinary).elim
  leave _ impossible := by contradiction
  forward p same r hit s current stack' vs ready accepted cells _ inside := by
    cases same
    have path := (inside.dropValues ready (yielded (r.send vs))).then
      (send s ready (r.send vs) (Group.filled (g := g) hit accepted))
    exact Open.boundary ⟨0,_,.nil _,s,r,vs,List.replicate r.padding 0,_,
      ready,hit,accepted,cells,List.length_replicate,rfl,rfl,path⟩

/-- Retained arguments must have the same value in the nested
    environment as on entry. Only the high, unused part of the bank
    may contain arbitrary spare words. -/
private def returning (m : Menu src g) (w : Window g) (d : Document) (env : Locals)
    (ks : List Kont) (old : List UInt256) (size : g.layout.names.length = old.length) :
    Scope src (some w.port) d where
  cut := Next m d env ks
  values _ _ atEnd := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,control,_⟩ := atEnd
    exact ⟨_,control⟩
  valid current stack := Locally (locals g.layout.names old++env)
    (w.latch::.next .nextIter::.boundary (.repeatBody m.program)::outerStack g.layout ks) current stack ∧
    Stable (floor (some w.port)) (locals g.layout.names old++env) current
  extend added _ _ inside safe := ⟨.extend added inside.1,inside.2.extend added safe⟩
  arrive p same regular := by cases same; exact (w.active regular).elim
  leave _ impossible := by contradiction
  forward p same r hit s current stack vs ready accepted cells kept inside := by
    cases same
    obtain ⟨enough,width,member⟩ := w.covered r hit
    have stable := inside.2 w.port.saved (Port.own w.port)
    rw [stable,w.saved_count] at kept
    rw [w.saved_count]
    rcases old with _|⟨tag,bank⟩
    · rw [Group.length] at size; contradiction
    rw [Group.length,List.length_cons] at size
    have bankSize := Nat.succ.inj size
    rw [w.heldWords tag bank env bankSize] at kept
    let dest := {r with padding := r.padding + (g.width-w.width)}
    let tail := bank.drop w.width
    let zeros := List.replicate r.padding (0 : UInt256)
    let extra := zeros ++ tail
    let next := (r.ordered vs).drop w.keep ++ zeros
    have len : w.width-w.keep = next.length := by
      simp only [next,zeros,Route.ordered,List.length_append,List.length_replicate,
        List.length_drop,List.length_reverse,projected_length accepted]
      omega
    have padSize : extra.length = dest.padding := by
      simp only [extra,zeros,tail,List.length_append,List.length_replicate,List.length_drop,dest,bankSize]
    have link := w.preserveTail (d := d) m.program ready env (outerStack g.layout ks)
      tag r.tag bank next bankSize len
    have eq : r.tag::(bank.take w.keep ++ (next ++ tail)) = incoming dest vs extra := by
      rw [Option.some.inj kept]
      change r.tag::(_ ++ (((r.ordered vs).drop w.keep ++ zeros) ++ tail)) =
        r.tag::(r.ordered vs ++ (zeros ++ tail))
      rw [List.append_assoc,← List.append_assoc,List.take_append_drop]
    have path := (inside.1.dropValues ready (yielded (r.send vs w.keep))).then link
    change Silent _ _ (m.control s env ks (r.tag::(bank.take w.keep ++ (next ++ tail)))) at path
    rw [eq] at path
    exact Open.boundary ⟨0,_,.nil _,s,dest,vs,extra,_,ready,member,accepted,cells,padSize,rfl,rfl,path⟩

private theorem runCode {r : Route} (m : Menu src g) (body : Code src g r)
    (d : Document) (env : Locals) (ks : List Kont) {s : State} {vs old : List UInt256}
    (size : g.layout.names.length = old.length) (live : Ready src s)
    (cells : HoldsCells r.cells s.memory)
    (inputs : arguments (locals g.layout.names old++env) (parameters r) = some vs) :
    Open d (Next m d env ks) (raw s (r.pc+1) vs)
      (machine s (locals g.layout.names old++env)
        (.next .nextIter::.boundary (.repeatBody m.program)::outerStack g.layout ks) (.eval body.body)) := by
  cases body with
  | terminal t =>
    exact Open.weaken (fun _ _ no => False.elim no)
      (t.closes d s _ _ vs live inputs cells (rootScope src d) True.intro)
  | dispatch w t =>
    let sc := returning m w d env ks old size
    let a := locals g.layout.names old++env
    let b := Kont.next .nextIter::.boundary (.repeatBody m.program)::outerStack g.layout ks
    have bind : d.step (machine s a b (.eval (w.wrap t.body))) =
        some (machine s a (w.latch::b) (.eval t.body),[]) := by
      apply liveStep live
      unfold Window.wrap Window.latch
      split <;> rfl
    exact Open.before (live.raw _ _).live bind (t.closes d s a _ vs live inputs cells sc ⟨.root,.refl⟩)

private theorem iteration {s : State} {r : Route} {vs} (m : Menu src g)
    (d : Document) (env : Locals) (ks : List Kont)
    (ready : Ready src s) (mem : r ∈ g.entries) (accepted : Port.accepts r.fixed vs)
    (cells : HoldsCells r.cells s.memory) {spare : List UInt256} (arity : spare.length = r.padding) :
    ∃ es x y, Segment reference (raw s r.pc vs) es x ∧
      Segment (language d) (m.control s env ks (incoming r vs spare)) es y ∧ Open d (Next m d env ks) x y := by
  let layout := g.layout
  let prog := m.program
  let expr := choose m.arms
  let words := incoming r vs spare
  let current := locals layout.names words ++ env
  let outside := outerStack layout ks
  let latch := Kont.next .nextIter::.boundary (.repeatBody prog)::outside
  let lo := raw s r.pc vs
  let size := Group.length_incoming mem accepted arity
  have liveSize : vs.length ≤ 1024 := by
    rw [← acceptedLength accepted]
    exact (g.sizes r mem).2
  have live : Ready src (deduct s 1) := ready.deduct 1
  obtain ⟨body,site,inputs,pick⟩ := m.pick (doc := d) (ks := latch) live mem accepted arity env
  have step := instruction (vs := vs) ready site liveSize
  have enter : d.step (m.control s env ks words) =
      some (machine s current (.boundary (.repeatBody prog)::outside) (.eval prog),[]) :=
    liveStep ready rfl
  have begin : d.step (machine s current (.boundary (.repeatBody prog)::outside) (.eval prog)) =
      some (machine s current latch (.eval (prependFee (.fixed 1) expr)),[]) :=
    liveStep ready rfl
  have paid := firstStep ready (feeStep (d := d) (env := current) (ks := latch) ready 1 expr)
  by_cases affordable : 1 ≤ s.gasAvailable
  · let next := deduct s 1
    have actual : Osaka.next lo = raw next (r.pc+1) vs := by
      apply step.trans
      change runOp .JUMPDEST lo none = _
      unfold runOp; dsimp only
      rw [dite_eq_left (show Gas.baseCost .Osaka .JUMPDEST ≤ lo.gasAvailable from affordable)]; rfl
    have low := lowStep ready actual
    rw [instructionEvents ready site] at low
    change reference.step lo = some (raw next (r.pc+1) vs,[] ++ observeExit (raw next (r.pc+1) vs)) at low
    rw [observeLive (live.raw (r.pc+1) vs)] at low
    rw [ite_eq_left affordable,observeLive live] at paid
    have suffix := runCode m body d env ks size live cells inputs
    have rest := (resumeFirst (d := d) (env := current) (ks := latch) live expr).then pick
    obtain ⟨n,path⟩ := rest
    exact ⟨[],_,_,⟨0,Steps.one low⟩,scopes enter (scopes begin ⟨n,.cons paid path⟩),suffix⟩
  · have failed : Osaka.next lo = fault lo := by
      apply step.trans
      change runOp .JUMPDEST lo none = _
      unfold runOp; dsimp only
      rw [dite_eq_right (show ¬Gas.baseCost .Osaka .JUMPDEST ≤ lo.gasAvailable from affordable)]; rfl
    have low := lowStep ready failed
    rw [instructionEvents ready site] at low
    rw [ite_eq_right affordable] at paid
    exact ⟨_,_,_,⟨0,Steps.one low⟩,scopes enter (scopes begin ⟨0,Steps.one paid⟩),
      Open.done (ready.raw r.pc vs).faultDone ready.faultDone⟩

/-- The prologue returns initial values, then each route returns the next
    batch. Terminal arms and child executions use the same Open relation. -/
def connect {pc slots} (m : Menu src g) (init : Region src pc slots (some g.port)) :
    Region src pc slots none where
  body := .bind true (g.layout.names.map some) init.body (.loop [] m.program)
  closes := by
    intro d s env ks vs ready vals sc _
    let loop := Expr.loop [] m.program
    let k := Kont.bind (g.layout.names.map some) loop
    have setup (t : State) (ok : Ready src t) (ws : List UInt256)
        (size : g.layout.names.length = ws.length) :
        Silent d (machine t env (k::ks) (.values (yielded ws))) (m.control t env ks ws) := by
      have nonempty : g.layout.names.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]; intro bad
        have impossible := g.length; rw [bad] at impossible; contradiction
      have emit : yielded ws = ws.map Scalar.uint := by
        cases ws with
        | nil => rw [Group.length] at size; contradiction
        | cons => rfl
      have step := bindWordsStep (d := d) (env := env) (ks := ks) ok g.layout.names ws loop size
      rw [emit]
      apply (Silent.one step).then
      apply Silent.one
      rw [Menu.control,outerStack,nonempty]
      exact liveStep ok rfl
    let first := boundary m d env env ks (k::ks) setup
    have enter : d.step (machine s env ks (.eval (.bind true (g.layout.names.map some) init.body loop))) =
        some (machine s env (k::ks) (.eval init.body),[]) := liveStep ready rfl
    apply Open.before (ready.raw pc vs).live enter
    apply Open.ofClosed
    refine ⟨Open d (Next m d env ks),Open.discharge ?_,init.closes d s env _ vs ready vals first .root⟩
    rintro _ _ ⟨t,r,ws,rest,_,ok,hit,accepted,cells,size,rfl,_,path⟩
    obtain ⟨es,x,y,low,high,rest⟩ := iteration m d env ks ok hit accepted cells size
    exact ⟨es,x,y,low,path.finish high,rest⟩

end Decompiler.High.Flow.Routes
