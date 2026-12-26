import Decompiler.High.Flow.Routes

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

def Menu.program (m : Menu src g) := outerBody g.layout (choose m.arms)

def Menu.control (m : Menu src g) (s : State) (env : Locals) (ks : List Kont) (xs : List UInt256) :=
  machine s (locals g.layout.names xs ++ env) (outerStack g.layout ks) (.runLoop (.repeatBody m.program))

private def Next (m : Menu src g) (d : Document) (env : Locals) (ks : List Kont)
    (x : State) (y : Machine) : Prop :=
  ∃ s r vs, Ready src s ∧ r ∈ g.entries ∧ Port.accepts r.fixed vs ∧
    x = raw s r.pc vs ∧ y.control = .values (yielded (r.send vs)) ∧
    Silent d y (m.control s env ks (r.send vs))

/-- Each arrival is checked at its actual destination. The only
    interrupted evaluations are the lexical pops of the current arm. -/
private def boundary (m : Menu src g) (d : Document) (env base : Locals) (ks stack : List Kont)
    (send : ∀ s, Ready src s → ∀ ws, g.layout.names.length = ws.length →
      Silent d (machine s base stack (.values (yielded ws))) (m.control s env ks ws)) :
    Scope src (some g.port) d where
  cut := Next m d env ks
  values _ _ atEnd := by
    obtain ⟨_,_,_,_,_,_,_,control,_⟩ := atEnd
    exact ⟨_,control⟩
  valid := Locally base stack
  extend added _ _ inside _ := .extend added inside
  arrive p same ordinary := by cases same; exact (g.active ordinary).elim
  leave _ impossible := by contradiction
  forward p same r hit s current stack' vs ready accepted inside := by
    cases same
    have path := (inside.dropValues ready (yielded (r.send vs))).then
      (send s ready (r.send vs) (Group.filled (g := g) hit accepted))
    exact Open.boundary ⟨0,_,.nil _,s,r,vs,ready,hit,accepted,rfl,rfl,path⟩

private theorem iteration {s : State} {r : Route} {vs} (m : Menu src g)
    (d : Document) (env : Locals) (ks : List Kont)
    (ready : Ready src s) (mem : r ∈ g.entries) (accepted : Port.accepts r.fixed vs) :
    ∃ es x y, Segment reference (raw s r.pc vs) es x ∧
      Segment (language d) (m.control s env ks (r.send vs)) es y ∧ Open d (Next m d env ks) x y := by
  let layout := g.layout
  let prog := m.program
  let expr := choose m.arms
  let words := r.send vs
  let current := locals layout.names words ++ env
  let outside := outerStack layout ks
  let latch := latchStack layout expr ks
  let lo := raw s r.pc vs
  let size := Group.filled mem accepted
  have liveSize : vs.length ≤ 1024 := by
    rw [← acceptedLength accepted]
    exact (g.sizes r mem).2
  have live : Ready src (deduct s 1) := ready.deduct 1
  obtain ⟨body,site,inputs,pick⟩ := m.pick (doc := d) (ks := latch) live mem accepted env
  have step := instruction (vs := vs) ready site liveSize
  have enter : d.step (m.control s env ks words) =
      some (machine s current (.boundary (.repeatBody prog)::outside) (.eval prog),[]) :=
    liveStep ready rfl
  have bind : d.step (machine s current (.boundary (.repeatBody prog)::outside) (.eval prog)) =
      some (machine s current latch (.eval (prependFee (.fixed 1) expr)),[]) := by
    apply liveStep ready
    cases empty : layout.names.isEmpty <;>
      simp only [prog,Menu.program,layout,outerBody,latch,latchStack,outside,expr] at empty ⊢ <;>
      rw [empty] <;> rfl
  have paid := firstStep ready (feeStep (d := d) (env := current) (ks := latch) ready 1 expr)
  by_cases affordable : 1 ≤ s.gasAvailable
  · let next := deduct s 1
    have actual : Osaka.next lo = raw next (r.pc+1) vs := by
      apply step.trans
      change runOp .JUMPDEST lo none = _
      unfold runOp; dsimp only
      rw [dif_pos (show Gas.baseCost .Osaka .JUMPDEST ≤ lo.gasAvailable from affordable)]; rfl
    have low := lowStep ready actual
    rw [instructionEvents ready site] at low
    change reference.step lo = some (raw next (r.pc+1) vs,[] ++ observeExit (raw next (r.pc+1) vs)) at low
    rw [observeLive (live.raw (r.pc+1) vs)] at low
    rw [if_pos affordable,observeLive live] at paid
    let sc := boundary m d env current ks latch (fun _ ok new len =>
      restart layout expr ok env ks words new size len)
    have suffix := body.closes d next current latch vs live inputs sc .root
    have rest := (resumeFirst (d := d) (env := current) (ks := latch) live expr).then pick
    obtain ⟨n,path⟩ := rest
    exact ⟨[],_,_,⟨0,Steps.one low⟩,scopes enter (scopes bind ⟨n,.cons paid path⟩),suffix⟩
  · have failed : Osaka.next lo = fault lo := by
      apply step.trans
      change runOp .JUMPDEST lo none = _
      unfold runOp; dsimp only
      rw [dif_neg (show ¬Gas.baseCost .Osaka .JUMPDEST ≤ lo.gasAvailable from affordable)]; rfl
    have low := lowStep ready failed
    rw [instructionEvents ready site] at low
    rw [if_neg affordable] at paid
    exact ⟨_,_,_,⟨0,Steps.one low⟩,scopes enter (scopes bind ⟨0,Steps.one paid⟩),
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
    rintro _ _ ⟨t,r,ws,ok,hit,accepted,rfl,_,path⟩
    obtain ⟨es,x,y,low,high,rest⟩ := iteration m d env ks ok hit accepted
    exact ⟨es,x,y,low,path.finish high,rest⟩

end Decompiler.High.Flow.Routes
