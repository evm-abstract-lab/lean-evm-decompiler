import Decompiler.High.Flow.Loop

namespace Decompiler.High.Flow.Loops
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

/-- Compose a value-producing region with a shared successor. An arm can
    still exit the EVM directly. A join which does occur has to agree on
    actual stack words, the world, and the exact high lexical scope. -/
private theorem splice {d : Document} {p q : State → Machine → Prop} {x y}
    (first : Open d (fun a b => p a b ∨ q a b) x y)
    (resolve : ∀ a b, p a b → a.isDone = false ∧ Open d q a b) : Open d q x y := by
  refine ⟨fun a b => Open d (fun u v => p u v ∨ q u v) a b ∨ Open d q a b,?_,.inl first⟩
  rintro a b (left|right)
  · rcases Open.aligned a b left with (⟨n,z,admin,atPort|outside⟩|done)|⟨es,u,v,l,r,continuation⟩
    · have ⟨live,atTail⟩ := resolve a z atPort
      rcases Open.aligned a z atTail with (⟨m,endAt,after,next⟩|done)|⟨es,u,v,l,⟨k,steps⟩,along⟩
      · exact .inl (.inl ⟨m+n,endAt,admin.append after,next⟩)
      · simp_all
      · exact .inr ⟨es,u,v,l,⟨k+n,by simpa only [List.nil_append,Nat.succ_add] using admin.append steps⟩,.inr along⟩
    · exact .inl (.inl ⟨n,z,admin,outside⟩)
    · exact .inl (.inr done)
    · exact .inr ⟨es,u,v,l,r,.inl continuation⟩
  · rcases Open.aligned a b right with halted|⟨es,u,v,l,r,more⟩
    · exact .inl halted
    · exact .inr ⟨es,u,v,l,r,.inr more⟩

private def Joined (src : ByteArray) (h : Port) (env : Locals) (ks : List Kont) (x : State) (y : Machine) : Prop :=
  ∃ s vs, Ready src s ∧ Port.accepts h.fixed vs ∧ x = raw s h.pc vs ∧ y = machine s env ks (.values (yielded vs))

private def joinScope {src outerPort} (h : Port) (d : Document) (env : Locals) (k : Kont) (ks : List Kont)
    (sc : Scope src outerPort d) (active : sc.valid env ks)
    (discard : ∀ s, Ready src s → ∀ result : List Scalar,
      d.step (machine s env (k::ks) (.transfer (some result))) =
        some (machine s env ks (.transfer (some result)),[])) :
    Scope src (some {h with exit := outerPort.bind Port.exit}) d where
  cut x y := Joined src h env (k::ks) x y ∨ sc.cut x y
  values x y atEnd := by
    rcases atEnd with ⟨_,_,_,_,_,rfl⟩|arrived
    · exact ⟨_,rfl⟩
    · exact sc.values x y arrived
  valid := Locally env (k::ks)
  extend added _ _ inside := .extend added inside
  arrive p same s current stack vs ready fixed inside := by
    cases same
    obtain ⟨n,done⟩ := inside.dropValues ready (yielded vs)
    exact Open.boundary ⟨n,_,done,Or.inl ⟨s,vs,ready,fixed,rfl,rfl⟩⟩
  leave pc fixed selected s current stack vs ready accepted inside := by
    apply Open.weaken (fun _ _ => Or.inr)
    apply prepend (ready.raw pc vs).live ((inside.dropTransfer ready (yielded vs)).then (Silent.one (discard s ready _)))
    exact sc.leave pc fixed selected s env ks vs ready accepted active

def join {src h pc slots outerPort} (p : Layout h) (branch : Region src pc slots (some {h with exit := outerPort.bind Port.exit}))
    (tail : Region src h.pc (slotNames p.names h.fixed) outerPort) : Region src pc slots outerPort where
  body := if p.names.isEmpty then .seq branch.body tail.body else .bind false (p.names.map some) branch.body tail.body
  closes := by
    intro d s env ks vs ready read sc scopeOK
    cases empty : p.names.isEmpty with
    | true =>
      let k := Kont.next tail.body::ks
      have enter : d.step (machine s env ks (.eval (.seq branch.body tail.body))) =
          some (machine s env k (.eval branch.body),[]) := liveStep ready rfl
      simp only [if_true]
      apply Open.before (ready.raw pc vs).live enter
      apply splice (branch.closes d s env k vs ready read (joinScope h d env _ ks sc scopeOK (fun _ live _ => liveStep live rfl)) Locally.root)
      rintro x y ⟨atJoin,words,ok,fixed,rfl,rfl⟩
      have names : p.names=[] := List.isEmpty_iff.mp empty
      have noWords : words=[] := List.length_eq_zero_iff.mp (by
        rw [← acceptedLength fixed,← p.shape,names]; rfl)
      subst words
      have continueAt : d.step (machine atJoin env k (.values (yielded []))) =
          some (machine atJoin env ks (.eval tail.body),[]) := liveStep ok rfl
      refine ⟨(ok.raw h.pc []).live,Open.before (ok.raw h.pc []).live continueAt ?_⟩
      exact tail.closes d atJoin env ks [] ok (by rw [names]; cases h.fixed <;> rfl) sc scopeOK
    | false =>
      let k := Kont.bind (p.names.map some) tail.body::ks
      let entry := Expr.bind false (p.names.map some) branch.body tail.body
      have enter : d.step (machine s env ks (.eval entry)) = some (machine s env k (.eval branch.body),[]) := liveStep ready rfl
      simp only [Bool.false_eq_true,if_false]
      apply Open.before (ready.raw pc vs).live enter
      apply splice (branch.closes d s env k vs ready read (joinScope h d env _ ks sc scopeOK (fun _ live _ => liveStep live rfl)) Locally.root)
      rintro x y ⟨atJoin,words,ok,fixed,rfl,rfl⟩
      have size := p.shape.trans (acceptedLength fixed)
      have out : yielded words = words.map Scalar.uint := by
        cases words with
        | nil => have names : p.names=[] := List.length_eq_zero_iff.mp size; simp [names] at empty
        | cons => rfl
      rw [out]
      have scopedEnv : sc.valid (locals p.names words++env) (.pop p.names.length::ks) := by
        simpa only [locals_length size] using sc.extend (locals p.names words) env ks scopeOK
      refine ⟨(ok.raw h.pc words).live,Open.before (ok.raw h.pc words).live (bindWordsStep ok _ _ _ size) ?_⟩
      exact tail.closes d atJoin _ _ words ok (p.read words env fixed) sc scopedEnv

/-- An inner loop with a single outward exit may return its words across an
    enclosing loop as well. Each lexical boundary consumes one real break. -/
def passExit {src pc slots parent dest fixed}
    (target : parent.bind Port.exit = some (dest,fixed))
    (inner : Region src pc slots (some ⟨dest,fixed,none⟩)) : Region src pc slots parent where
  body := .exitLoop inner.body
  closes := by
    intro d s env ks vs ready read sc active
    let transport : Scope src (some ⟨dest,fixed,none⟩) d := {
      cut := sc.cut
      values := sc.values
      valid := Locally env (.leave::ks)
      extend := fun added _ _ localOK => .extend added localOK
      arrive := by
        rintro _ eq source current stack words live accepted localOK
        cases eq
        have exit : d.step (machine source env (.leave::ks) (.values (yielded words))) =
            some (machine source env ks (.transfer (some (yielded words))),[]) := liveStep live rfl
        exact prepend (live.raw dest words).live ((localOK.dropValues live _).then (Silent.one exit))
          (sc.leave dest fixed target source env ks words live accepted active)
      leave := by intro _ _ impossible; contradiction }
    have enter : d.step (machine s env ks (.eval (.exitLoop inner.body))) =
        some (machine s env (.leave::ks) (.eval inner.body),[]) := liveStep ready rfl
    exact Open.before (ready.raw pc vs).live enter (inner.closes d s env _ vs ready read transport Locally.root)

end Decompiler.High.Flow.Loops
