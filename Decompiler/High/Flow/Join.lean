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
  ∃ s vs kept, Ready src s ∧ Port.accepts h.fixed vs ∧ arguments env h.saved.args = some kept ∧
    x = raw s h.pc (vs++kept) ∧ y = machine s env ks (.values (yielded (Route.project h.fixed vs)))

private def joinScope {src outerPort} (h : Port) (d : Document) (env : Locals) (k : Kont) (ks : List Kont)
    (sc : Scope src outerPort d) (active : sc.valid env ks)
    (discard : ∀ s, Ready src s → ∀ result : List Scalar,
      d.step (machine s env (k::ks) (.transfer (some result))) =
        some (machine s env ks (.transfer (some result)),[])) :
    Scope src (some {h with exit := outerPort.bind Port.exit,routes := [],index := {}}) d where
  cut x y := Joined src h env (k::ks) x y ∨ sc.cut x y
  values x y atEnd := by
    rcases atEnd with ⟨_,_,_,_,_,_,_,rfl⟩|arrived
    · exact ⟨_,rfl⟩
    · exact sc.values x y arrived
  valid current stack := Locally env (k::ks) current stack ∧
    Stable (floor (some {h with exit := outerPort.bind Port.exit,routes := [],index := {}})) env current
  extend added _ _ inside safe := ⟨.extend added inside.1,inside.2.extend added safe⟩
  forward p same := by cases same; intro r mem; contradiction
  arrive p same _ s current stack vs kept ready fixed saved inside := by
    cases same
    obtain ⟨n,done⟩ := inside.1.dropValues ready (yielded (Route.project h.fixed vs))
    have unchanged := inside.2 h.saved (Port.own {h with exit := outerPort.bind Port.exit,routes := [],index := {}})
    exact Open.boundary ⟨n,_,done,Or.inl ⟨s,vs,kept,ready,fixed,unchanged.symm.trans saved,rfl,rfl⟩⟩
  leave dest selected s current stack vs kept ready accepted saved inside := by
    have same := inside.2 dest.saved (Port.outside (h := {h with exit := outerPort.bind Port.exit,routes := [],index := {}}) selected)
    apply Open.weaken (fun _ _ => Or.inr)
    apply prepend (ready.raw dest.pc (vs++kept)).live
      ((inside.1.dropTransfer ready (yielded (Route.project dest.fixed vs))).then (Silent.one (discard s ready _)))
    exact sc.leave dest selected s env ks vs kept ready accepted (same.symm.trans saved) active

/-- Only words that can change cross the branch as values. The lexical
    suffix is read in the restored environment, after binding the results. -/
def join {src h pc slots outerPort} (p : Layout h)
    (safe : floor outerPort ≤ p.start) (preserves : h.saved.limit ≤ p.start)
    (branch : Region src pc slots (some {h with exit := outerPort.bind Port.exit,routes := [],index := {}}))
    (tail : Region src h.pc (slotNames p.names h.fixed ++ h.saved.args) outerPort) : Region src pc slots outerPort where
  body := if p.names.isEmpty then .seq branch.body tail.body else .bind false (p.names.map some) branch.body tail.body
  closes := by
    intro d s env ks vs ready read sc scopeOK
    cases empty : p.names.isEmpty with
    | true =>
      let k := Kont.next tail.body::ks
      have enter : d.step (machine s env ks (.eval (.seq branch.body tail.body))) =
          some (machine s env k (.eval branch.body),[]) := liveStep ready rfl
      simp only [ite_true]
      apply Open.before (ready.raw pc vs).live enter
      apply splice (branch.closes d s env k vs ready read (joinScope h d env _ ks sc scopeOK (fun _ live _ => liveStep live rfl)) ⟨.root,.refl⟩)
      rintro x y ⟨atJoin,words,kept,ok,fixed,saved,rfl,rfl⟩
      have names : p.names=[] := List.isEmpty_iff.mp empty
      have continueAt : d.step (machine atJoin env k (.values (yielded (Route.project h.fixed words)))) =
          some (machine atJoin env ks (.eval tail.body),[]) := liveStep ok rfl
      have seen := p.read words env fixed
      simp only [names,locals,List.zip_nil_left,List.nil_append] at seen
      have alive := (ok.raw h.pc (words++kept)).live
      refine ⟨alive,Open.before alive continueAt ?_⟩
      exact tail.closes d atJoin env ks (words++kept) ok
        (by rw [arguments_append,names,seen,saved]; rfl) sc scopeOK
    | false =>
      let k := Kont.bind (p.names.map some) tail.body::ks
      let entry := Expr.bind false (p.names.map some) branch.body tail.body
      have enter : d.step (machine s env ks (.eval entry)) = some (machine s env k (.eval branch.body),[]) := liveStep ready rfl
      simp only [Bool.false_eq_true,ite_false]
      apply Open.before (ready.raw pc vs).live enter
      apply splice (branch.closes d s env k vs ready read (joinScope h d env _ ks sc scopeOK (fun _ live _ => liveStep live rfl)) ⟨.root,.refl⟩)
      rintro x y ⟨atJoin,words,kept,ok,fixed,saved,rfl,rfl⟩
      let sent := Route.project h.fixed words
      have size : p.names.length = sent.length := p.size fixed
      have out : yielded (Route.project h.fixed words) = sent.map Scalar.uint := by
        change yielded sent = _
        cases eq : sent with
        | nil => rw [eq] at size; have names : p.names=[] := List.length_eq_zero_iff.mp size; simp [names] at empty
        | cons => rfl
      rw [out]
      have newNames : ∀ n ∈ (locals p.names sent).map Prod.fst, p.start ≤ n := by
        rw [keys size]
        exact p.newer
      have scopedEnv : sc.valid (locals p.names sent++env) (.pop p.names.length::ks) := by
        simpa only [locals_length size] using sc.extend (locals p.names sent) env ks scopeOK
          (fun n mem => Nat.le_trans safe (newNames n mem))
      have same := saved_extend (env := env) h.saved (locals p.names sent)
        (fun n mem => Nat.le_trans preserves (newNames n mem))
      have live := (ok.raw h.pc (words++kept)).live
      refine ⟨live,Open.before live (bindWordsStep ok _ _ _ size) ?_⟩
      exact tail.closes d atJoin _ _ (words++kept) ok
        (by rw [arguments_append,p.read words env fixed,same,saved]; rfl) sc scopedEnv

/-- An inner loop with a single outward exit may return its words across an
    enclosing loop as well. Each lexical boundary consumes one real break. -/
def passExit {src pc slots parent dest}
    (target : parent.bind Port.exit = some dest)
    (inner : Region src pc slots (some ⟨dest,none,[],{}⟩)) : Region src pc slots parent where
  body := .exitLoop inner.body
  closes := by
    intro d s env ks vs ready read sc active
    let transport : Scope src (some ⟨dest,none,[],{}⟩) d := {
      cut := sc.cut
      values := sc.values
      valid := fun current stack => Locally env (.leave::ks) current stack ∧
        Stable (floor (some ⟨dest,none,[],{}⟩)) env current
      extend := fun added _ _ inside safe => ⟨.extend added inside.1,inside.2.extend added safe⟩
      forward := by intro p eq; cases eq; intro r mem; contradiction
      arrive := by
        rintro _ eq _ source current stack words kept live accepted saved inside
        cases eq
        have same := inside.2 dest.saved (Port.own ⟨dest,none,[],{}⟩)
        have exit : d.step (machine source env (.leave::ks) (.values (yielded (Route.project dest.fixed words)))) =
            some (machine source env ks (.transfer (some (yielded (Route.project dest.fixed words)))),[]) := liveStep live rfl
        exact prepend (live.raw dest.pc (words++kept)).live ((inside.1.dropValues live _).then (Silent.one exit))
          (sc.leave dest target source env ks words kept live accepted (same.symm.trans saved) active)
      leave := by intro _ impossible; contradiction }
    have enter : d.step (machine s env ks (.eval (.exitLoop inner.body))) =
        some (machine s env (.leave::ks) (.eval inner.body),[]) := liveStep ready rfl
    exact Open.before (ready.raw pc vs).live enter (inner.closes d s env _ vs ready read transport ⟨.root,.refl⟩)

end Decompiler.High.Flow.Loops
