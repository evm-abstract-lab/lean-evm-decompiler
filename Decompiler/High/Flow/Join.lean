import Decompiler.High.Flow.Loop

namespace Decompiler.High.Flow.Loops
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

/-- Compose a value-producing region with a shared successor. An arm can
    still exit the EVM directly. A join which does occur has to agree on
    actual stack words, the world, and the exact high lexical scope. -/
private theorem splice {d p q x y} (first : Open d p x y)
    (resolve : ∀ a b, p a b → a.isDone = false ∧ Open d q a b) : Open d q x y := by
  refine ⟨fun a b => Open d p a b ∨ Open d q a b,?_,.inl first⟩
  rintro a b (left|right)
  · rcases Open.aligned a b left with (⟨n,z,admin,atPort⟩|done)|⟨es,u,v,l,r,continuation⟩
    · have ⟨live,atTail⟩ := resolve a z atPort
      rcases Open.aligned a z atTail with (⟨m,endAt,after,next⟩|done)|⟨es,u,v,l,⟨k,steps⟩,along⟩
      · exact .inl (.inl ⟨m+n,endAt,admin.append after,next⟩)
      · simp_all
      · exact .inr ⟨es,u,v,l,⟨k+n,by simpa only [List.nil_append,Nat.succ_add] using admin.append steps⟩,.inr along⟩
    · exact .inl (.inr done)
    · exact .inr ⟨es,u,v,l,r,.inl continuation⟩
  · rcases Open.aligned a b right with halted|⟨es,u,v,l,r,more⟩
    · exact .inl halted
    · exact .inr ⟨es,u,v,l,r,.inr more⟩

private def Joined (src : ByteArray) (h : Port) (env : Locals) (ks : List Kont) (x : State) (y : Machine) : Prop :=
  ∃ s vs, Ready src s ∧ Port.accepts h.fixed vs ∧ x = raw s h.pc vs ∧ y = machine s env ks (.values (yielded vs))

private def joinScope (src : ByteArray) (h : Port) (d : Document) (env : Locals) (ks : List Kont) :
    Scope src (some h) d where
  cut := Joined src h env ks
  valid := Locally env ks
  extend added _ _ inside := .extend added inside
  back p same s current stack args vs ready read fixed inside := by
    cases same
    obtain ⟨n,done⟩ := yieldWords ready inside args vs read
    exact Open.boundary ⟨n,_,done,s,vs,ready,fixed,rfl,rfl⟩

def join {src h pc slots outerPort} (p : Layout h) (branch : Region src pc slots (some h))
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
      apply splice (branch.closes d s env k vs ready read (joinScope src h d env k) Locally.root)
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
      apply splice (branch.closes d s env k vs ready read (joinScope src h d env k) Locally.root)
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

end Decompiler.High.Flow.Loops
