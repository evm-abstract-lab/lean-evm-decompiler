import Decompiler.High.Outline.ImageChainOutput
import Decompiler.High.Outline.ImageChainRun

namespace Decompiler.High.Outline.ImageChain
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open private Decompiler.High.Outline.start from Decompiler.High.Outline.Verified

variable {p : Site} {ns : List Nat} {q : Scope} {x y z front : Locals} {d d' : Document}
  {a b : List Kont} {u v : Expr} {m : ByteArray} {s : State}

private def kept (p : Site) (f g : Scalar) : Locals := [(p.a,f),(p.b,g)]

private def saved (n : Nat) (drop : Bool) (f g : Scalar) (m : ByteArray) : Locals :=
  let last := [(n+1,g),(n+2,contents m)]
  if drop then last else (n,f)::last

private theorem seeded (p : Site) (n : Nat) (drop : Bool) (safe : drop = true → p.a ≠ p.b)
    (f g : Scalar) (m : ByteArray) :
    Matches (seed p n drop) (kept p f g ++ x) (saved n drop f g m ++ z) m where
  buffer := by
    intro _
    cases drop <;> simp [seed,saved,List.lookup,beq_eq_false_iff_ne.mpr (by omega : n+2 ≠ n),
      beq_eq_false_iff_ne.mpr (by omega : n+2 ≠ n+1)]
  bound := by simp [seed]
  lookup := by
    intro i j hit
    cases drop
    · simp only [seed,Bool.false_eq_true,ite_false,List.lookup] at hit
      by_cases first : i = p.a
      · subst i
        simp at hit
        subst j
        exact ⟨by simp [seed],f,by simp [kept],by simp [saved]⟩
      · rw [beq_eq_false_iff_ne.mpr first] at hit
        by_cases second : i = p.b
        · subst i
          simp at hit
          subst j
          exact ⟨by simp [seed],g,
            by simp [kept,List.lookup,beq_eq_false_iff_ne.mpr first],
            by simp [saved,List.lookup,beq_eq_false_iff_ne.mpr (Nat.succ_ne_self n)]⟩
        · rw [beq_eq_false_iff_ne.mpr second] at hit; contradiction
    · simp only [seed,ite_true,List.lookup] at hit
      by_cases second : i = p.b
      · subst i
        simp at hit
        subst j
        exact ⟨by simp [seed],g,by simp [kept,List.lookup,beq_eq_false_iff_ne.mpr (safe rfl).symm],
          by simp [saved]⟩
      · rw [beq_eq_false_iff_ne.mpr second] at hit; contradiction

private def after (c : Compiled p ns) (r : Results q p c.join.tail.finalNames)
    (y : Locals) (v : Expr) (b : List Kont) :=
  List.replicate c.head.lines.length (Kont.pop 1) ++ .restore y::r.cont v::b

private theorem install (live : s.isDone = false) (n : Nat) (drop : Bool)
    (f g : Scalar) (m : ByteArray) :
    d.step (machine s z (.bind (slots n drop) u::b) (.values [f,g,contents m])) =
      some (machine s (saved n drop f g m ++ z) (.pop (count drop)::b) (.eval u),[]) := by
  rw [step_live live]
  cases drop <;> rfl

private theorem deliver (c : Compiled p ns) (r : Results q p c.join.tail.finalNames)
    (live : s.isDone = false) (pre : Extension q (p.outer q) front []) (f g : Scalar) :
    Pair d d' (Resume q r.next x y a b u v)
      (machine (withMemory s m) (front++x)
        (.bind p.slots (block p.tail u)::popMany front a) (.values [f,g]))
      (machine s z (.bind (slots c.base c.join.drop) (c.suffix r.ids)::after c r y v b)
        (.values [f,g,contents m])) := by
  let n := c.base
  let src := kept p f g
  let dst := saved n c.join.drop f g m
  have first : d.step (machine (withMemory s m) (front++x)
        (.bind p.slots (block p.tail u)::popMany front a) (.values [f,g])) =
      some (machine (withMemory s m) (src++(front++x))
        (.pop src.length::popMany front a) (.eval (block p.tail u)),[]) := by
    rw [step_live (show (withMemory s m).isDone = false from live)]; rfl
  have second : d'.step (machine s z (.bind (slots n c.join.drop) (c.suffix r.ids)::after c r y v b)
        (.values [f,g,contents m])) =
      some (machine s (dst++z) (.pop (count c.join.drop)::after c r y v b) (.eval (c.suffix r.ids)),[]) := by
    exact install live n c.join.drop f g m
  apply before (.one first) (.one second)
  have mid : Extension (p.outer q) (p.inner q) src [] :=
    restored (Scope.tracks_table r.active) rfl rfl (by simp) (by simp) (by simp)
  refine c.join.tail.lowered.run (u := u)
    (v := yieldValues (r.ids ++ [c.join.tail.finalNames.current])) live (seeded p n c.join.drop c.join.safe f g m) false (by simp) ?_
  intro _ ready _ _ _ _ bound _ matched
  exact r.finish c ready pre mid bound matched

private theorem stage (c : Compiled p ns) (r : Results q p c.join.tail.finalNames)
    (live : s.isDone = false) (bound : front.map Prod.fst = boundNames p.pre)
    (matched : Matches c.head.finalNames (front++x) z m) :
    Pair d d' (Resume q r.next x y a b u v)
      (machine (withMemory s m) (front++x) (popMany front a) (.eval (p.middle u)))
      (machine s z (after c r y v b) (.eval (.bind false (slots c.base c.join.drop)
        c.decision (c.suffix r.ids)))) := by
  have pre : Extension q (p.outer q) front [] :=
    restored (Scope.tracks_table r.active) r.clean bound (by simp) (by simp) c.nonempty
  apply before _ _ (c.choose live matched (fun _ ready _ f g => deliver c r ready pre f g))
  · apply Silent.one
    rw [step_live (show (withMemory s m).isDone = false from live)]; rfl
  · apply Silent.one
    rw [step_live live]; rfl

/-- Original prices on the first argument, original order in both
    arms, one common suffix and a single installation of the image. -/
theorem Compiled.share {fn : Func} (c : Compiled p ns) (r : Results q p c.join.tail.finalNames)
    (known : ∀ n ∈ ns, q.visible n = true)
    (bill : p.first.fees.all q.keepFee = true)
    (found : q.table.find? (·.name == fn.name) = some fn)
    (params : fn.params.map Prod.fst = 0 :: List.range' 1 ns.length)
    (body : fn.body = c.body r.ids) (u v : Expr) :
    Fragment q r.next (p.source u) (r.use fn.name ns v) u v where
  statement := by
    obtain ⟨⟨kind,_,_⟩,_,_,_,_,_,_⟩ := p
    cases kind <;> rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    obtain ⟨_,original,actual⟩ := capture r.active r.clean agree known
    let entry := block p.pre (p.middle u)
    let left := machine s x (feeStack entry a) (.eval (Meters p.first.fees (feeOperand entry)))
    let right := machine s y (gather fn.name ns (r.cont v::b)) (.eval (Meters p.first.fees .buffer))
    have begin : d.step (machine s x a (.eval (p.source u))) = some (left,[]) := Decompiler.High.Outline.start live
    have path : Segment (language d') (Prepared s y b (r.use fn.name ns v) pre) [] right :=
      enter live pre
    have paired : Pair d d' (Resume q r.next x y a b u v) left right := by
      apply firstPrices live agree bill
      intro t ready
      have entered := invoke (d := d') (b := r.cont v::b) ready actual params
        (by rw [← table]; exact found)
      rw [body] at entered
      apply before ⟨0,.nil _⟩ entered
      refine c.head.lowered.run (u := p.middle u) (v := .bind false (slots c.base c.join.drop)
        c.decision (c.suffix r.ids)) ready (initial_matches _ original) true
        (by simp [Site.pre,stripped]) ?_
      intro _ running _ _ _ _ bound _ matched
      exact stage c r running bound matched
    obtain ⟨l,t,⟨_,ls⟩,⟨n,rs⟩,result⟩ := paired
    obtain ⟨m,steps⟩ := path
    exact ⟨l,t,⟨_,Steps.cons begin ls⟩,⟨n+m,by simpa only [Nat.add_succ,List.nil_append] using steps.append rs⟩,result⟩

end Decompiler.High.Outline.ImageChain
