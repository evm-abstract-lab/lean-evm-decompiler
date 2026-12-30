import Decompiler.High.Track.TailAssign.Finish

/-!
Forward the two outgoing registers directly to their destinations.
The old machine first evaluates both inputs. In the target, the first
update cannot change the second input. All new operations are silent,
including unwinding the private scopes on the continue edge.
-/
namespace Decompiler.High.Track.TailAssign
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured
open private Simplify.otherNames Simplify.Stacks.untouched from Decompiler.High.Simplify.Stack
open private TailAssign.assigned TailAssign.blocked Pending.release
  from Decompiler.High.Track.TailAssign.Finish

variable {d : Document} {s : State} {x y : Locals} {a b : List Kont}
  {ks : List Nat} {i t j u l r k : Nat} {v w : Scalar} {e : Expr}

private theorem readPair (live : s.isDone = false) :
    let start := machine s x a (.eval (.tuple [.var l,.var r]))
    (∃ z, Silent d start z ∧ z.done = false ∧ d.step z = none) ∨
    (∃ v w, x.lookup l = some v ∧ x.lookup r = some w ∧
      Silent d start (machine s x a (.values [v,w]))) := by
  let args := [Expr.var l,Expr.var r]
  have enter : d.step (machine s x a (.eval (.tuple args))) =
      some (machine s x a (.args .tuple [] args),[]) := by rw [step_live live]; rfl
  have path := evaluateList (d := d) true (limit := l+r+1) x a live .tuple [] args (by
    simp [args,admissibleList,admissible]; omega)
  cases left : x.lookup l <;> cases right : x.lookup r <;>
    simp [args,readTerms,readTerm,left,right,Arrives] at path
  all_goals try
    obtain ⟨z,steps,active,stuck⟩ := path
    exact .inl ⟨z,(Silent.one enter).then steps,active,stuck⟩
  exact .inr ⟨_,_,rfl,rfl,(Silent.one enter).then (path.then (.one (by rw [step_live live]; rfl)))⟩

private theorem prepare (live : s.isDone = false) (got : x.lookup t = some v) :
    Silent d (machine s x a (.eval (.seq (.assign i (.var t)) e)))
      (machine s x (.assign i::.next e::a) (.values [v])) := by
  let first := machine s x (.next e::a) (.eval (.assign i (.var t)))
  let second := machine s x (.assign i::.next e::a) (.eval (.var t))
  refine (Silent.one (b := first) ?_).then ((Silent.one (b := second) ?_).then (.one ?_))
  · rw [step_live live]; rfl
  · rw [step_live live]; rfl
  · rw [step_live live]
    change (do let z ← x.lookup t
               some (machine s x (.assign i::.next e::a) (.values [z]),[])) = _
    rw [got]; rfl

private theorem commit (live : s.isDone = false) (write : update.run i v x = some y) :
    Silent d (machine s x (.assign i::.next e::a) (.values [v]))
      (machine s y a (.eval e)) := by
  exact (TailAssign.assigned live write).then (.one (by rw [step_live live]; rfl))

private theorem go (live : s.isDone = false) (one : x.lookup l = some v) (two : x.lookup r = some w)
    (clear : i ≠ r) (first : update.run i v x = some y) {z : Locals} (last : update.run j w y = some z) :
    Silent d (machine s x a (.eval (writes i l j r))) (machine s z a (.transfer none)) := by
  have inScope := (Simplify.otherNames first clear.symm).symm.trans two
  refine (prepare live one).then ((commit live first).then
    ((prepare live inScope).then ((commit live last).then (.one ?_))))
  rw [step_live live]; rfl

private theorem segment {z : Locals}
    (path : Silent d (machine s x a (.eval e)) (machine s z b (.transfer none))) :
    Segment (language d) (machine s x a (.eval e)) [] (machine s z b (.transfer none)) := by
  obtain ⟨n,steps⟩ := path
  cases n with
  | zero => cases steps
  | succ n => exact ⟨n,steps⟩

/-- The two assignments occur only on the non-breaking arm. A source
    stuck during tuple evaluation or either update cannot reach the loop
    boundary. In particular no definedness of a local is assumed. -/
theorem Pending.parallel (p : Pending) (job : p.job = .two i t j u) (safe : apart i t j u r)
    (live : s.isDone = false) (stack : Frames ks a b) (shape : names x = p.keys ++ ks) :
    Moves d k (machine s x (p.left a) (.eval (.tuple [.var l,.var r])))
      (machine s x (p.right b) (.eval (writes i l j r))) := by
  obtain ⟨front,rest,rfl,head,tail⟩ := splitNames shape
  obtain ⟨diff,it,iu,jt,ju,ir⟩ := safe
  have clear : i ∉ names front ∧ j ∉ names front := by
    rw [head]
    simpa [job,Action.clear] using p.clear
  have start : d.step (machine s (front++rest) (p.right b) (.eval (writes i l j r))) =
      some (machine s (front++rest) (.next (.seq (.assign j (.var r)) .nextIter)::p.right b)
        (.eval (.assign i (.var l))),[]) := by rw [step_live live]; rfl
  rcases readPair (x := front++rest) (a := p.left a) (l := l) (r := r) (d := d) live with
    ⟨z,path,active,bad⟩ | ⟨v,w,one,two,tuple⟩
  · exact TailAssign.blocked start live path active bad
  let temps : Locals := [(t,v),(u,w)]
  let endOld := Kont.pop 2 :: a
  have enter : d.step (machine s rest (p.saved::a) (.values [v,w])) =
      some (machine s (temps++rest) endOld (.eval (writes i t j u)),[]) := by
    rw [step_live live,Pending.saved,job]
    rfl
  have pop := Pending.release p (d := d) (a := p.saved::a) (x := rest) (c := .values [v,w])
    live front head (fun _ _ _ => rfl)
  have firstRead : (temps++rest).lookup t = some v := by simp [temps]
  have before := (tuple.then pop).then ((Silent.one enter).then
    (prepare (i := i) (e := .seq (.assign j (.var u)) .nextIter) live firstRead))
  have first := Simplify.Stacks.untouched i v temps rest (by simp [temps,it,iu])
  cases write : update.run i v rest with
  | none =>
    rw [write] at first
    refine TailAssign.blocked start live before live ?_
    rw [step_live live,update.step,first]; rfl
  | some mid =>
    rw [write,Option.map_some] at first
    have nextRead : (temps++mid).lookup u = some w := by
      simp [temps,List.lookup,beq_eq_false_iff_ne.mpr diff.symm]
    have middle := before.then ((commit live first).then
      (prepare (i := j) (e := .nextIter) live nextRead))
    have second := Simplify.Stacks.untouched j w temps mid (by simp [temps,jt,ju])
    cases final : update.run j w mid with
    | none =>
      rw [final] at second
      refine TailAssign.blocked start live middle live ?_
      rw [step_live live,update.step,second]; rfl
    | some result =>
      rw [final,Option.map_some] at second
      have left : Silent d (machine s (front++rest) (p.left a) (.eval (.tuple [.var l,.var r])))
          (machine s result a (.transfer none)) := by
        refine middle.then ((commit live second).then ((Silent.one
          (b := machine s (temps++result) endOld (.transfer none)) ?_).then (.one ?_)))
        all_goals rw [step_live live]; rfl
      have old := Simplify.Stacks.untouched i v front rest clear.1
      have new := Simplify.Stacks.untouched j w front mid clear.2
      rw [write,Option.map_some] at old
      rw [final,Option.map_some] at new
      have right := (go (d := d) (a := p.right b) live one two ir old new).then
        (Pending.release p (x := result) live front head (fun _ _ _ => rfl))
      rw [← tail,← names_update write,← names_update final] at stack
      exact Moves.segments (segment left) (segment right) live (.transfer stack)

end Decompiler.High.Track.TailAssign
