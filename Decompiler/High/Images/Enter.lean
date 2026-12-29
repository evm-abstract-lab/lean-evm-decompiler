import Decompiler.High.Images.Install
import Decompiler.High.Images.Charges

namespace Decompiler.High.Images
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

variable {s : State} {d : Document} {a b : List Kont}
  {u v : Expr} {x : Locals} {data : Octets} {fs : List Fee}

private theorem precedes {p q r} (one : d.step p = some (q,[]))
    (next : Segment (language d) q [] r) : Segment (language d) p [] r := by
  obtain ⟨k,h⟩ := next
  exact ⟨k+1,.cons one h⟩

/-- Only silent syntax steps precede the first price. -/
private theorem enter (p : Site d) (head : Expr) (live : s.isDone = false) :
    Segment (language d) (machine s x a (.eval (p.dest.use (p.apply head) u))) []
      (machine s x (p.stack u a) (.eval (.meter p.fees head))) := by
  unfold Site.stack
  generalize p.dest = dest
  let ks := dest.frames u a
  let args := Expr.meter p.fees head :: p.args
  have call : d.step (machine s x ks (.eval (p.apply head))) =
      some (machine s x ks (.args (.fn p.id) [] args),[]) := by rw [step_live live]; rfl
  have first : Segment (language d) (machine s x ks (.eval (p.apply head))) []
      (machine s x (.collect (.fn p.id) [] p.args::ks) (.eval (.meter p.fees head))) :=
    precedes call ⟨0,Steps.one (by change d.step _ = _; rw [step_live live]; rfl)⟩
  cases dest with
  | tuple ns k =>
    exact precedes (by rw [step_live live]; rfl) first
  | direct =>
    have middle : d.step (machine s x (.next u::a) (.eval (.setBuffer (p.apply head)))) =
        some (machine s x ks (.eval (p.apply head)),[]) := by rw [step_live live]; rfl
    exact precedes (by rw [step_live live]; rfl) (precedes middle first)

private theorem startImage (n : Nat) (head : Expr) (live : s.isDone = false)
    {y z : Machine} (right : Segment (language d) y [] z) (active : z.done = false)
    (finish : ∀ bs : Octets, x.lookup n = some (.bytes bs) →
      ∃ w, Silent d (machine (Outline.withMemory s ⟨bs.toArray⟩) x a (.eval head)) w ∧ Rel d 0 w z) :
    Advances d (machine s x a (.eval (.seq (.setBuffer (.var n)) head))) y := by
  let ks := Kont.next head::a
  have one : d.step (machine s x a (.eval (.seq (.setBuffer (.var n)) head))) =
      some (machine s x ks (.eval (.setBuffer (.var n))),[]) := by rw [step_live live]; rfl
  have two : d.step (machine s x ks (.eval (.setBuffer (.var n)))) =
      some (machine s x (.setBuffer::ks) (.eval (.var n)),[]) := by rw [step_live live]; rfl
  cases hit : x.lookup n with
  | none =>
    exact Advances.segments (precedes one ⟨0,Steps.one two⟩) right active
      (.closed (live.trans active.symm) (by rw [readStep live,hit]; rfl))
  | some w =>
    have read : d.step (machine s x (.setBuffer::ks) (.eval (.var n))) =
        some (machine s x (.setBuffer::ks) (.values [w]),[]) := by rw [readStep live,hit]; rfl
    cases w with
    | bytes bs =>
      let s' := Outline.withMemory s ⟨bs.toArray⟩
      have write : d.step (machine s x (.setBuffer::ks) (.values [.bytes bs])) =
          some (machine s' x ks (.values [.unit]),[]) := by rw [step_live live]; rfl
      have next : d.step (machine s' x ks (.values [.unit])) =
          some (machine s' x a (.eval head),[]) := by rw [step_live (s := s') live]; rfl
      obtain ⟨_,⟨k,path⟩,rel⟩ := finish bs hit
      exact Advances.segments
        (precedes one (precedes two (precedes read (precedes write ⟨k,.cons next path⟩))))
        right active rel
    | _ =>
      exact Advances.segments (precedes one (precedes two ⟨0,Steps.one read⟩)) right active
        (.closed (live.trans active.symm) (by rw [step_live live]; rfl))

theorem startFeed (p : Site d) (live : s.isDone = false)
    (stack : Stack d false a b) (tail : Edit d false u v) :
    Advances d (machine s x a (.eval (p.source u))) (machine s x b (.eval (p.target v))) := by
  refine startImage _ _ live (enter (u := v) (a := b) (x := x) p (.var p.image) live) live ?_
  intro bs hit
  obtain ⟨k,path⟩ := enter (s := Outline.withMemory s ⟨bs.toArray⟩) (u := u) (a := a) (x := x) p .buffer live
  exact ⟨_,⟨k+1,path⟩,.feed p stack tail hit⟩

variable {n : Nat} {e f : Expr}

theorem startUpdate (same : Operand.Same n e f) (live : s.isDone = false)
    (stack : Stack d false a b) (tail : Edit d false u v) :
    Advances d (machine s x a (.eval (.seq (.setBuffer (.var n)) (.seq (.meter fs (.setBuffer e)) u))))
      (machine s x b (.eval (.seq (.meter fs (.setBuffer f)) v))) := by
  have right : d.step (machine s x b (.eval (.seq (.meter fs (.setBuffer f)) v))) =
      some (machine s x (.next v::b) (.eval (.meter fs (.setBuffer f))),[]) := by
    rw [step_live live]; rfl
  refine startImage _ _ live ⟨0,Steps.one right⟩ live ?_
  intro bs hit
  exact ⟨_,.one (by rw [step_live (s := Outline.withMemory s ⟨bs.toArray⟩) live]; rfl),
    .update stack tail hit same⟩

theorem update (stack : Stack d false a b) (tail : Edit d false u v)
    (hit : x.lookup n = some (.bytes data)) (same : Operand.Same n e f) :
    Advances d
      (machine (Outline.withMemory s ⟨data.toArray⟩) x (.next u::a) (.eval (.meter fs (.setBuffer e))))
      (machine s x (.next v::b) (.eval (.meter fs (.setBuffer f)))) := by
  cases live : s.isDone with
  | true => exact Advances.inactive live
  | false =>
    cases fs with
    | cons price more =>
      apply meterStep (.delayed ⟨data.toArray⟩) live
      intro l r _ left right
      rw [memoryCharge,right] at left
      cases left
      exact .update stack tail hit same
    | nil =>
      let old := Outline.withMemory s ⟨data.toArray⟩
      have ls : old.isDone = false := live
      let frame (t : Expr) (ks : List Kont) := Kont.next t::ks
      have start (t : State) (ks : List Kont) (term : Expr) (active : t.isDone = false) :
          d.step (machine t x ks (.eval (.meter [] (.setBuffer term)))) =
            some (machine t x ks (.eval (.setBuffer term)),[]) := by rw [step_live active]; rfl
      have enter (t : State) (ks : List Kont) (term : Expr) (active : t.isDone = false) :
          d.step (machine t x ks (.eval (.setBuffer term))) =
            some (machine t x (.setBuffer::ks) (.eval term),[]) := by rw [step_live active]; rfl
      have one := start old (frame u a) e ls
      have two := start s (frame v b) f live
      have l := enter old (frame u a) e ls
      have r := enter s (frame v b) f live
      obtain ⟨w,left,right⟩ := Operand.paths (d := d) same live hit
        (.setBuffer::frame u a) (.setBuffer::frame v b)
      cases w with
      | none =>
        obtain ⟨_,path,active,stuck⟩ := left
        exact Advances.before one two ((Silent.one l).then path) (.one r) live
          (.closed (active.trans live.symm) stuck)
      | some value =>
        exact Advances.before one two ((Silent.one l).then left) ((Silent.one r).then right) live
          (.commit .direct (.delayed ⟨data.toArray⟩) stack tail)

/-- Finish collecting the unchanged, private input terms. Failure to
    resolve a term is a stuck source transition, not an added revert. -/
private theorem collect (p : Site d) (head : Expr) (byte : Scalar) (live : s.isDone = false)
    (first : d.step (machine s x (p.stack u a) (.eval head)) =
      some (machine s x (p.stack u a) (.values [byte]),[])) :
    Silent d (machine s x (p.stack u a) (.eval head))
      (machine s x (p.dest.frames u a) (.args (.fn p.id) [byte] p.args)) := by
  exact (Silent.one first).then (.one (by rw [step_live live]; rfl))

private theorem launch (p : Site d) (live : s.isDone = false) (rev : List Scalar) :
    d.step (machine s x a (.args (.fn p.id) rev [])) =
      (if p.func.params.length == rev.reverse.length then
        some (machine s ((p.func.params.map Prod.fst).zip rev.reverse)
          (.restore x::a) (.eval p.func.body),[]) else none) := by
  rw [step_live live]
  change (do
    let f ← d.functions.find? (fun (g : Func) => g.name == p.id)
    guard (f.params.length == rev.reverse.length)
    some (machine s ((f.params.map Prod.fst).zip rev.reverse) (.restore x::a) (.eval f.body),[])) = _
  rw [p.found]
  cases test : p.func.params.length == rev.reverse.length <;> simp at test <;> simp [guard,test]

private theorem afterFees (p : Site d) (stack : Stack d false a b) (tail : Edit d false u v)
    (hit : x.lookup p.image = some (.bytes data)) (live : s.isDone = false) :
    Advances d
      (machine (Outline.withMemory s ⟨data.toArray⟩) x (p.stack u a) (.eval (.meter [] .buffer)))
      (machine s x (p.stack v b) (.eval (.meter [] (.var p.image)))) := by
  let m : ByteArray := ⟨data.toArray⟩
  let s' := Outline.withMemory s m
  let byte := Scalar.bytes data
  have ls : s'.isDone = false := live
  have left := collect (s := s') (x := x) (u := u) (a := a) p .buffer byte ls
    (by rw [step_live ls]; change some (machine s' x _ (.values [.bytes data.toArray.toList]),[]) = _
        simp [byte])
  have right := collect (x := x) (u := v) (a := b) p (.var p.image) byte live
    (by rw [readStep live,hit]; rfl)
  have old := evaluateList false (d := d) x (p.dest.frames u a) ls (.fn p.id) [byte] p.args p.simpleArgs
  have new := evaluateList false (d := d) x (p.dest.frames v b) live (.fn p.id) [byte] p.args p.simpleArgs
  have start (t : State) (ks : List Kont) (e : Expr) (active : t.isDone = false) :
      d.step (machine t x ks (.eval (.meter [] e))) = some (machine t x ks (.eval e),[]) :=
    (step_live active).trans rfl
  have one := start _ (p.stack u a) .buffer ls
  have two := start _ (p.stack v b) (.var p.image) live
  simp only [image,Bool.false_eq_true,ite_false] at old new
  cases args : readTerms none x p.args with
  | none =>
    rw [args] at old
    obtain ⟨_,arrives,active,stuck⟩ := old
    exact Advances.before one two (left.then arrives) right live
      (.closed (active.trans live.symm) stuck)
  | some values =>
    rw [args] at old new
    let rev := values.reverse ++ [byte]
    have lo := launch (x := x) (a := p.dest.frames u a) p ls rev
    have hi := launch (x := x) (a := p.dest.frames v b) p live rev
    cases fits : p.func.params.length == rev.reverse.length with
    | false =>
      rw [fits] at lo
      exact Advances.before one two (left.then old) (right.then new) live (.closed rfl lo)
    | true =>
      rw [fits] at lo hi
      exact Advances.before one two ((left.then old).then (.one lo)) ((right.then new).then (.one hi)) live
        (.eval (.delayed m) (.barrier p.dest tail stack) (.same (fun _ => p.localOnly)))

theorem feed (p : Site d) (stack : Stack d false a b) (tail : Edit d false u v)
    (hit : x.lookup p.image = some (.bytes data)) :
    Advances d
      (machine (Outline.withMemory s ⟨data.toArray⟩) x (p.stack u a) (.eval (.meter fs .buffer)))
      (machine s x (p.stack v b) (.eval (.meter fs (.var p.image)))) := by
  cases ls : s.isDone with
  | true => exact Advances.inactive ls
  | false =>
    cases fs with
    | nil => exact afterFees p stack tail hit ls
    | cons price fees =>
      apply meterStep (.delayed ⟨data.toArray⟩) ls
      intro l r _ left right
      rw [memoryCharge,right] at left
      cases left
      exact .feed p stack tail hit

end Decompiler.High.Images
