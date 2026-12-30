import Decompiler.High.Simplify.Prices

namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured

variable {d d' : Document} {q : Scope} {s : State} {x y : Locals} {a b : List Kont}
  {u v : Expr} {k : Nat}

private theorem readName (live : s.isDone = false) (stack : Stacks d'.functions q x y a b) (n : Nat) (ok : q.visible n = true) :
    Advances d d' k (machine s x a (.eval (.var n))) (machine s y b (.eval (q.read n))) := by
  intro z es source
  rw [step_live live] at source
  change (do let val ← x.lookup n
             some (machine s x a (.values [val]),[])) = some (z,es) at source
  cases lookup : x.lookup n with
  | none => simp [lookup] at source
  | some val =>
    rw [lookup] at source
    cases source
    have same := stack.agree n
    cases key : (q.subst.get? n) with
    | none =>
      have read : y.lookup n = some val := by rw [key] at same; exact (same ok).1.symm.trans lookup
      have step : d'.step (machine s y b (.eval (q.read n))) =
          some (machine s y b (.values [val]),[]) := by
        simp only [Scope.read,key,Option.getD_none,step_live live]
        change (do let t ← y.lookup n
                   some (machine s y b (.values [t]),[])) = _
        rw [read]; rfl
      exact .one step (.values stack)
    | some expr =>
      rw [key] at same
      obtain ⟨_,⟨_,_,pure⟩,read,_⟩ := same
      obtain ⟨j,steps⟩ := replay (d := d') live pure (read.symm.trans lookup) b
      rw [Scope.read,key]
      exact ⟨a.length,_,j+1,steps,.values stack,by omega⟩

/-- One price at a time, both in value position and immediately under
    a sequence frame. Each charge can independently halt the machine. -/
private theorem metered {rank} {fees fees' : List Fee} (live : s.isDone = false)
    (agree : q.agree x y) (safe : Bill q fees fees')
    (body : Related d d' rank (machine s x a (.eval u)) (machine s y b (.eval v)))
    (tail : ∀ {t} {fs gs : List Fee}, Bill q fs gs →
      Related d d' 1 (machine t x a (.eval (.meter fs u))) (machine t y b (.eval (.meter gs v)))) :
    Advances d d' k (machine s x a (.eval (.meter fees u))) (machine s y b (.eval (.meter fees' v))) := by
  cases safe with
  | nil => exact Advances.pair live rfl rfl body
  | @cons f g fs gs same more =>
    intro z es actual
    rw [step_live live] at actual
    change (do let t ← charge x s f
               some (machine t x a (.eval (.meter fs u)),observeExit t)) = some (z,es) at actual
    rw [same agree s] at actual
    cases paid : charge y s g with
    | none => simp [paid] at actual
    | some t =>
      rw [paid] at actual
      cases actual
      have step : d'.step (machine s y b (.eval (.meter (g::gs) v))) =
          some (machine t y b (.eval (.meter gs v)),observeExit t) := by
        rw [step_live live]
        change (do let p ← charge y s g
                   some (machine p y b (.eval (.meter gs v)),observeExit p)) = _
        rw [paid]; rfl
      exact .one step (tail more)

/-- Replacing a pure application may change the number of local steps.
    A failed read still has a finite silent path to a stuck machine.
    No assumption of totality or well-typed locals is needed here. -/
private theorem reduced {limit op gs args} (live : s.isDone = false)
    (stack : Stacks d'.functions q x y a b)
    (source : simple limit u = true) (target : simple limit (.apply op gs args) = true)
    (same : compute x u = compute y (.apply op gs args)) :
    Advances d d' k (machine s x a (.eval u)) (machine s y b (.eval (.apply op gs args))) := by
  cases value : compute x u with
  | some val =>
    exact fun {_ _} actual => Advances.segments (y' := machine s y b (.values [val])) live (replay live source value a)
      (replay live target (same.symm.trans value) b) (.values stack) actual
  | none =>
    have run := evaluate (d := d) x a live u source
    rw [value] at run
    obtain ⟨stuck,⟨n,path⟩,ready,bad⟩ := run
    cases n with
    | zero => cases path; exact fun {_ _} actual => Advances.stuck bad actual
    | succ n =>
      have step : d'.step (machine s y b (.eval (.apply op gs args))) =
          some (machine s y b (.args (.prim op gs) [] args),[]) := by rw [step_live live]; rfl
      exact fun {_ _} actual => Advances.segments (y' := machine s y b (.args (.prim op gs) [] args)) live ⟨n,path⟩ ⟨0,Steps.one step⟩
        (.closed (ready.trans live.symm) bad) actual

/-- The initial binding may be malformed in an arbitrary machine
    configuration. If a pure tuple cannot complete, explicitly follow
    its silent prefix to the stuck state. This also covers projecting a
    missing local that would get stuck sooner on the target. -/
theorem prepareFinish (live : s.isDone = false) (p : Pending) (front : Locals)
    (stack : Stacks d'.functions p.outer.scope x y a b) (len : front.length = p.pops.sum)
    (shape : Finish p.outer.scope p.kind u v) :
    ∃ i, Related d d' i (machine s (front++x) (p.left a) (.eval u))
      (machine s (front++y) (p.right b) (.eval v)) := by
  by_cases ready : ∀ items, u = .tuple items → readTerms (image s true) (front++x) items ≠ none
  · exact ⟨_,.finish p front stack len shape ready⟩
  simp only [Classical.not_forall,Classical.not_not] at ready
  obtain ⟨items,rfl,absent⟩ := ready
  have safe : admissibleList true 65536 items = true := by
    generalize p.kind = keep at shape
    cases shape with
    | tuple ok => exact ok
    | part left right _ => simp [admissibleList,left,right]
  have run := evaluateList (d := d) true (front++x) (p.left a) live .tuple [] items safe
  rw [absent] at run
  obtain ⟨z,⟨n,path⟩,active,bad⟩ := run
  have first : d.step (machine s (front++x) (p.left a) (.eval (.tuple items))) =
      some (machine s (front++x) (p.left a) (.args .tuple [] items),[]) := (step_live live).trans rfl
  exact ⟨_,.silent live (Steps.cons (a := []) first path) (.nil _) (.closed (active.trans live.symm) bad)⟩

mutual
private theorem sameTerm (eq : q.agree x y) (im : Option Scalar) (e : Expr)
    (ok : Kept.available q e = true) : readTerm im x e = readTerm im y e := by
  cases e <;> try rfl
  case var n => exact eq.present (n := n) ok
  case apply op fs args => rw [readTerm,readTerm,sameTerms eq im args ok]
termination_by structural e

private theorem sameTerms (eq : q.agree x y) (im : Option Scalar) (es : List Expr)
    (ok : Kept.allAvailable q es = true) : readTerms im x es = readTerms im y es := by
  cases es with
  | nil => rfl
  | cons e es =>
    obtain ⟨first,rest⟩ := (Bool.and_eq_true _ _).mp ok
    rw [readTerms,readTerms,sameTerm eq im e first,sameTerms eq im es rest]
termination_by structural es
end

private theorem tuplePath {items : List Expr} {vs : List Scalar}
    (live : s.isDone = false) (safe : admissibleList true 65536 items = true)
    (got : readTerms (image s true) x items = some vs) :
    Segment (language d) (machine s x a (.eval (.tuple items))) [] (machine s x a (.values vs)) := by
  have first : d.step (machine s x a (.eval (.tuple items))) =
      some (machine s x a (.args .tuple [] items),[]) := (step_live live).trans rfl
  have output : d.step (machine s x a (.args .tuple (vs.reverse++[]) [])) =
      some (machine s x a (.values vs),[]) := by
    rw [step_live live,List.append_nil]
    simp only [transition,List.reverse_reverse]
    rfl
  have run := evaluateList (d := d) true x a live .tuple [] items safe
  rw [got] at run
  obtain ⟨n,path⟩ := Silent.then run (.one output)
  exact ⟨n,.cons (a := []) first path⟩

private theorem wordPath {e : Expr} {w : Scalar}
    (live : s.isDone = false) (safe : admissible true 65536 e = true)
    (got : readTerm (image s true) x e = some w) :
    Segment (language d) (machine s x a (.eval e)) [] (machine s x a (.values [w])) := by
  have run := evaluateWith (d := d) true x a live e safe
  rw [got] at run
  obtain ⟨n,path⟩ := run
  cases n with
  | zero => cases path
  | succ k => exact ⟨k,path⟩

theorem Advances.finish (p : Pending) (front : Locals) (stack : Stacks d'.functions p.outer.scope x y a b)
    (len : front.length = p.pops.sum) (shape : Finish p.outer.scope p.kind u v)
    (ready : ∀ items, u = .tuple items → readTerms (image s true) (front++x) items ≠ none) :
    Advances d d' 1 (machine s (front++x) (p.left a) (.eval u))
      (machine s (front++y) (p.right b) (.eval v)) := by
  by_cases live : s.isDone = false
  · have eq := Omissions.prepend stack.agree front
    generalize kind : p.kind = keep at shape
    cases shape with
    | @tuple _ items safe =>
      obtain ⟨vs,got⟩ := Option.ne_none_iff_exists'.mp (ready items rfl)
      have step : d'.step (machine s (front++y) (p.right b) (.eval (.literal .unit))) =
          some (machine s (front++y) (p.right b) (.values [.unit]),[]) := (step_live live).trans rfl
      exact fun hit => Advances.segments (d := d) (k := 1) (y' := machine s (front++y) (p.right b) (.values [.unit]))
        live (tuplePath live safe got) ⟨0,Steps.one step⟩ (.landing p front stack len (kind.symm ▸ Landing.gone vs)) hit
    | @part _ first l r left right available =>
      have ok := ready [l,r] rfl
      have safe : admissibleList true 65536 [l,r] = true := by simp [admissibleList,left,right]
      cases got : readTerm (image s true) (front++x) l with
      | none => simp [readTerms,got] at ok
      | some a₁ =>
        cases other : readTerm (image s true) (front++x) r with
        | none => simp [readTerms,got,other] at ok
        | some b₁ =>
          have seen : readTerms (image s true) (front++x) [l,r] = some [a₁,b₁] := by simp [readTerms,got,other]
          have prior := tuplePath (d := d) (a := p.left a) live safe seen
          have word : readTerm (image s true) (front++y) (Kept.select first l r) =
              some (Kept.select first a₁ b₁) := by
            rw [← sameTerm eq _ _ available]
            cases first <;> assumption
          have keep : admissible true 65536 (Kept.select first l r) = true := by
            cases first <;> assumption
          exact fun hit => Advances.segments (d := d) (k := 1) (y' := machine s (front++y) (p.right b)
            (.values [Kept.select first a₁ b₁])) live prior (wordPath live keep word)
            (.landing p front stack len (kind.symm ▸ Landing.part first a₁ b₁)) hit
    | price bill rest =>
      subst keep
      obtain ⟨i,entered⟩ := prepareFinish (d := d) live p front stack len rest
      exact metered live eq bill entered (fun more => .finish p front stack len (.price more rest) (by simp))
    | bind value body =>
      subst keep
      exact Advances.pair live rfl rfl (.eval (.leading p front stack len (.bind body)) value)
    | seq value body =>
      subst keep
      exact Advances.pair live rfl rfl (.eval (.leading p front stack len (.next body)) value)
    | branch test yes no =>
      subst keep
      exact Advances.pair live rfl rfl (.eval (.leading p front stack len (.choose yes no)) test)
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

theorem Advances.eval (stack : Stacks d'.functions q x y a b) (code : Code q u v) :
    Advances d d' 1 (machine s x a (.eval u)) (machine s y b (.eval v)) := by
  by_cases live : s.isDone = false
  · cases code with
    | literal | buffer => exact Advances.pair live rfl rfl (.values stack)
    | var n ok => exact readName live stack n ok
    | setBuffer h => exact Advances.pair live rfl rfl (.eval (.push stack .setBuffer) h)
    | @ignored o ns fs e f u v used shape body =>
      let p : Pending := ⟨o,.neither,.bind ns u,.next v,.gone used body,[]⟩
      exact Advances.pair live rfl rfl (.finish p [] stack rfl shape (by simp))
    | @component o n m first fs e f u v shape body =>
      let p : Pending := ⟨o,.one first,.bind [some n,some m] u,
        .bind [some (Kept.select first n m)] v,.part body,[]⟩
      exact Advances.pair live rfl rfl (.finish p [] stack rfl shape (by simp))
    | bind safe first body => exact Advances.pair live rfl rfl (.eval (.push stack (.bind safe body)) first)
    | bindFlag kept fresh first body =>
      exact Advances.pair live rfl rfl (.eval (.push stack (.bindFlag kept fresh body)) first)
    | extract h body => exact Advances.fragment live stack h body false (by simp)
    | inlineLocal bill join => exact Advances.inlineLocal live stack bill join
    | «omit» fresh bill term term' h body => exact Advances.omit live stack fresh bill term term' h body
    | assign safe h => exact Advances.pair live rfl rfl (.eval (.push stack (.assign safe)) h)
    | discard first body => exact Advances.pair live rfl rfl (.discard stack first body)
    | tuple h => exact Advances.pair live rfl rfl (.args stack .tuple h)
    | branch c t f => exact Advances.pair live rfl rfl (.eval (.push stack (.choose t f)) c)
    | andThen c t =>
      exact Advances.pair live rfl rfl (.eval (.push stack (.choose t (.literal (.boolean false)))) c)
    | orElse c f =>
      exact Advances.pair live rfl rfl (.eval (.push stack (.choose (.literal (.boolean true)) f)) c)
    | counter init gate body tail => exact Advances.startCounter live stack init gate body tail
    | whileLoop cond body =>
      exact Advances.pair live rfl rfl (.run stack (.branch cond body (.exitLoop (.literal .unit))))
    | loop body => exact Advances.pair live rfl rfl (.run stack body)
    | exitLoop h => exact Advances.pair live rfl rfl (.eval (.push stack .leave) h)
    | nextIter => exact Advances.pair live rfl rfl (.transfer stack)
    | apply h => exact Advances.pair live rfl rfl (.args stack .prim h)
    | reduce input output same => exact reduced live stack input output (same stack.agree)
    | @flagTest _ name fs es flag _ input known =>
      obtain ⟨bit,value,read⟩ := known stack.agree
      have simpleVar : simple (flag+1) (.var flag) = true := by simp [simple,admissible]
      exact fun actual => Advances.segments (y' := machine s y b (.values [.boolean bit])) live
        (replay live input value a)
        (replay (env := y) live simpleVar read b) (.values stack) actual
    | @constant _ name fs es value _ input known =>
      exact fun actual => Advances.segments (y' := machine s y b (.values [value])) live
        (replay live input (known stack.agree) a)
        (replay (limit := 0) (e := .literal value) live rfl rfl b) (.values stack) actual
    | priced prices h =>
      exact metered live stack.agree prices (.eval stack h) (fun rest => .eval stack (.priced rest h))
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

/-- Both machines enter the condition exactly once. Its arbitrary effects,
    prices and control transfers use the ordinary expression simulation. -/
theorem Advances.discard {e e'} (stack : Stacks d'.functions q x y a b)
    (first : Discard q e e') (body : Code q u v) :
    Advances d d' 1 (machine s x (.next u::a) (.eval e)) (machine s y (.next v::b) (.eval e')) := by
  cases live : s.isDone with
  | true => apply Advances.inactive; exact live
  | false =>
    cases first with
    | same h => exact Advances.eval (.push stack (.next body)) h
    | priced prices h =>
      exact metered live stack.agree prices (.discard stack h body) (fun rest => .discard stack (.priced rest h) body)
    | orElse test arm => exact Advances.pair live rfl rfl (.eval (.guard true stack arm body) test)
    | andThen test arm => exact Advances.pair live rfl rfl (.eval (.guard false stack arm body) test)

theorem Advances.inside (stack : Stacks d'.functions q x y a b) (code : Code q u v) (pre : meterInOperand v = true)
    (prior : 0 < q.limit) :
    Advances d d' 2 (machine s x a (.eval u)) (machine s y (feeStack v b) (.eval (feeOperand v))) := by
  by_cases live : s.isDone = false
  · cases code <;> try contradiction
    case bind safe first body => exact Advances.idle live rfl (.eval (.push stack (.bind safe body)) first) (by decide)
    case bindFlag kept fresh first body =>
      exact Advances.idle live rfl (.eval (.push stack (.bindFlag kept fresh body)) first) (by decide)
    case discard first body => exact Advances.idle live rfl (.discard stack first body) (by decide)
    case ignored o ns fs e f u v used shape body =>
      let p : Pending := ⟨o,.neither,.bind ns u,.next v,.gone used body,[]⟩
      exact Advances.idle live rfl (.finish p [] stack rfl shape (by simp)) (by decide)
    case component o n m first fs e f u v shape body =>
      let p : Pending := ⟨o,.one first,.bind [some n,some m] u,
        .bind [some (Kept.select first n m)] v,.part body,[]⟩
      exact Advances.idle live rfl (.finish p [] stack rfl shape (by simp)) (by decide)
    case «omit» => apply Advances.enteredOmit live stack <;> assumption
    case extract =>
      apply Advances.fragment (pre := true) live stack <;> first | assumption | exact fun _ => prior
    case var =>
      rename_i n allowed
      have invariant := stack.agree n
      cases key : (q.subst.get? n) with
      | none => simp [Scope.read,key,meterInOperand] at pre
      | some expr =>
        rw [key] at invariant
        obtain ⟨_,_,simple⟩ := invariant.2.1
        simp only [Scope.read,key,Option.getD_some] at pre
        cases expr <;> contradiction
  · apply Advances.inactive; exact Bool.not_eq_false .. |>.mp live

end Decompiler.High.Simplify
