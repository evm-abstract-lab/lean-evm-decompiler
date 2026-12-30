import Decompiler.High.Flow.Steps

namespace Decompiler.High.Flow
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

/-- A view consumes two source words. The remaining words (e.g. log topics)
    are passed in order. The instruction's pop arity is checked independently. -/
inductive InputShape where
  | words
  | word (rest : InputShape)
  | view (rest : InputShape)

def inputShape : Operation → InputShape
  | .CALL | .CALLCODE => .word (.word (.word (.view (.view .words))))
  | .DELEGATECALL | .STATICCALL => .word (.word (.view (.view .words)))
  | .Log _ => .view .words
  | _ => .words

private def InputShape.pack {α β : Type} (word : α → β) (view : α → α → β) :
    InputShape → List α → List β
  | .words, xs => xs.map word
  | .word rest, x::xs => word x :: pack word view rest xs
  | .view rest, p::n::xs => view p n :: pack word view rest xs
  | _, _ => []

private def bufferView (p n : Arg) : Expr := .apply "buffer.view" [] [p.expr,n.expr]

def InputShape.exprs (shape : InputShape) := pack Arg.expr bufferView shape
def InputShape.values (shape : InputShape) := pack Scalar.uint Scalar.view shape

theorem InputShape.values_nil (shape : InputShape) : shape.values [] = [] := by
  cases shape <;> rfl

theorem evalArg {d : Document} {src s t env ks target rev rest e v}
    (r : Ready src s) (after : Ready src t)
    (get : ∀ ks, Silent d (machine s env ks (.eval e)) (machine t env ks (.values [v]))) :
    Silent d (machine s env ks (.args target rev (e::rest)))
      (machine t env ks (.args target (v::rev) rest)) := by
  let k := Kont.collect target rev rest
  have start : d.step (machine s env ks (.args target rev (e::rest))) =
      some (machine s env (k::ks) (.eval e),[]) := liveStep r rfl
  have endAt : d.step (machine t env (k::ks) (.values [v])) =
      some (machine t env ks (.args target (v::rev) rest),[]) := liveStep after rfl
  exact (Silent.one start).then ((get _).then (Silent.one endAt))

/-- Evaluating the view never reads the buffer or pays expansion gas.
    The interaction resolves both bounds at its own source checkpoint. -/
private theorem view_eval {d src s env p n x y} (r : Ready src s)
    (start : Arg.word env p = some x) (count : Arg.word env n = some y) (ks : List Kont) :
    Silent d (machine s env ks (.eval (bufferView p n))) (machine s env ks (.values [.view x y])) := by
  have pair : arguments env [p,n] = some [x,y] := by simp [arguments,List.mapM_cons,start,count]
  apply (primArgs (d := d) (ks := ks) r "buffer.view" pair).then
  exact Silent.one (liveStep r rfl)

private theorem readInput {env a args vs} (ok : arguments env (a::args) = some vs) :
    ∃ v tail, a.word env = some v ∧ arguments env args = some tail ∧ vs = v::tail := by
  unfold arguments at *
  cases h : a.word env <;> cases rest : args.mapM (Arg.word env) <;> simp_all [List.mapM_cons]

private theorem InputShape.evaluate {d src s env ks} (r : Ready src s) (t : Target) (shape : InputShape) :
    ∀ (args : List Arg) (vs : List UInt256) (rev : List Scalar), arguments env args = some vs →
    Silent d (machine s env ks (.args t rev (shape.exprs args)))
      (machine s env ks (.args t ((shape.values vs).reverse ++ rev) [])) := by
  induction shape with
  | words => exact args_eval r t
  | word rest ih =>
    rintro (_|⟨a,args⟩) vs rev ok
    · cases ok; exact ⟨0,.nil _⟩
    obtain ⟨v,tail,av,more,rfl⟩ := readInput ok
    have take := evalArg (d := d) (ks := ks) (target := t) (rev := rev) (rest := rest.exprs args) r r
      (fun _ => Silent.one (arg_eval r av))
    apply take.then
    simpa only [values,pack,List.reverse_cons,List.append_assoc,List.singleton_append] using ih args tail (.uint v::rev) more
  | view rest ih =>
    rintro (_|⟨p,_|⟨n,args⟩⟩) vs rev ok
    · cases ok; exact ⟨0,.nil _⟩
    · obtain ⟨_,_,_,more,rfl⟩ := readInput ok
      cases more; exact ⟨0,.nil _⟩
    obtain ⟨x,_,ax,second,rfl⟩ := readInput ok
    obtain ⟨y,tail,ay,more,rfl⟩ := readInput second
    have take := evalArg (d := d) (ks := ks) (target := t) (rev := rev) (rest := rest.exprs args) r r (view_eval r ax ay)
    apply take.then
    simpa only [values,pack,List.reverse_cons,List.append_assoc,List.singleton_append] using ih args tail (.view x y::rev) more

theorem InputShape.prepare {d src s env ks args vs} (shape : InputShape) (r : Ready src s)
    (name : String) (valid : arguments env args = some vs) :
    Silent d (machine s env ks (.eval (.apply name [] (shape.exprs args))))
      (machine s env ks (.args (.prim name []) (shape.values vs).reverse [])) := by
  have begin : d.step (machine s env ks (.eval (.apply name [] (shape.exprs args)))) =
      some (machine s env ks (.args (.prim name []) [] (shape.exprs args)),[]) := liveStep r rfl
  exact (Silent.one begin).then (by simpa using shape.evaluate r (.prim name []) args vs [] valid)

end Decompiler.High.Flow
