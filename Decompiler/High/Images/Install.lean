import Decompiler.High.Images.Relation

namespace Decompiler.High.Images
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

variable {s t : State} {d : Document} {a b : List Kont}
  {u v : Expr} {x : Locals} {vs : List Scalar}

/-- Destructuring in the language also recognizes a single reply slot.
    Use the very same conversion when following the returned values. -/
def bindings (ns : List (Option Nat)) (vs : List Scalar) : Option Locals := do
  let ws := match ns,vs with
    | [_],[.boolean ok,.bytes data] => [Scalar.reply ok data]
    | _,_ => vs
  guard (ns.length == ws.length)
  return (ns.zip ws).filterMap fun (key,v) => key.map (·,v)

theorem bindStep (live : s.isDone = false) (ns : List (Option Nat)) :
    d.step (machine s x (.bind ns u::a) (.values vs)) =
      (do let ys ← bindings ns vs
          some (machine s (ys++x) (.pop ys.length::a) (.eval u),[])) := by
  rw [step_live live]
  unfold bindings
  simp only [bind_assoc]
  rfl

theorem readStep (live : s.isDone = false) (n : Nat) :
    d.step (machine s x a (.eval (.var n))) =
      (do let w ← x.lookup n; some (machine s x a (.values [w]),[])) := by
  rw [step_live live]; rfl

private theorem load (active : s.isDone = false) (n : Nat) :
    Silent d (machine s x a (.eval (.seq (.setBuffer (.var n)) u)))
      (machine s x (Install.direct.frames u a) (.eval (.var n))) := by
  have enter : d.step (machine s x a (.eval (.seq (.setBuffer (.var n)) u))) =
      some (machine s x (.next u::a) (.eval (.setBuffer (.var n))),[]) := by
    rw [step_live active]; rfl
  exact (Silent.one enter).then (.one (by rw [step_live active]; rfl))

private theorem installDirect (st : States true s t) (ls : s.isDone = false)
    (stack : Stack d false a b) (tail : Edit d false u v) :
    Advances d (machine s x (Install.direct.frames u a) (.values vs))
      (machine t x (Install.direct.frames v b) (.values vs)) := by
  cases st with
  | delayed m =>
    cases vs with
    | nil => exact Advances.stuck (by rw [step_live ls]; rfl)
    | cons w rest =>
      cases w <;> try exact Advances.stuck (by rw [step_live ls]; rfl)
      case bytes data =>
        cases rest with
        | cons => exact Advances.stuck (by rw [step_live ls]; rfl)
        | nil =>
          exact Advances.both (t := t) ls ls rfl rfl
            (Rel.values (s := Outline.withMemory t ⟨data.toArray⟩) (x := x)
              (vs := [.unit]) .same (.push (.next tail) stack))

theorem install (dest : Install) (st : States true s t) (stack : Stack d false a b)
    (tail : Edit d false u v) :
    Advances d (machine s x (dest.frames u a) (.values vs)) (machine t x (dest.frames v b) (.values vs)) := by
  cases live : s.isDone with
  | true => exact Advances.inactive live
  | false =>
    have rt := st.done.symm.trans live
    cases dest with
    | direct => exact installDirect st live stack tail
    | tuple ns n =>
      cases bound : bindings ns vs with
      | none =>
        exact Advances.stuck (by simp only [Install.frames]; rw [bindStep live,bound]; rfl)
      | some ys =>
        let z := ys++x
        let p := Kont.pop ys.length
        have first (r : State) (ks : List Kont) (next : Expr) (running : r.isDone = false) :
            d.step (machine r x ((Install.tuple ns n).frames next ks) (.values vs)) =
              some (machine r z (p::ks) (.eval (.seq (.setBuffer (.var n)) next)),[]) := by
          simp only [Install.frames]; rw [bindStep running,bound]; rfl
        have left := load (d := d) (x := z) (a := p::a) (u := u) live n
        have right := load (d := d) (x := z) (a := p::b) (u := v) rt n
        cases get : z.lookup n with
        | none =>
          exact Advances.before (first _ a u live) (first _ b v rt) left right rt
            (.closed st.done (by rw [readStep live,get]; rfl))
        | some w =>
          have last (r : State) (ks : List Kont) (running : r.isDone = false) :
              d.step (machine r z ks (.eval (.var n))) =
                some (machine r z ks (.values [w]),[]) := by
            rw [readStep running,get]; rfl
          exact Advances.before (first _ a u live) (first _ b v rt)
            (left.then (.one (last _ _ live))) (right.then (.one (last _ _ rt))) rt
            (.commit .direct st (.push .pop stack) tail)

end Decompiler.High.Images
