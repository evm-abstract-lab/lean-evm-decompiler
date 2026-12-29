import Decompiler.High.Simplify.Deliver

/-!
Move an assignment into the result position of a block. A one-name
binding can pack a reply from two values. Only a checked scalar at the
end of the block can be consumed directly by an assignment.
-/
namespace Decompiler.High.Track.TailAssign
open EvmLang EvmLang.High Simplify

/-- Only follow the result position. Computations in preceding statements
    can call helpers, mutate locals, transfer control or emit events. -/
inductive Finish (index : Nat) : Expr → Expr → Prop where
  | scalar {e} : admissible true 65536 e = true → Finish index e (.assign index e)
  | price {fs u v} : Finish index u v → Finish index (.meter fs u) (.meter fs v)
  | seq {e u v} : Finish index u v → Finish index (.seq e u) (.seq e v)
  | bind {w ns e u v} : index ∉ List.filterMap id ns → Finish index u v →
      Finish index (.bind w ns e u) (.bind w ns e v)

inductive Change : Expr → Expr → Prop where
  | same (e) : Change e e
  | price {fs u v} : Change u v → Change (.meter fs u) (.meter fs v)
  | seq {e f u v} : Change e f → Change u v → Change (.seq e u) (.seq f v)
  | bind {w ns e f u v} : Change e f → Change u v →
      Change (.bind w ns e u) (.bind w ns f v)
  | branch {c e f u v} : Change e f → Change u v →
      Change (.branch c e u) (.branch c f v)
  | loop {ks u v} : Change u v → Change (.loop ks u) (.loop ks v)
  | whileDo {c u v} : Change u v → Change (.whileDo c u) (.whileDo c v)
  | assignment {i t e f} : i ≠ t → Finish i e f →
      Change (.bind false [some t] e (.assign i (.var t))) f

/-- Path from the root of the old binding operand to its result. -/
inductive Spine where
  | here
  | right (tail : Spine)
  | price (fees : List Fee) (tail : Spine)
  deriving Inhabited

inductive Trace where
  | same
  | one (child : Trace)
  | pair (left right : Trace)
  | branch (test yes no : Trace)
  | price (fees : List Fee) (child : Trace)
  | assignment (path : Spine)
  deriving Inhabited

def Trace.changed : Trace → Bool
  | .same => false
  | _ => true

private structure Result (i : Nat) (e : Expr) where
  term : Expr
  path : Spine
  valid : Finish i e term

private def result? (i : Nat) : (e : Expr) → Option (Result i e)
  | .meter fs e => do
    let out ← result? i e
    return ⟨.meter fs out.term,.price fs out.path,.price out.valid⟩
  | .seq e u => do
    let out ← result? i u
    return ⟨.seq e out.term,.right out.path,.seq out.valid⟩
  | .bind w ns e u => do
    if fresh : i ∉ ns.filterMap id then
      let out ← result? i u
      return ⟨.bind w ns e out.term,.right out.path,.bind fresh out.valid⟩
    else none
  | e =>
    if ok : admissible true 65536 e then
      some ⟨.assign i e,.here,.scalar ok⟩
    else none
termination_by structural e => e

structure Edit (e : Expr) where
  term : Expr
  trace : Trace
  valid : Change e term

private def candidate? : (e : Expr) → Option (Edit e)
  | .bind false [some t] e (.assign i (.var k)) => do
    if ok : k = t ∧ i ≠ t then
      let out ← result? i e
      return ⟨out.term,.assignment out.path,by rw [ok.1]; exact .assignment ok.2 out.valid⟩
    else none
  | _ => none

private def stay (e : Expr) : Edit e := ⟨e,.same,.same e⟩

private def children {a b : Expr} (l : Option (Edit a)) (r : Option (Edit b)) :
    Option (Edit a × Edit b) :=
  match l,r with
  | none,none => none
  | _,_ => some (l.getD (stay a),r.getD (stay b))

/-- Visit only statement positions and loop bodies. Preserve unchanged
    subtrees, rebuilding only paths to successful edits. -/
private def visit : Nat → (e : Expr) → Option (Edit e)
  | 0,_ => none
  | fuel+1,e => do
    if let some out := candidate? e then return out
    match (dependent := true) e with
    | .meter fs u =>
      let t ← visit fuel u
      return ⟨.meter fs t.term,.price fs t.trace,.price t.valid⟩
    | .bind w ns a b =>
      let (l,r) ← children (visit fuel a) (visit fuel b)
      return ⟨.bind w ns l.term r.term,.pair l.trace r.trace,.bind l.valid r.valid⟩
    | .seq a b =>
      let (l,r) ← children (visit fuel a) (visit fuel b)
      return ⟨.seq l.term r.term,.pair l.trace r.trace,.seq l.valid r.valid⟩
    | .branch c a b =>
      let (l,r) ← children (visit fuel a) (visit fuel b)
      return ⟨.branch c l.term r.term,.branch .same l.trace r.trace,.branch l.valid r.valid⟩
    | .loop ks body =>
      let t ← visit fuel body
      return ⟨.loop ks t.term,.one t.trace,.loop t.valid⟩
    | .whileDo c body =>
      let t ← visit fuel body
      return ⟨.whileDo c t.term,.pair .same t.trace,.whileDo t.valid⟩
    | _ => none

def optimize? (e : Expr) : Option (Edit e) := visit 2048 e

end Decompiler.High.Track.TailAssign
