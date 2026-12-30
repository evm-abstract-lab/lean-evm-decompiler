import Decompiler.High.Simplify.Deliver

/-!
Move an assignment into the result position of a block. A one-name
binding can pack a reply from two values. Only a checked scalar at the
end of the block can be consumed directly by an assignment.
-/
namespace Decompiler.High.Track.TailAssign
open EvmLang EvmLang.High Simplify

/-- A scalar assignment or the two-register latch of a loop. The
    source evaluates both inputs before installing the temporaries. -/
inductive Action where
  | one (index temp : Nat)
  | two (index temp second other : Nat)

def writes (i t j u : Nat) : Expr :=
  .seq (.assign i (.var t)) (.seq (.assign j (.var u)) .nextIter)

def Action.temps : Action → List (Option Nat)
  | .one _ t => [some t]
  | .two _ t _ u => [some t,some u]

def Action.emit : Action → Expr
  | .one i t => .assign i (.var t)
  | .two i t j u => writes i t j u

def Action.clear (a : Action) (ids : List Nat) : Prop :=
  match a with
  | .one i _ => i ∉ ids
  | .two i _ j _ => i ∉ ids ∧ j ∉ ids

/-- A sequential update is allowed only when the first write cannot
    clobber the second source. The old temporaries protect both values. -/
def apart (i t j u r : Nat) : Prop :=
  t ≠ u ∧ i ≠ t ∧ i ≠ u ∧ j ≠ t ∧ j ≠ u ∧ i ≠ r

instance (i t j u r : Nat) : Decidable (apart i t j u r) := by unfold apart; infer_instance

/-- Only follow the result position. Computations in preceding statements
    can call helpers, mutate locals, transfer control or emit events. -/
inductive Finish (job : Action) : Expr → Expr → Prop where
  | scalar {e i t} : job = .one i t → i ≠ t → admissible true 65536 e = true →
      Finish job e (.assign i e)
  | pair {i t j u l r} : job = .two i t j u → apart i t j u r →
      Finish job (.tuple [.var l,.var r]) (writes i l j r)
  | exit {e} : Finish job (.exitLoop e) (.exitLoop e)
  | branch {c a b e f} : Finish job a b → Finish job e f →
      Finish job (.branch c a e) (.branch c b f)
  | price {fs u v} : Finish job u v → Finish job (.meter fs u) (.meter fs v)
  | seq {e u v} : Finish job u v → Finish job (.seq e u) (.seq e v)
  | bind {w ns e u v} : job.clear (List.filterMap id ns) → Finish job u v →
      Finish job (.bind w ns e u) (.bind w ns e v)

def fixed : Fee → Bool
  | .fixed _ => true
  | _ => false

abbrev billedUnit (fs : List Fee) : Expr := .meter fs (.literal .unit)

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
  | ignore {ns e f} {fs : List Fee} : fs.all fixed → Change e f →
      Change (.bind false ns e (billedUnit fs)) (.seq f (billedUnit fs))
  | assignment {job : Action} {e f} : Finish job e f →
      Change (.bind false job.temps e job.emit) f
  | prepaid {job : Action} {w ns e fs gs u v} :
      job.clear (List.filterMap id ns) → Finish job u v →
      Change (.bind false job.temps (.meter fs (.bind w ns (.meter gs e) u)) job.emit)
        (.bind w ns (.meter (fs ++ gs) e) v)

/-- Path from the root of the old binding operand to its result. -/
inductive Spine where
  | here
  | choice (yes : Bool) (fees : List Fee)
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
  | parallel (header : List Fee) (path : Spine)
  deriving Inhabited

def Trace.changed : Trace → Bool
  | .same => false
  | _ => true

private structure Result (job : Action) (e : Expr) where
  term : Expr
  path : Spine
  valid : Finish job e term

private def result? (i t : Nat) (diff : i ≠ t) : (e : Expr) → Option (Result (.one i t) e)
  | .meter fs e => do
    let out ← result? i t diff e
    return ⟨.meter fs out.term,.price fs out.path,.price out.valid⟩
  | .seq e u => do
    let out ← result? i t diff u
    return ⟨.seq e out.term,.right out.path,.seq out.valid⟩
  | .bind w ns e u => do
    if fresh : i ∉ ns.filterMap id then
      let out ← result? i t diff u
      return ⟨.bind w ns e out.term,.right out.path,.bind fresh out.valid⟩
    else none
  | e =>
    if ok : admissible true 65536 e then
      some ⟨.assign i e,.here,.scalar rfl diff ok⟩
    else none
termination_by structural e => e

private def both? (i t j u : Nat) : (e : Expr) → Option (Result (.two i t j u) e)
  | .meter fs e => do
    let out ← both? i t j u e
    return ⟨.meter fs out.term,.price fs out.path,.price out.valid⟩
  | .seq e tail => do
    let out ← both? i t j u tail
    return ⟨.seq e out.term,.right out.path,.seq out.valid⟩
  | .bind w ns e tail => do
    if fresh : i ∉ ns.filterMap id ∧ j ∉ ns.filterMap id then
      let out ← both? i t j u tail
      return ⟨.bind w ns e out.term,.right out.path,.bind fresh out.valid⟩
    else none
  | .branch c (.tuple [.var l,.var r]) (.exitLoop e) =>
    if ok : apart i t j u r then
      some ⟨.branch c (writes i l j r) (.exitLoop e),.choice true [],.branch (.pair rfl ok) .exit⟩
    else none
  | .branch c (.exitLoop e) (.tuple [.var l,.var r]) =>
    if ok : apart i t j u r then
      some ⟨.branch c (.exitLoop e) (writes i l j r),.choice false [],.branch .exit (.pair rfl ok)⟩
    else none
  | .branch c (.meter (g::gs) (.tuple [.var l,.var r])) (.exitLoop e) =>
    if ok : apart i t j u r then
      some ⟨.branch c (.meter (g::gs) (writes i l j r)) (.exitLoop e),.choice true (g::gs),
        .branch (.price (.pair rfl ok)) .exit⟩
    else none
  | .branch c (.exitLoop e) (.meter (g::gs) (.tuple [.var l,.var r])) =>
    if ok : apart i t j u r then
      some ⟨.branch c (.exitLoop e) (.meter (g::gs) (writes i l j r)),.choice false (g::gs),
        .branch .exit (.price (.pair rfl ok))⟩
    else none
  | _ => none
termination_by structural e => e

structure Edit (e : Expr) where
  term : Expr
  trace : Trace
  valid : Change e term

private def candidate? : (e : Expr) → Option (Edit e)
  | .bind false [some t] e (.assign i (.var k)) => do
    if ok : k = t ∧ i ≠ t then
      let out ← result? i t ok.2 e
      return ⟨out.term,.assignment out.path,by rw [ok.1]; exact .assignment out.valid⟩
    else none
  | .bind false [some t,some u] (.meter (g::gs) (.bind w ns (.meter (f::fs) e) tail))
      (.seq (.assign i (.var l)) (.seq (.assign j (.var r)) .nextIter)) => do
    if ok : l = t ∧ r = u ∧ i ∉ ns.filterMap id ∧ j ∉ ns.filterMap id then
      let out ← both? i t j u tail
      return ⟨.bind w ns (.meter ((g::gs) ++ f::fs) e) out.term,.parallel (g::gs) out.path,by
        rw [ok.1,ok.2.1]
        exact .prepaid (job := .two i t j u) (w := w) (ns := ns) (e := e)
          (fs := g::gs) (gs := f::fs) ok.2.2 out.valid⟩
    else none
  | _ => none

private def stay (e : Expr) : Edit e := ⟨e,.same,.same e⟩

private def children {a b : Expr} (l : Option (Edit a)) (r : Option (Edit b)) :
    Option (Edit a × Edit b) :=
  match l,r with
  | none,none => none
  | _,_ => some (l.getD (stay a),r.getD (stay b))

/-- Only a fixed-price unit expression follows these two loop results.
    Keep its original position, even though the temporary names vanish. -/
private def discard? {a : Expr} (l : Edit a) :
    (w : Bool) → (ns : List (Option Nat)) → (body : Expr) → Option (Edit (.bind w ns a body))
  | false,[some _,some _],.meter fs (.literal .unit) => do
    guard (a matches .meter _ (.bind true _ _ (.loop ..)))
    if ok : fs.all fixed then
      some ⟨.seq l.term (billedUnit fs),.pair l.trace .same,.ignore ok l.valid⟩
    else none
  | _,_,_ => none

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
      if let some direct := discard? l w ns b then return direct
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
