import Decompiler.High.Track.Effects
import Decompiler.High.Track.EntryBytes
import Decompiler.High.Track.Messages
import Decompiler.High.Track.LoopScan

/-!
One backward traversal. Whenever the suffix admits the incoming buffer
without a store, keep only that store's resource checkpoints. Falling
back at a tail means requiring an identical state for its original code.
No assumption is made about an opaque continuation or loop terminating.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

private abbrev Visit :=
  (through : Bool) → (post : Need) → (e : EvmLang.High.Expr) → Option (Edit through post e)

private def call? (post : Need) : (e : EvmLang.High.Expr) → Option (Edit true post e)
  | .apply name [] args => do
    let k ← Transfer.recognize name
    if ok : name = k.name ∧ Transfer.supported false args then
      return .same ((Transfer.need args).union post) (by
        rw [ok.1]; exact Transfer.keep post k ok.2)
    else none
  | _ => none

/-- An unchanged scoped loop may expose an optimization farther down
    the same path. Demand identical buffers at its entry. A tail with no
    changes can already use the cheaper exact-state fallback. -/
private def earlier? (next : Visit) (needed : Bool) (post : Need) (e : EvmLang.High.Expr) :
    Option (Edit true post e) := do
  if let some part := next true post e then return part
  guard needed
  let cert ← Scoped.certify? e
  return .same .full (weaker (P := Eq) (Scoped.Cert.keep cert.down)
    (fun m _ eq => by cases eq; exact post.refl m))

/-- A continuing arm can contain a scoped loop. If it cannot be
    edited, demand the same buffer on entry to that arm and retain
    any checked edits to the other arm or the shared continuation. -/
private def arm (next : Visit) : Visit
  | true,post,e => earlier? next true post e
  | false,post,e => next false post e

/-- A resolved guard may leave a paid unit in statement position.
    Discard only the unit, applying the exact fee list before the
    first operand of the continuation. -/
private theorem skipUnit {fees : List Fee} {u v : EvmLang.High.Expr}
    {pre post : Rel} {through : Bool} (body : Keeps pre through u v post) :
    Keeps pre through (.seq (.meter fees (.literal .unit)) u) (payFirst fees v) post := by
  intro src d s m x a b r h final resume
  refine Run.left (a := machine s x (.next u::a) (.eval (.meter fees (.literal .unit))))
    (ready r m).live (.one (liveStep r rfl)) ?_
  refine insert (fs := fees) (u := .literal .unit) (v := v) r m ?_
  intro t live same
  have emit : d.step (machine t x (.next u::a) (.eval (.literal .unit))) =
      some (machine t x (.next u::a) (.values [.unit]),[]) := liveStep live rfl
  have next : d.step (machine t x (.next u::a) (.values [.unit])) =
      some (machine t x a (.eval u),[]) := liveStep live rfl
  exact Run.left (ready live m).live ((Silent.one emit).then (.one next)) (body live (same.symm ▸ h) final resume)

private def drop? {through post u} (tail : Edit through post u) :
    (e : EvmLang.High.Expr) → Option (Edit through post (.seq e u))
  | .meter (f::fs) (.literal .unit) => some (.replace tail.input (payFirst (f::fs) tail.term)
      (.drop (f::fs) tail.history) (skipUnit tail.correct) rfl)
  | e => tail.drop? e <|> dropExternal? tail e

private def advance (next : Visit) (through : Bool) (post : Need) :
    (e : EvmLang.High.Expr) → Option (Edit through post e)
  | .bind w ns arg body => do
    if let some direct := forward? through post (.bind w ns arg body) then return direct
    let tail ← next through post body
    let value ← earlier? next (through || tail.history.changed) tail.input arg
    return tail.bind value
  | .seq e body => do
    let tail ← next through post body
    if let some dropped := drop? tail e then return dropped
    let first ← earlier? next (through || tail.history.changed) tail.input e
    return tail.seq first
  | .meter fees expr => do
    let value ← next through post expr
    return Edit.meter (fees := fees) value
  | .branch c a b => do
    let yes ← arm next through post a
    let no ← arm next through post b
    let test ← next true (yes.input.union no.input) c
    return yes.branch no test
  | .andThen c u => do
    let rhs ← next through post u
    let test ← next true (rhs.input.union (skipped through post)) c
    return rhs.andThen test
  | .orElse c u => do
    let rhs ← next through post u
    let test ← next true (rhs.input.union (skipped through post)) c
    return rhs.orElse test
  | e => terminal? through post e <|> (match through with
    | true => operand? post e <|> call? post e
    | false => none)

private def fallback : Visit
  | true,_,_ => none
  | false,post,e => some (Edit.original post e)

private def visit : Nat → Visit
  | 0 => fallback
  | fuel+1 => fun through post e => advance (visit fuel) through post e <|> fallback through post e

private def entry? : (e : EvmLang.High.Expr) → Option (Start e)
  | .seq e body => do
    let tail ← visit 1023 false .free body
    if let some dropped := drop? tail e then return start dropped
    if let some redundant := entryDrop? tail e then return redundant
    let first ← earlier? (visit 1023) tail.history.changed tail.input e
    return start (tail.seq first)
  | e => (visit 1024 false .free e).map start

def optimize? (e : EvmLang.High.Expr) : Option (Start e) := do
  let edit ← entry? e
  guard edit.history.changed
  return edit

def publish (e : Evidence) (edit : Start e.document.body) : Evidence :=
  Initial.publish e edit.toRewrite

end Decompiler.High.Track.Erase
