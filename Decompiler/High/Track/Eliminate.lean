import Decompiler.High.Track.Effects
import Decompiler.High.Track.LogWindowPlan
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

private def standalone {through post u} (next : Visit) (e : EvmLang.High.Expr) (tail : Edit through post u) :
    Option (Edit through post (.seq e u)) := do
  if let some dropped := drop? tail e then return dropped
  let first ← earlier? next (through || tail.history.changed) tail.input e
  return tail.seq first

private def fallback : Visit
  | true,_,_ => none
  | false,post,e => some (Edit.original post e)

/-- A local address retained for its charge can hide an adjacent
    word. Remember only the immediately enclosing immutable addition. -/
private abbrev Offset := Option (Nat × Nat)

private def offset? : Bool → List (Option Nat) → EvmLang.High.Expr → Offset
  | false,[some out],.meter _ (.apply "+" [] [.literal (.uint k),.var base])
  | false,[some out],.meter _ (.apply "+" [] [.var base,.literal (.uint k)]) =>
    if k == 32 && out != base then some (base,out) else none
  | _,_,_ => none

private def position : EvmLang.High.Expr → Option (Option Nat × Nat)
  | .var n => some (some n,0)
  | .literal (.uint p) => some (none,p.toNat)
  | .apply "+" [] [.literal (.uint k),.var base]
  | .apply "+" [] [.var base,.literal (.uint k)] => some (some base,k.toNat)
  | _ => none

/-- The proof also covers overlaps. For presentation, group only
    successive word offsets. Avoid one long line of two wide literals. -/
private def pair? (hint : Offset) (a b : EvmLang.High.Expr) : Option (Word a × Word b) := do
  let x ← word? a
  let y ← word? b
  match x.offset, y.offset with
  | .var i,.var j => guard (hint == some (i,j))
  | p,q =>
    let (u,k) ← position p
    let (v,t) ← position q
    guard (u == v && k+32 == t)
  -- Two stores of a captured word can already share their original
  -- two-statement helper. Keep the two uses and their call-site prices.
  if let .var i := x.value then
    if let .var j := y.value then guard (i != j)
  if let .literal (.uint u) := x.value then
    if let .literal (.uint v) := y.value then
      guard (u.toNat < 2^128 || v.toNat < 2^128)
  return (x,y)

/-- Traverse the suffix only once. Even if the grouped proof fails,
    apply the ordinary single-store rules under the same depth bound. -/
private def sequence (hint : Offset) (next : Visit) (two : Option Visit) (through : Bool) (post : Need)
    (e : EvmLang.High.Expr) : (u : EvmLang.High.Expr) → Option (Edit through post (.seq e u))
  | .seq f rest => do
    if let some more := two then
      if let some window := LogWindow.parse? e f then
        let tail ← more through post rest
        if let some sent := LogWindow.use? window tail then return sent
        let body ← standalone more f tail <|> fallback through post (.seq f rest)
        return ← standalone next e body
      if let some (left,right) := pair? hint e f then
        let tail ← more through post rest
        if let some change := tail.combine? left right then return change
        let body ← standalone more f tail <|> fallback through post (.seq f rest)
        return ← standalone next e body
    standalone next e (← next through post (.seq f rest))
  | u => do standalone next e (← next through post u)

private def advance (child : Offset → Visit) (hint : Offset) (two : Option Visit) (through : Bool) (post : Need)
    (e : EvmLang.High.Expr) : Option (Edit through post e) :=
  let next := child none
  match e with
  | .bind w ns arg body => do
    if let some direct := forward? through post (.bind w ns arg body) then return direct
    let link := match body with
      | .seq _ (.seq ..) => offset? w ns arg
      | _ => none
    let tail ← child link through post body
    let value ← earlier? next (through || tail.history.changed) tail.input arg
    return tail.bind value
  | .seq e body => sequence hint next two through post e body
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

private def visit : Nat → Offset → Visit
  | 0,_ => fallback
  | 1,hint => fun through post e => advance (fun _ => fallback) hint none through post e <|> fallback through post e
  | fuel+2,hint => fun through post e =>
    advance (visit (fuel+1)) hint (some (visit fuel none)) through post e <|> fallback through post e

private def initial {u} (e : EvmLang.High.Expr) (tail : Edit false .free u)
    (joined : Option (Edit false .free (.seq e u)) := none) : Option (Start (.seq e u)) := do
  if let some dropped := drop? tail e then return start dropped
  if let some redundant := entryDrop? tail e then return redundant
  if let some combined := joined then return start combined
  let first ← earlier? (visit 1023 none) tail.history.changed tail.input e
  return start (tail.seq first)

/-- The empty entry image can make a write redundant even when a
    nonempty input would need it. Check that case before pairing. -/
private def atEntry (e : EvmLang.High.Expr) : (u : EvmLang.High.Expr) → Option (Start (.seq e u))
  | .seq f rest => do
    if let some window := LogWindow.parse? e f then
      let tail ← visit 1022 none false .free rest
      if let some sent := LogWindow.use? window tail then return start sent
      let second ← standalone (visit 1022 none) f tail <|> fallback false .free (.seq f rest)
      return ← initial e second
    if let some (left,right) := pair? none e f then
      let tail ← visit 1022 none false .free rest
      let second ← standalone (visit 1022 none) f tail <|> fallback false .free (.seq f rest)
      return ← initial e second (tail.combine? left right)
    initial e (← visit 1023 none false .free (.seq f rest))
  | u => do initial e (← visit 1023 none false .free u)

private def entry? : (e : EvmLang.High.Expr) → Option (Start e)
  | .seq e body => atEntry e body
  | e => (visit 1024 none false .free e).map start

def optimize? (e : EvmLang.High.Expr) : Option (Start e) := do
  let edit ← entry? e
  guard edit.history.changed
  return edit

def publish (e : Evidence) (edit : Start e.document.body) : Evidence :=
  Initial.publish e edit.toRewrite

end Decompiler.High.Track.Erase
