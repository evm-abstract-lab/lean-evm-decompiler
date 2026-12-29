import Decompiler.High.Track.AdjacentPrices
import Decompiler.High.Track.AdjacentWords
import Decompiler.High.Track.Bundles
import Decompiler.High.Track.Output
import Decompiler.High.Track.Derive

/-!
Proof-carrying changes, in the order in which the high-language suffix
will consume its input. Retain a sparse description of the changed
paths for source and price mapping in both exported projections.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Track.Erase.unused from Decompiler.High.Track.Writes

inductive History where
  | same
  | pair (first body : History)
  | branch (test yes no : History)
  | meter (fees : List Fee) (operand : History)
  | drop (fees : List Fee) (body : History)
  | combined (first second : List Fee) (body : History)
  | logged (store event : List Fee) (body : History)
  | forward (before after : List Fee)
  | initial (prior : History)
  deriving Inhabited

def History.changed : History → Bool
  | .same => false
  | _ => true

/-- Only follow changed paths. Unchanged subtrees carry no log. -/
def History.count : History → Nat
  | .same => 0
  | .forward .. => 1
  | .drop _ body => body.count + 1
  | .meter _ body | .initial body | .combined _ _ body | .logged _ _ body => body.count
  | .pair a b => a.count + b.count
  | .branch c a b => c.count + a.count + b.count

/-- An unchanged path only returns its input demand. The original syntax
    stays in the source tree until a changed parent needs it. -/
inductive Edit (through : Bool) (post : Need) (source : EvmLang.High.Expr) where
  | same (input : Need) (correct : Keeps input.holds through source source post.holds)
  | replace (input : Need) (term : EvmLang.High.Expr) (history : History)
      (correct : Keeps input.holds through source term post.holds) (changed : history.changed = true)

variable {through : Bool} {post : Need} {u v e : EvmLang.High.Expr}

@[inline] def Edit.input : Edit through post e → Need
  | .same d _ | .replace d .. => d

@[inline] def Edit.term : Edit through post e → EvmLang.High.Expr
  | .same .. => e
  | .replace _ term .. => term

@[inline] def Edit.history : Edit through post e → History
  | .same .. => .same
  | .replace _ _ h .. => h

theorem Edit.correct (edit : Edit through post e) :
    Keeps edit.input.holds through e edit.term post.holds := by
  cases edit with
  | same _ ok | replace _ _ _ ok _ => exact ok

theorem Edit.term_of_same (edit : Edit through post e) (h : edit.history = .same) :
    edit.term = e := by
  cases edit with
  | same _ _ => rfl
  | replace _ _ _ _ changed => cases h; contradiction

def Edit.unmodified (ok : Keeps post.holds true e e) : Edit true post e :=
  .same post ok

def Edit.original (post : Need) (e : EvmLang.High.Expr) : Edit false post e :=
  .same .full (Keeps.keep e)

def Edit.meter {fees : List Fee} (edit : Edit through post e) :
    Edit through post (.meter fees e) :=
  match edit with
  | .same d ok => .same d (Keeps.meter ok)
  | .replace d term h ok _ => .replace d (.meter fees term) (.meter fees h) (Keeps.meter ok) rfl

@[inline] private def pair {next : Need} (node : EvmLang.High.Expr → EvmLang.High.Expr → EvmLang.High.Expr)
    (first : Edit true next e) (body : Edit through post u)
    (ok : Keeps first.input.holds through (node e u) (node first.term body.term) post.holds) :
    Edit through post (node e u) :=
  match body, first with
  | .same .., .same d _ => .same d ok
  | .same .., .replace d a h .. => .replace d (node a u) (.pair h .same) ok rfl
  | .replace _ b k .., .same d _ => .replace d (node e b) (.pair .same k) ok rfl
  | .replace _ b k .., .replace d a h .. => .replace d (node a b) (.pair h k) ok rfl

def Edit.bind {w ns} (body : Edit through post u) (first : Edit true body.input e) :
    Edit through post (.bind w ns e u) :=
  pair (.bind w ns) first body (Keeps.bind first.correct body.correct)

def Edit.seq (body : Edit through post u) (first : Edit true body.input e) :
    Edit through post (.seq e u) :=
  pair .seq first body (Keeps.seq first.correct body.correct)

def Edit.branch (yes : Edit through post u) (no : Edit through post v)
    (test : Edit true (yes.input.union no.input) e) : Edit through post (.branch e u v) :=
  have ok : Keeps test.input.holds through (.branch e u v) (.branch test.term yes.term no.term) post.holds :=
    Keeps.choice test.correct (Keeps.require yes.correct (fun _ _ h => (Need.both h).1))
      (Keeps.require no.correct (fun _ _ h => (Need.both h).2))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  -- Destructure each child once, keeping both syntax and history under the same match.
  match yes, no, test with
  | .same .., .same .., .same d _ => .same d ok
  | .same .., .same .., .replace d t ht .. => .replace d (.branch t u v) (.branch ht .same .same) ok rfl
  | .same .., .replace _ n hn .., .same d _ => .replace d (.branch e u n) (.branch .same .same hn) ok rfl
  | .same .., .replace _ n hn .., .replace d t ht .. => .replace d (.branch t u n) (.branch ht .same hn) ok rfl
  | .replace _ y hy .., .same .., .same d _ => .replace d (.branch e y v) (.branch .same hy .same) ok rfl
  | .replace _ y hy .., .same .., .replace d t ht .. => .replace d (.branch t y v) (.branch ht hy .same) ok rfl
  | .replace _ y hy .., .replace _ n hn .., .same d _ => .replace d (.branch e y n) (.branch .same hy hn) ok rfl
  | .replace _ y hy .., .replace _ n hn .., .replace d t ht .. => .replace d (.branch t y n) (.branch ht hy hn) ok rfl

def skipped (through : Bool) (post : Need) : Need := if through then post else .full

private theorem short (flag : Bool) : Keeps (skipped through post).holds through
    (.literal (.boolean flag)) (.literal (.boolean flag)) post.holds := by
  cases through
  · exact Keeps.keep _
  · exact Keeps.simple (n := 0) rfl

def Edit.andThen (rhs : Edit through post u) (test : Edit true (rhs.input.union (skipped through post)) e) :
    Edit through post (.andThen e u) :=
  pair .andThen test rhs
    (Keeps.choice test.correct
      (Keeps.require rhs.correct (fun _ _ h => (Need.both h).1))
      (Keeps.require (short false) (fun _ _ h => (Need.both h).2))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl))

def Edit.orElse (rhs : Edit through post u) (test : Edit true (rhs.input.union (skipped through post)) e) :
    Edit through post (.orElse e u) :=
  pair .orElse test rhs
    (Keeps.choice test.correct
      (Keeps.require (short true) (fun _ _ h => (Need.both h).2))
      (Keeps.require rhs.correct (fun _ _ h => (Need.both h).1))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl))

/- The execution relation alone does not fix backward demand or source mapping. -/
private theorem meter_result (fees : List Fee) (edit : Edit through post e) :
    let r := Edit.meter (fees := fees) edit
    r.input = edit.input ∧ r.term = .meter fees edit.term ∧
    r.history = (if edit.history.changed then .meter fees edit.history else .same) := by
  cases edit <;> simp [Edit.meter, Edit.input, Edit.term, Edit.history, History.changed.eq_1, *]

private theorem pair_result {next : Need} (node : EvmLang.High.Expr → EvmLang.High.Expr → EvmLang.High.Expr)
    (first : Edit true next e) (body : Edit through post u)
    (ok : Keeps first.input.holds through (node e u) (node first.term body.term) post.holds) :
    let r := pair node first body ok
    r.input = first.input ∧ r.term = node first.term body.term ∧
    r.history = (if first.history.changed || body.history.changed then .pair first.history body.history else .same) := by
  cases first <;> cases body <;> simp [pair, Edit.input, Edit.term, Edit.history, History.changed.eq_1, *]

private theorem branch_result (yes : Edit through post u) (no : Edit through post v)
    (test : Edit true (yes.input.union no.input) e) :
    let r := yes.branch no test
    r.input = test.input ∧ r.term = .branch test.term yes.term no.term ∧
    r.history = (if test.history.changed || yes.history.changed || no.history.changed then
      .branch test.history yes.history no.history else .same) := by
  cases yes <;> cases no <;> cases test <;>
    simp [Edit.branch, Edit.input, Edit.term, Edit.history, History.changed.eq_1, *]

private def deadSite? (d : Need) : (e : EvmLang.High.Expr) → Option (PLift (Dead d.holds e))
  | .apply "overlay" [] [.buffer,.literal (.uint p),.apply "pack_bytes" [.uint 256] [_]] =>
    if h : d.misses p.toNat 32 then some ⟨Dead.word false p h⟩ else none
  | .apply "overlay" [] [.buffer,.literal (.uint p),.apply "pack_bytes" [.uint 8] [_]] =>
    if h : d.misses p.toNat 1 then some ⟨Dead.word true p h⟩ else none
  | .apply "overlay" [] [.buffer,dst,.apply "slice_zero_padded" [] [_,_,.literal (.uint n)]] =>
    if h : skips d dst n.toNat then some ⟨Dead.copy n h⟩ else none
  | .apply "abi.packed_store" fs (.buffer::xs) =>
    if h : PackedWindow.valid fs ∧ untouched d xs then some ⟨Dead.batch h.1 h.2⟩ else none
  | _ => none

private def dead? : (d : Need) → (e : EvmLang.High.Expr) → Option (PLift (Dead d.holds e))
  | .view g, e => if h : g.past ≤ g.first then
      some ⟨fun _ _ i lo hi => by omega⟩
    else deadSite? (.view g) e
  | d, e => deadSite? d e

private theorem dropGroups {P Q : Rel} (groups : List (List Fee))
    (ok : admissible true limit e = true) (dead : Dead P e) (body : Keeps P through u v Q) :
    Keeps P through (.seq (groups.foldr Expr.meter (.setBuffer e)) u)
      (groups.foldr payFirst v) Q := by
  intro src d s m x a b r h final resume
  refine Run.left (a := machine s x (.next u::a) (.eval (groups.foldr Expr.meter (.setBuffer e))))
    (ready r m).live (.one (liveStep r rfl)) ?_
  refine insertGroups groups r m ?_
  intro t active mem
  exact Decompiler.High.Track.Erase.unused (P := P) ok (@dead) (@body) active (mem.symm ▸ h) final resume

def Edit.drop? (body : Edit through post u) (e : EvmLang.High.Expr) :
    Option (Edit through post (.seq e u)) := do
  let ⟨rhs,groups,shape⟩ ← storeSite? e
  let dead ← dead? body.input rhs
  if ok : admissible true limit rhs then
    return .replace body.input (groups.foldr payFirst body.term) (.drop (movedFees groups) body.history)
      (by rw [shape]; exact dropGroups (P := body.input.holds) groups ok dead.down body.correct) rfl
  else none

private theorem drop_result (body : Edit through post u) (groups : List (List Fee))
    (nonempty : ∀ fs ∈ groups, fs ≠ []) (ok : admissible true limit e = true)
    (dead : (dead? body.input e).isSome) :
    ∃ edit, body.drop? (groups.foldr Expr.meter (.setBuffer e)) = some edit ∧
      edit.input = body.input ∧ edit.term = groups.foldr payFirst body.term ∧
      edit.history = .drop groups.flatten body.history := by
  obtain ⟨cert,hit⟩ := Option.isSome_iff_exists.mp dead
  simp [Edit.drop?,storeSite?_groups groups e nonempty,hit,ok,movedFees_eq]
  exact ⟨rfl,rfl,rfl⟩

private structure Update (post : Need) (e : EvmLang.High.Expr) where
  input : Need
  valid : Writes input.holds post.holds e

private def carried (d : Need) (a b : EvmLang.High.Expr) : Update d (write a b) :=
  if h : simple limit a ∧ simple limit b then ⟨d,Writes.overlay h.1 h.2⟩
  else
    let pos := reads a
    let val := reads b
    ⟨(pos.input.union val.input).union d,Writes.nested pos val⟩

private def keep? (d : Need) : (e : EvmLang.High.Expr) → Option (Update d e)
  | .apply "overlay" [] [.buffer,.literal (.uint p),.apply "pack_bytes" [.uint 256] [v]] =>
    if h : simple limit (pack false v) then
      some ⟨d.before p.toNat 32,Writes.word false p h⟩
    else some (carried d (.literal (.uint p)) (pack false v))
  | .apply "overlay" [] [.buffer,.literal (.uint p),.apply "pack_bytes" [.uint 8] [v]] =>
    if h : simple limit (pack true v) then
      some ⟨d.before p.toNat 1,Writes.word true p h⟩
    else some (carried d (.literal (.uint p)) (pack true v))
  | .apply "overlay" [] [.buffer,a,b] =>
    some (carried d a b)
  | .apply "abi.packed_store" fs (.buffer::xs) =>
    if h : PackedWindow.valid fs ∧ simpleList limit xs then some ⟨d,Writes.batch h.1 h.2⟩ else none
  | _ => none

private theorem Keeps.sourcePair {A Q : Rel} {x y a b : EvmLang.High.Expr}
    (first : x = a) (second : y = b)
    (h : Keeps A through (.seq a (.seq b u)) v Q) :
    Keeps A through (.seq x (.seq y u)) v Q := first.symm ▸ second.symm ▸ h

/-- Keep the actual operands and prices of a single full-width update. -/
structure Word (e : EvmLang.High.Expr) where
  fees : List Fee
  offset : EvmLang.High.Expr
  value : EvmLang.High.Expr
  shape : e = .meter fees (.setBuffer (put offset value))

def word? : (e : EvmLang.High.Expr) → Option (Word e)
  | .meter (f::fs) (.setBuffer (.apply "overlay" []
      [.buffer,p,.apply "pack_bytes" [.uint 256] [a]])) =>
    some ⟨f::fs,p,a,rfl⟩
  | _ => none

/-- Never trade a dead store for a grouped live write. Apply the
    ordinary demand transfer in reverse order, retaining the exact
    demand before the first store even for a constant destination. -/
def Edit.combine? (tail : Edit through post u) (x : Word e) {f : EvmLang.High.Expr} (y : Word f) :
    Option (Edit through post (.seq e (.seq f u))) := do
  guard (x.fees.length + y.fees.length ≤ 128)
  let rhs := put y.offset y.value
  guard (dead? tail.input rhs).isNone
  let right ← keep? tail.input rhs
  let lhs := put x.offset x.value
  guard (dead? right.input lhs).isNone
  let left ← keep? right.input lhs
  if simple : simpleList limit [x.offset,x.value,y.offset,y.value] then
    let joint := together x.offset x.value y.offset y.value
    return .replace left.input (.seq (.meter (x.fees ++ y.fees) (.setBuffer joint)) tail.term)
      (.combined x.fees y.fees tail.history) (by
        have valid := words_admissible simple
        apply Keeps.sourcePair x.shape y.shape
        exact combineWrites (fs := x.fees) (gs := y.fees)
          (A := left.input.holds) (B := right.input.holds) (P := tail.input.holds)
          valid.1 valid.2.1 valid.2.2 (accumulates_words simple) left.valid right.valid tail.correct) rfl
  else none

def store? (post : Need) (e : EvmLang.High.Expr) : Option (Edit true post (.setBuffer e)) := do
  if ok : admissible true limit e then
    let update := (keep? post e).getD ⟨.full,by
      intro m n x bytes eq hit
      change m = n at eq
      subst n
      exact ⟨_,hit,post.refl _⟩⟩
    return .same update.input (Keeps.write ok update.valid)
  else none

private def direct? (through : Bool) (post : Need) (narrow : Bool) (p len : UInt256) (n : Nat)
    (arg : EvmLang.High.Expr) (name : String) (fs gs : List Fee) :
    Option (Edit through post (.bind false [some n] (.meter fs (write (.literal (.uint p)) (pack narrow arg)))
      (.meter gs (output name (slice (.var n) p len))))) := do
  if ok : (name = "return" ∨ name = "revert") ∧ len.toNat = bytes narrow ∧
      admissible true limit (write (.literal (.uint p)) (pack narrow arg)) ∧
      admissible true limit (slice (.var n) p len) ∧ simple limit (pack narrow arg) ∧
      admissible true limit (pack narrow arg) ∧ gs.all (omits n) then
    return .replace .free (payFirst fs (.meter gs (output name (pack narrow arg)))) (.forward fs gs) (by
      obtain ⟨exit,size,store,load,pure,canSend,free⟩ := ok
      exact Keeps.forward (fs := fs) narrow p len n arg exit size store load pure canSend free) rfl
  else none

def forward? (through : Bool) (post : Need) : (e : EvmLang.High.Expr) → Option (Edit through post e)
  | .bind false [some n] (.meter fs (.apply "overlay" [] [.buffer,.literal (.uint p),
      .apply "pack_bytes" [.uint width] [v]]))
      (.meter gs (.apply name [] [.apply "slice_zero_padded" [] [.var i,.literal (.uint off),.literal (.uint len)]])) => do
    guard (!fs.isEmpty && !gs.isEmpty)
    if equal : n = i ∧ p = off then
      if w : width = 256 then
        by obtain ⟨rfl,rfl⟩ := equal; subst width; exact direct? through post false _ len _ v name fs gs
      else if narrow : width = 8 then
        by obtain ⟨rfl,rfl⟩ := equal; subst width; exact direct? through post true _ len _ v name fs gs
      else none
    else none
  | _ => none

end Decompiler.High.Track.Erase
