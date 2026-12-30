import Decompiler.High.Track.ChoiceUnused
import Decompiler.High.Track.ConditionJoin
import Decompiler.High.Track.GuardSuffix
import Decompiler.High.Track.FieldCompare
import Decompiler.High.Track.WhileEdit
import Decompiler.High.Outline.Occurrences
import Decompiler.High.Track.Repeat

/-!
Look for matching metered pairs and words consumed by a zero test.
Rebuild a fragment of the actual tree and require exact syntax equality
before installing it. A failed substitution leaves the original available.
-/
namespace Decompiler.High.Track.Choice
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Decompiler.High.Simplify.rewrite from Decompiler.High.Simplify.Rewrite
open private Decompiler.High.Track.Repeat.bind Decompiler.High.Track.Repeat.meter
  Decompiler.High.Track.Repeat.unchanged from Decompiler.High.Track.Repeat

inductive Trace where
  | same
  | condition (site : Condition.Site)
  | guards (first second : List Fee) (inside : Bool) (body : Trace)
  | field (prices : List Fee) (reverse : Bool)
  | compare (prices : List Fee) (reverse sequenced : Bool)
  | counter (prices : List Fee) (site : WhileTest.Site)
  | series (first last : Trace)
  | pair (first rest : Trace)
  | arms (yes no : Trace)
  | inside (child : Trace)
  | price (fees : List Fee) (body : Trace)
  | reused (selection : EvmLang.High.Expr) (first left right : List Fee) (guarded : Bool) (second yes no : List Fee)
  deriving Inhabited

def Trace.changed : Trace → Bool
  | .same => false
  | _ => true

/-- Only a transformed counter loop can leave a scalar result followed
    by a bare assignment. Keep the other programs off this traversal. -/
def Trace.hasCounter : Trace → Bool
  | .counter .. => true
  | .price _ t | .inside t | .guards _ _ _ t => t.hasCounter
  | .pair a b | .series a b | .arms a b => a.hasCounter || b.hasCounter
  | _ => false

private def fixed? : List Fee → Option (List Nat)
  | [] => some []
  | .fixed k::rest => do return k::(← fixed? rest)
  | _ => none

private def outputs? (n : Nat) (e : EvmLang.High.Expr) : Option (Outputs n × List Nat) := do
  let .meter fs (.tuple [a,b]) := e | none
  if ok : admissibleList true n [a,b] then
    return (⟨a,b,ok⟩, ← fixed? fs)
  else none

private def barrier? (k : Nat) (e : EvmLang.High.Expr) : Option (Guard k) := do
  let .meter fees (.branch test yes no) := e | none
  let (pass,exit) ← match yes,no with
    | .literal .unit,exit => some (true,exit)
    | exit,.literal .unit => some (false,exit)
    | _,_ => none
  if ok : admissible true k test ∧ fees.all (independent k) then
    return ⟨fees,test,pass,exit,ok.1,(← closed? k 32 exit).down,ok.2⟩
  else none

/-- The equality check compares exactly the proposed prefix. Its
    continuation is an opaque input to the proof and may be large. -/
private structure Window where
  a : Nat
  b : Nat
  value : EvmLang.High.Expr
  check : Option EvmLang.High.Expr
  r : Nat
  t : Nat
  again : EvmLang.High.Expr
  deriving DecidableEq

private def Window.run (p : Window) (tail : EvmLang.High.Expr) :=
  let later := EvmLang.High.Expr.bind false [some p.r,some p.t] p.again tail
  EvmLang.High.Expr.bind false [some p.a,some p.b] p.value
    (match p.check with | none => later | some c => .seq c later)

private def window (j : Join) : Window :=
  ⟨j.slots.first,j.slots.second,
   .meter j.first (j.pick.body false j.beforeYes j.beforeNo),
   j.check.map (fun c => .meter c.fees (guardArm c.test c.pass c.exit)),
   j.slots.bit,j.slots.last,.meter j.second (j.pick.body false j.afterYes j.afterNo)⟩

private theorem window_eq (j : Join) (tail : EvmLang.High.Expr) :
    (window j).run tail = j.original tail := by
  unfold Window.run window Join.original Join.middle
  cases j.check <;> rfl

private def read? (p : Window) : Option Join := do
  let ⟨a,b,value,check,r,t,later⟩ := p
  let .meter fs (.branch test yes no) := value | none
  let .meter gs (.branch again left right) := later | none
  if ok : a < b ∧ b < r ∧ r < t ∧ gs.all (independent r) ∧ admissible true a test then
    guard (test == again && gs.getLast? == some (.fixed 10))
    let (u,x) ← outputs? a yes
    let (v,y) ← outputs? a no
    let (_,z) ← outputs? a left
    let (_,w) ← outputs? a right
    let g ← match check with
      | none => some none
      | some e => (barrier? r e).map some
    let slots : Slots := ⟨a,b,r,t,ok.1,ok.2.1,ok.2.2.1⟩
    return ⟨slots,⟨test,u,v,ok.2.2.2.2⟩,fs,gs,x,y,z,w,g,ok.2.2.2.1⟩
  else none

open private Decompiler.High.Outline.Occurrences.selection? from Decompiler.High.Outline.Occurrences

structure Edit (e : EvmLang.High.Expr) where
  term : EvmLang.High.Expr
  trace : Trace
  ignored : Nat
  valid : Code {} e term

/-- Index proposals by the outliner's operand-normalized selection.
    A key is a scheduling hint only. A candidate and every call must
    independently pass the exact shape and scope checks. -/
private def family (e : EvmLang.High.Expr) : UInt64 :=
  ((Decompiler.High.Outline.Occurrences.selection? e).map (·.term)).getD 0

private def checked? (p : Window) (tail : EvmLang.High.Expr) : Option (Edit (p.run tail)) := do
  let j ← read? p
  if same : p = window j then
    guard (!j.afterYes.isEmpty && !j.afterNo.isEmpty &&
      j.afterYes.all (· > 0) && j.afterNo.all (· > 0))
    let out ← Decompiler.High.Simplify.rewrite {outlining := true} 1048576 j.slots.next {} tail
    guard (out.edits.removed.isEmpty && out.edits.reductions.isEmpty)
    let trace := Trace.reused p.value j.first (j.beforeYes.map Fee.fixed) (j.beforeNo.map Fee.fixed) j.check.isSome j.second
      (charges j.slots.bit true j.afterYes) (charges j.slots.bit false j.afterNo)
    return ⟨j.changed out.value,trace,0,by
      rw [same,window_eq]
      exact .extract (j.fragment tail _) out.valid⟩
  else none

private def candidate? : (e : EvmLang.High.Expr) → Option (Edit e)
  | .bind false [some a,some b] first (.bind false [some r,some t] second tail) =>
    checked? ⟨a,b,first,none,r,t,second⟩ tail
  | .bind false [some a,some b] first (.seq test (.bind false [some r,some t] second tail)) =>
    checked? ⟨a,b,first,some test,r,t,second⟩ tail
  | _ => none

private inductive Pass where
  | pairs
  | flags
  | both
  | guards
  | fields
  | counters
  deriving BEq

/-- Check for conditional words, repeated pairs and adjacent guards before traversing a whole body. -/
private def possibleFor (mode : Pass) : EvmLang.High.Expr → Bool
  | .meter _ body | .loop _ body => possibleFor mode body
  | .seq a b =>
    let pair := match b with
      | .seq second _ => (mode == .guards || mode == .both) && GuardPair.possible a second
      | _ => false
    pair || possibleFor mode a || possibleFor mode b
  | .branch _ a b => possibleFor mode a || possibleFor mode b
  | .bind w ns value body =>
    let found := if mode == .guards || mode == .fields || mode == .counters then false else match w, ns, value with
      | false, [some n], .meter _ (.branch _ (.literal (.uint z)) other) =>
        if mode == .pairs then false else
        let tail := match other with | .bind false [some _] _ t => t | e => e
        match tail with
        | .meter _ (.apply "bool.word" [] [_]) =>
          let first := match body with | .seq a _ | .bind _ _ a _ => a | e => e
          match first with
          | .meter _ (.branch (.apply op [] [.var i,.literal (.uint r)]) _ _) =>
            i == n && z == 0 && r == 0 && (op == "==" || op == "!=")
          | _ => false
        | _ => false
      | false, [some _,some _], .meter _ (.branch c (.meter _ (.tuple [_,_])) (.meter _ (.tuple [_,_]))) =>
        if mode == .flags then false else
        let next := match body with | .seq _ tail => tail | e => e
        match next with
        | .bind false [some _,some _] (.meter _ (.branch test ..)) _ => c == test
        | _ => false
      | _,_,_ => false
    found || ((mode == .counters || mode == .both) && WhileTest.possible value) ||
      ((mode == .fields || mode == .both) && FieldCompare.possible (.bind w ns value body)) ||
      possibleFor mode value || possibleFor mode body
  | _ => false

private def possible := possibleFor .both

/-- Only a successful elimination can propose a new helper signature.
    Derive the keys here so a non-sharing plan never needs a hash. -/
private def families (keys : List UInt64) : Trace → List UInt64
  | .same | .field .. | .compare .. | .counter .. | .condition _ => keys
  | .inside t | .price _ t | .guards _ _ _ t => families keys t
  | .pair a b | .arms a b | .series a b => families (families keys a) b
  | .reused value .. => family value :: keys

private def promote? (keys : List UInt64)
    (go : (e : EvmLang.High.Expr) → Option (Edit e)) : (e : EvmLang.High.Expr) → Option (Edit e)
  | .bind false [some a,some b] rhs tail => do
    let .meter fs (.branch test yes no) := rhs | none
    let key := family rhs
    guard (key != 0 && keys.contains key)
    let (u,x) ← outputs? a yes
    let (v,y) ← outputs? a no
    if h : admissible true a test then
      let p : Unused := ⟨a,b,fs,⟨test,u,v,h⟩,x,y⟩
      if same : rhs = EvmLang.High.Expr.meter p.fs (p.pick.body false p.yes p.no) then
        let t ← go tail
        return ⟨p.changed t.term,if t.trace.changed then .pair .same t.trace else .same,t.ignored+1,by
          rw [same]
          exact .extract (p.fragment _ _) t.valid⟩
      else none
    else none
  | _ => none

private def guards? (go : (e : EvmLang.High.Expr) → Option (Edit e)) :
    (e : EvmLang.High.Expr) → Option (Edit e)
  | .seq a (.seq b u) => do
    let ⟨p,earlier,later⟩ ← GuardPair.pick? a b
    let rest ← go u
    return ⟨.seq p.joined rest.term,.guards p.first p.second false rest.trace,
      rest.ignored,by
        rw [earlier,later]
        exact .extract (p.fragment _ _) rest.valid⟩
  | _ => none

open private Condition.keep from Decompiler.High.Track.ConditionJoin

/-- Unchanged subtrees remain shared. Check lexical safety and merge
    any eligible guard pairs in the same traversal of the successor. -/
private inductive Suffix (r : Simplify.Scope) (e : EvmLang.High.Expr) where
  | keep : Code r e e → Suffix r e
  | edit (term : EvmLang.High.Expr) (trace : Trace) : Code r e term → Suffix r e

namespace Suffix
variable {r : Simplify.Scope} {e f : EvmLang.High.Expr}

private def term : Suffix r e → EvmLang.High.Expr
  | .keep _ => e
  | .edit t .. => t

private def trace : Suffix r e → Trace
  | .keep _ => .same
  | .edit _ t _ => t

private theorem valid (t : Suffix r e) : Code r e t.term := by
  cases t <;> assumption

@[inline] private def wrap (a : Suffix r e) (node : EvmLang.High.Expr → EvmLang.High.Expr)
    (place : Trace → Trace)
    (lift : ∀ {u}, Code r e u → Code r (node e) (node u)) : Suffix r (node e) :=
  match a with
  | .keep h => .keep (lift h)
  | .edit t path h => .edit (node t) (place path) (lift h)

@[inline] private def pair (a : Suffix r e) (b : Suffix r f)
    (node : EvmLang.High.Expr → EvmLang.High.Expr → EvmLang.High.Expr)
    (place : Trace → Trace → Trace)
    (lift : ∀ {u v}, Code r e u → Code r f v → Code r (node e f) (node u v)) :
    Suffix r (node e f) :=
  match a,b with
  | .keep x,.keep y => .keep (lift x y)
  | _,_ => .edit (node a.term b.term) (place a.trace b.trace) (lift a.valid b.valid)

private def site (p : ReadTest.Plan r) (rest : Trace) : Trace :=
  .series (.pair .same (.guards p.first p.second false rest)) (.field p.first p.reverse)

private def visit : (r : Simplify.Scope) → r.tracks = false →
    (e : EvmLang.High.Expr) → Option (Suffix r e)
  | r,off,.bind false [some n] value (.seq a (.seq b u)) => do
    if let some out := ReadTest.pick? r n value a b then
      let p := out.plan
      let t ← visit p.scope off u
      return .edit (.seq p.later t.term) (site p t.trace) (.extract (out.valid _ _) t.valid)
    if safe : r.clear [some n] then
      -- A short-circuit expression does not let the language display
      -- a pending field as an inline operand. Keep that opportunity.
      let rest ← if GuardPair.possible a b &&
          FieldCompare.possible (.bind false [some n] value (.seq a (.seq b u))) then do
          pure (pair (← visit r off a) (← visit r off (.seq b u)) .seq .pair Code.seq)
        else visit r off (.seq a (.seq b u))
      return pair (← visit r off value) rest (.bind false [some n]) .pair
        (fun x y => .bind safe x (by simpa [Simplify.Scope.extend,off] using y))
    else none
  | r,off,.bind w ns a b => do
    if safe : r.clear ns then
      let rest ← visit r off b
      return pair (← visit r off a) rest (.bind w ns) .pair
        (fun x y => .bind safe x (by simpa [Simplify.Scope.extend,off] using y))
    else none
  | r,off,.seq a (.seq b u) => do
    if let some p := GuardSuffix.pick? r a b then
      let t ← visit r off u
      return .edit (.seq p.term t.term) (.guards p.first p.second true t.trace) (p.valid t.valid)
    return pair (← visit r off a) (← visit r off (.seq b u)) .seq .pair Code.seq
  | r,off,.seq a b => do return pair (← visit r off a) (← visit r off b) .seq .pair Code.seq
  | r,off,.branch c a b => do
    let test ← Condition.keep r off c
    return pair (← visit r off a) (← visit r off b) (.branch c) .arms (.branch test.down)
  | r,off,.meter fs e => do
    if ok : fs.all r.keepFee then
      return wrap (← visit r off e) (.meter fs) (.price fs) (.meter ok)
    else none
  | r,off,.loop ks e => do return wrap (← visit r off e) (.loop ks) .inside Code.loop
  | r,off,e => do return .keep (← Condition.keep r off e).down
termination_by structural _ _ e => e
end Suffix

private def readGuard? : (e : EvmLang.High.Expr) → Option (Edit e)
  | .bind false [some n] value (.seq a (.seq b u)) => do
    let out ← ReadTest.pick? {} n value a b
    let p := out.plan
    let t ← Suffix.visit p.scope rfl u
    return ⟨.seq p.later t.term,Suffix.site p t.trace,0,.extract (out.valid _ _) t.valid⟩
  | _ => none

private def fieldGuard? (recurse : Bool) (e : EvmLang.High.Expr) : Option (Edit e) := do
  let out ← FieldCompare.candidate? e
  match h : out.tail with
  | none =>
    return ⟨out.target none,.compare out.prices out.reverse false,0,out.valid (by rw [h]; exact .nil)⟩
  | some u =>
    let q := Simplify.Scope.hide out.id
    let t ← if recurse then Suffix.visit q rfl u else do
      pure (Suffix.keep (r := q) (← Condition.keep q rfl u).down)
    let edit := Trace.compare out.prices out.reverse true
    return ⟨out.target (some t.term),if t.trace.changed then .series edit (.pair .same t.trace) else edit,
      0,out.valid (by rw [h]; exact .cons t.valid .nil)⟩

/-- A carried word-copy loop can already be shared. Leave the original
    tree available for that extraction when helper sharing is enabled. -/
private def preserveIndexed : EvmLang.High.Expr → Bool
  | .bind false [some _] (.meter (_::_) raw@(.bind true [some _] _ (.loop [.number] _))) _ =>
    (Decompiler.High.Outline.IndexLoop.parse? raw).isSome
  | _ => false

/-- In a single traversal, consuming the field first can separate
    two guards that would otherwise share an exit. Let the pair matcher
    see those guards together. -/
private def followedByPair : EvmLang.High.Expr → Bool
  | .bind false [some _] _ (.seq first (.seq second _)) => GuardPair.possible first second
  | _ => false

private def visitFor (mode : Pass) (keys : List UInt64) : Nat → (e : EvmLang.High.Expr) → Option (Edit e)
  | 0,e => do return ⟨e,.same,0,(← Decompiler.High.Track.Repeat.unchanged e).down⟩
  | fuel+1,e => do
    if keys.isEmpty then
      if mode == .pairs || mode == .both then
        if let some out := candidate? e then return out
      if mode == .flags || mode == .both then
        if let some out := Condition.candidate? e then
          return ⟨out.term,.condition out.trace,0,out.valid⟩
      if mode == .guards || mode == .both then
        if let some out := readGuard? e then return out
        if let some out := guards? (visitFor mode keys fuel) e then return out
      if mode == .both || (mode == .counters && !preserveIndexed e) then
        if let some out := WhileTest.candidate? e then
          return ⟨out.term,.counter out.prices out.site,0,out.valid⟩
      if mode == .fields || (mode == .both && !followedByPair e) then
        if let some out := fieldGuard? (mode == .both) e then return out
    else if let some promoted := promote? keys (visitFor mode keys fuel) e then return promoted
    match (dependent := true) e with
    | .bind w ns a b =>
      let first ← visitFor mode keys fuel a
      let rest ← visitFor mode keys fuel b
      let seen := first.trace.changed || rest.trace.changed
      return ⟨.bind w ns first.term rest.term,if seen then .pair first.trace rest.trace else .same,
        first.ignored+rest.ignored,Decompiler.High.Track.Repeat.bind first.valid rest.valid⟩
    | .seq a b =>
      let first ← visitFor mode keys fuel a
      let rest ← visitFor mode keys fuel b
      let seen := first.trace.changed || rest.trace.changed
      return ⟨.seq first.term rest.term,if seen then .pair first.trace rest.trace else .same,
        first.ignored+rest.ignored,.seq first.valid rest.valid⟩
    | .branch c a b =>
      let test ← Decompiler.High.Track.Repeat.unchanged c
      let x ← visitFor mode keys fuel a
      let y ← visitFor mode keys fuel b
      let seen := x.trace.changed || y.trace.changed
      return ⟨.branch c x.term y.term,if seen then .arms x.trace y.trace else .same,
        x.ignored+y.ignored,.branch test.down x.valid y.valid⟩
    | .meter fs body =>
      let t ← visitFor mode keys fuel body
      return ⟨.meter fs t.term,if t.trace.changed then .price fs t.trace else .same,
        t.ignored,Decompiler.High.Track.Repeat.meter t.valid⟩
    | .loop ks body =>
      let t ← visitFor mode keys fuel body
      return ⟨.loop ks t.term,if t.trace.changed then .inside t.trace else .same,t.ignored,.loop t.valid⟩
    | other => return ⟨other,.same,0,(← Decompiler.High.Track.Repeat.unchanged other).down⟩

/-- With no helper search, perform both kinds of edit in a single
    traversal. A supplied list of keys enables only promotion. -/
private def visit := visitFor .both

def publish (e : DecompilerBase.Structured.Evidence) (change : Edit e.document.body) :
    DecompilerBase.Structured.Evidence :=
  ⟨e.source,{e.document with functions := [],body := change.term},
    Simplify.preserve (functions := []) (checkNames := false) e.proof change.valid⟩

/-- Finish substitutions before unifying output shapes. A successfully
    replaced prefix can otherwise conceal another caller in its tail. -/
private def pairs? (e : DecompilerBase.Structured.Evidence) :
    Option (DecompilerBase.Structured.Evidence × Trace) := do
  guard (possibleFor .pairs e.document.body)
  let first ← visitFor .pairs [] 1024 e.document.body
  guard first.trace.changed
  let result := publish e first
  -- Only the sharing path needs the operand-normalized family keys.
  let keys := families [] first.trace
  if keys.all (· == 0) then return (result,first.trace)
  let out ← visit keys 1024 result.document.body
  -- Estimate one short call binding minus the live Boolean name.
  -- Each other caller must spell a wildcard in its result tuple.
  let saving := "let (x1, x2) = f0(x0);".utf8ByteSize - ", x3".utf8ByteSize
  guard (", _".utf8ByteSize * out.ignored ≤ saving * keys.length)
  return (publish result out,first.trace)

/-- Finish each class of substitutions before merging adjacent tests.
    A field check processes later guards in its own scope, so fold
    the existing flags first. Each stage keeps its distinct origins. -/
private def continueWith (mode : Pass) (e : DecompilerBase.Structured.Evidence)
    (prior : Option (DecompilerBase.Structured.Evidence × Trace)) :
    Option (DecompilerBase.Structured.Evidence × Trace) := do
  let base := prior.map Prod.fst |>.getD e
  unless possibleFor mode base.document.body do return ← prior
  let some fresh := visitFor mode [] 1024 base.document.body | return ← prior
  unless fresh.trace.changed do return ← prior
  let trace := match prior with
    | some (_,before) => Trace.series before fresh.trace
    | none => fresh.trace
  return (publish base fresh,trace)

private def shared? (e : DecompilerBase.Structured.Evidence) :=
  let tests := continueWith .fields e (continueWith .guards e (continueWith .flags e (pairs? e)))
  -- A later loop may be in a continuation checked unchanged by the first.
  let first := continueWith .counters e tests
  if first.any (fun r => r.2.hasCounter) then continueWith .counters e first
  else first

def optimize? (e : DecompilerBase.Structured.Evidence) (share : Bool) :
    Option (DecompilerBase.Structured.Evidence × Trace) :=
  if share then shared? e else do
    guard (possible e.document.body)
    let first ← visit [] 1024 e.document.body
    guard first.trace.changed
    return (publish e first,first.trace)

end Decompiler.High.Track.Choice
