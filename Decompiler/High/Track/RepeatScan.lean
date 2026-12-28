import Decompiler.High.Track.RepeatAlias
import Decompiler.High.Track.RepeatField
import Decompiler.High.Track.RepeatExits
import Decompiler.High.Track.RepeatValues
import Decompiler.High.Track.RepeatRead
import Decompiler.High.Track.RepeatRange
import Decompiler.High.Track.Decisions

/-! Check local value numbers and successful guards before the scalar pass.
    The bounded scan proposes intervals only within a single lexical path. -/
namespace Decompiler.High.Track.Repeat
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Decisions (History)

private theorem paid {P Q : Pre} {e f : EvmLang.High.Expr} {fs : List Fee} (ok : Tests P Q e f) :
    Tests P Q (.meter fs e) (.meter fs f) := by
  intro d d' s x y a b R live agree pre next
  exact priced live agree (fun active mem => ok active agree (mem.symm ▸ pre) next)

structure Span (q : Facts.Context) (e : EvmLang.High.Expr) where
  next : Facts.Context
  tail : EvmLang.High.Expr
  changed : Bool
  wrap : EvmLang.High.Expr → EvmLang.High.Expr
  history : History → History
  point : boundary e = true
  run : ∀ {v}, Leads (Facts.Holds q) (Facts.Holds next) e (wrap v) tail v

private def Span.then {q e} (part : Span q e) (next : Span part.next part.tail) : Span q e :=
  ⟨next.next,next.tail,part.changed || next.changed,part.wrap ∘ next.wrap,part.history ∘ next.history,
    part.point,Leads.then part.run next.run⟩

private def accepts? (q : Facts.Context) (e : EvmLang.High.Expr) (ids : List Nat) :
    Option {r : Facts.Context // Delivers (Facts.Holds q) (Facts.Holds r) ids e} := do
  if let some value := recognize e ids.length then
    let ⟨next,save⟩ ← Facts.bind? q ids e
    return ⟨next,Evaluates.deliver value.down save⟩
  match same : ids with
  | [n] =>
    let carry ← readThrough? q n e
    return ⟨q,by rw [same]; exact carry.down⟩
  | _ => none

private def following (q : Facts.Context) (fs : List Fee) (c : EvmLang.High.Expr) (flag : Bool)
    (exit : EvmLang.High.Expr) (simple : admissible true limit c = true)
    (known : Predicts (Facts.Holds q) c flag) :
    (body : EvmLang.High.Expr) → Option (Span q (.seq (.meter fs (guardArm c flag exit)) body))
  | .bind false ns (.meter gs e) tail => do
    guard (fs.length + gs.length ≤ 128 && ns.length ≤ 6)
    let ids := ns.filterMap id
    if same : ns = ids.map some then
      let ⟨next,deliver⟩ ← accepts? q (.meter gs e) ids
      let step : Span q (.seq (.meter fs (guardArm c flag exit))
          (.bind false (ids.map some) (.meter gs e) tail)) :=
        ⟨next,tail,true,.bind false (ids.map some) (.meter (fs ++ gs) e),
          fun h => .prepay fs flag (h.after 1),rfl,
          Leads.skipBind (P := Facts.Holds q) (Q := Facts.Holds next) simple known deliver⟩
      return same.symm ▸ step
    else none
  | _ => none

private inductive Step (q : Facts.Context) (e : EvmLang.High.Expr) where
  | advance (part : Span q e)
  | close (term : EvmLang.High.Expr) (history : History) (proof : Rejects (Facts.Holds q) e term)

private def Span.finish {q e} (part : Span q e) (term : EvmLang.High.Expr) (history : History)
    (proof : Rejects (Facts.Holds part.next) part.tail term) : Span q e :=
  ⟨part.next,.literal .unit,true,fun _ => part.wrap term,fun _ => part.history history,part.point,
    Leads.stop part.run proof⟩

/-- The rejecting arm may have private binding scopes of its own.
    Do not learn from an arm capable of reaching the continuation. -/
private def test? (q : Facts.Context) (fees : List Fee) (c : EvmLang.High.Expr) (flag : Bool)
    (exit tail : EvmLang.High.Expr) : Option (Step q (.seq (.meter fees (guardArm c flag exit)) tail)) := do
  guard (Decisions.jump fees)
  if ok : admissible true limit c then
    if let some choice := Facts.known? q c flag <|> Facts.knownComparison? q c flag <|>
        Facts.knownRange? q c flag then
      have known : Predicts (Facts.Holds q) c flag := Predicts.ofKnown choice.down
      if let some fused := following q fees c flag exit ok known tail then return .advance fused
      let path := History.meter fees (.selected flag .same)
      return .advance ⟨q,tail,true,.seq (.meter fees (.literal .unit)),.pair path,rfl,
        Tests.seq (paid (Tests.accept ok known))⟩
    -- Avoid a standalone unit for a first comparison. If fusion fails,
    -- the original test can still teach a later guard on this path.
    if let some choice := Facts.aliasComparison? q c flag then
      if let some fused := following q fees c flag exit ok choice.down tail then return .advance fused
    let closed ← closes? recognize priced exit
    if let some bad := Facts.known? q c (!flag) <|> Facts.knownRange? q c (!flag) then
      return .close (.meter fees exit) (.closed (.meter fees (.selected (!flag) .same)))
        (Rejects.guard ok bad.down closed.down)
    let test ← recognize c 1
    let r := Facts.learn q c flag
    return .advance ⟨r,tail,false,.seq (.meter fees (guardArm c flag exit)),(·.after 1),rfl,
      Tests.seq (paid (Tests.learn (P := Facts.Holds q) (Q := Facts.Holds r)
        ok test.down closed.down Facts.learned))⟩
  else none

private def wordAddress : EvmLang.High.Expr → Option Nat
  | .meter _ (.apply "unpack_bytes" [.uint 256]
      [.apply "slice_zero_padded" [] [.buffer,.var i,.literal (.uint width)]]) =>
    if width == 32 then some i else none
  | _ => none

/-- Use an established alias only for a previously completed full-word
    read. The equality proof refers to the original syntax, before
    changing this RHS. No store or backedge is a step of this scan. -/
private def reuseRead? (q : Facts.Context) : (ns : List Nat) → (e tail : EvmLang.High.Expr) →
    Option (Span q (.bind false (ns.map some) e tail))
  | [n],.meter fs e,tail => do
    guard ((wordAddress (.meter fs e)).isSome && !q.values.isEmpty)
    let ⟨r,record⟩ ← Facts.bind? q [n] (.meter fs e)
    let some (i,j) := r.aliases.head? | none
    if valid : i = n ∧ j < n then
      if ok : admissible true limit e then
        if prior : (n,j) ∈ r.aliases then
          let done := Delivers.reuse (fs := fs) (q := q) (r := r)
            ok record prior (Nat.ne_of_lt valid.2)
          return ⟨r,tail,true,.bind false [some n] (.meter fs (.var j)),
            fun h => .pair (.meter fs .alias) h,rfl,Leads.bind done⟩
        else none
      else none
    else none
  | _,_,_ => none

private def value? (q : Facts.Context) (ns : List Nat) (e tail : EvmLang.High.Expr) :
    Option (Span q (.bind false (ns.map some) e tail)) := do
  guard (0 < ns.length && ns.length ≤ 6)
  if let some done := reuseRead? q ns e tail then return done
  let ⟨next,deliver⟩ ← accepts? q e ns
  return ⟨next,tail,false,.bind false (ns.map some) e,(·.after 1),rfl,
    Leads.bind deliver⟩

private def step? (q : Facts.Context) : (e : EvmLang.High.Expr) → Option (Step q e)
  | .seq (.meter fs (.branch c (.literal .unit) exit)) tail => test? q fs c true exit tail
  | .seq (.meter fs (.branch c exit (.literal .unit))) tail => test? q fs c false exit tail
  | .bind false ns e tail =>
    let ids := ns.filterMap id
    if eq : ns = ids.map some then eq.symm ▸ (value? q ids e tail).map Step.advance else none
  | _ => none

private def gather : Nat → (q : Facts.Context) → (e : EvmLang.High.Expr) → Option (Step q e)
  | 0,_,_ => none
  | fuel+1,q,e => do
    match ← step? q e with
    | .close term history proof => return .close term history proof
    | .advance one =>
      match gather fuel one.next one.tail with
      | some (.close term history proof) => return .advance (one.finish term history proof)
      | some (.advance more) => return .advance (one.then more)
      | none => if one.changed then return .advance one else none

private def start? (fuel : Nat) (e : EvmLang.High.Expr) : Option (Span Facts.initial e) := do
  let .advance part ← gather fuel Facts.initial e | none
  return part

private def budget := 20

/-- Equality and order can imply one another. Consider them together,
    looking through Boolean negation without assuming a guard passes. -/
private def family : EvmLang.High.Expr → Nat
  | .apply "!" [] [test] => family test
  | .apply op [] [_,_] =>
    match op with
    | "==" | "!=" | "<" | "<=" | ">" | ">=" => 1
    | _ => 2
  | _ => 0

private def similar : Nat → Nat → EvmLang.High.Expr → Bool
  | 0,_,_ => false
  | fuel+1,seen,.bind false _ _ u => similar fuel seen u
  | fuel+1,seen,.seq (.meter _ (.branch c _ _)) u =>
    let bit := family c
    bit != 0 && ((seen &&& bit) != 0 || similar fuel (seen ||| bit) u)
  | _,_,_ => false

def scan? (e : EvmLang.High.Expr) : Option (Span Facts.initial e) := do
  match e with
  | .bind false [some n] (.meter _ (.var i))
      (.seq (.meter _ (.branch (.apply _ [] [.var l,.var r]) ..)) (.bind false _ (.meter ..) _)) =>
    -- The copy itself can justify this guard without a previous test.
    guard ((n == l && i == r) || (n == r && i == l))
    start? (2 * budget) e
  | .bind false [some _] (.meter _ (.apply "cast" ..)) _
  | .bind false [some _] (.meter _ (.apply "&" ..)) _
  | .seq (.meter _ (.branch ..)) _ =>
    guard (similar budget 0 e)
    start? (2 * budget) e
  | _ => none

theorem Span.verified {e} (edit : Span Facts.initial e) (v : EvmLang.High.Expr) :
    Fragment {} {} e (edit.wrap v) edit.tail v :=
  Leads.fragment edit.point Facts.start edit.run

end Decompiler.High.Track.Repeat
