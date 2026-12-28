import Decompiler.High.Track.RepeatAlias
import Decompiler.High.Track.RepeatField
import Decompiler.High.Track.RepeatExits
import Decompiler.High.Track.RepeatValues
import Decompiler.High.Track.RepeatCompare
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

/-- The rejecting arm may have private binding scopes of its own.
    Do not learn from an arm capable of reaching the continuation. -/
private def test? (q : Facts.Context) (fees : List Fee) (c : EvmLang.High.Expr) (flag : Bool)
    (exit tail : EvmLang.High.Expr) : Option (Span q (.seq (.meter fees (guardArm c flag exit)) tail)) := do
  guard (Decisions.jump fees)
  if ok : admissible true limit c then
    if let some choice := Facts.known? q c flag <|> Facts.knownComparison? q c flag then
      have known : Predicts (Facts.Holds q) c flag := Predicts.ofKnown choice.down
      if let some fused := following q fees c flag exit ok known tail then return fused
      let path := History.meter fees (.selected flag .same)
      return ⟨q,tail,true,.seq (.meter fees (.literal .unit)),.pair path,rfl,
        Tests.seq (paid (Tests.accept ok known))⟩
    -- Avoid a standalone unit for a first comparison. If fusion fails,
    -- the original test can still teach a later guard on this path.
    if let some choice := Facts.aliasComparison? q c flag then
      if let some fused := following q fees c flag exit ok choice.down tail then return fused
    let closed ← closes? recognize priced exit
    let test ← recognize c 1
    let r := Facts.learn q c flag
    return ⟨r,tail,false,.seq (.meter fees (guardArm c flag exit)),(·.after 1),rfl,
      Tests.seq (paid (Tests.learn (P := Facts.Holds q) (Q := Facts.Holds r)
        ok test.down closed.down Facts.learned))⟩
  else none

private def value? (q : Facts.Context) (ns : List Nat) (e tail : EvmLang.High.Expr) :
    Option (Span q (.bind false (ns.map some) e tail)) := do
  guard (0 < ns.length && ns.length ≤ 6)
  let ⟨next,deliver⟩ ← accepts? q e ns
  return ⟨next,tail,false,.bind false (ns.map some) e,(·.after 1),rfl,
    Leads.bind deliver⟩

private def step? (q : Facts.Context) : (e : EvmLang.High.Expr) → Option (Span q e)
  | .seq (.meter fs (.branch c (.literal .unit) exit)) tail => test? q fs c true exit tail
  | .seq (.meter fs (.branch c exit (.literal .unit))) tail => test? q fs c false exit tail
  | .bind false ns e tail =>
    let ids := ns.filterMap id
    if eq : ns = ids.map some then eq.symm ▸ value? q ids e tail else none
  | _ => none

private def gather : Nat → (q : Facts.Context) → (e : EvmLang.High.Expr) → Option (Span q e)
  | 0,_,_ => none
  | fuel+1,q,e => do
    let one ← step? q e
    if let some more := gather fuel one.next one.tail then
      if more.changed then return one.then more
    if one.changed then return one
    none

private def budget := 20

/-- Schedule repeated comparisons using a bit mask. The scan still
    checks the operands and the outcome of each candidate. -/
private def similar : Nat → Nat → EvmLang.High.Expr → Bool
  | 0,_,_ => false
  | fuel+1,seen,.bind false _ _ u => similar fuel seen u
  | fuel+1,seen,.seq (.meter _ (.branch (.apply op [] [_,_]) _ _)) u =>
    let bit := match op with
      | "==" | "!=" => 1
      | "<" | "<=" | ">" | ">=" => 2
      | _ => 4
    (seen &&& bit) != 0 || similar fuel (seen ||| bit) u
  | _,_,_ => false

def scan? (e : EvmLang.High.Expr) : Option (Span Facts.initial e) := do
  match e with
  | .bind false [some n] (.meter _ (.var i))
      (.seq (.meter _ (.branch (.apply _ [] [.var l,.var r]) ..)) (.bind false _ (.meter ..) _)) =>
    -- The copy itself can justify this guard without a previous test.
    guard ((n == l && i == r) || (n == r && i == l))
    gather (2 * budget) Facts.initial e
  | .bind false [some _] (.meter _ (.apply "cast" ..)) _
  | .bind false [some _] (.meter _ (.apply "&" ..)) _
  | .seq (.meter _ (.branch ..)) _ =>
    guard (similar budget 0 e)
    gather (2 * budget) Facts.initial e
  | _ => none

theorem Span.verified {e} (edit : Span Facts.initial e) (v : EvmLang.High.Expr) :
    Fragment {} {} e (edit.wrap v) edit.tail v :=
  Leads.fragment edit.point Facts.start edit.run

end Decompiler.High.Track.Repeat
