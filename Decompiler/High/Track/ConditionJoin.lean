import Decompiler.High.Track.ConditionAccess

/-!
Eliminate a word re-tested against zero only if its remaining scope can
be checked without that word. Only a taken path pays the
fees on its right operand.
-/
namespace Decompiler.High.Track.Condition
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

structure Join (inv : Bool) where
  first : Comparison (!inv)
  access : Option Access
  last : Tail inv
  fees : List Fee

variable {n : Nat} {inv : Bool}

namespace Join
variable (p : Join inv)

private def operand (access : Option Access) (e : Expr) :=
  match access with
  | some r => r.wrap e
  | none => e

def original : Expr :=
  .meter p.fees (.branch p.first.original (.literal (.uint 0)) (operand p.access p.last.left))
def changed : Expr :=
  .meter p.fees (short inv p.first.changed (operand p.access p.last.right))

theorem fragment (n : Nat) (u v : Expr) :
    Fragment {} (saved n inv) (.bind false [some n] p.original u)
      (.bind false [some n] p.changed v) u v where
  statement := rfl
  runs := by
    intro d d' _ s live x y ag a b pre bound
    cases pre with
    | true => exact False.elim (Nat.not_lt_zero _ (bound rfl))
    | false =>
      apply Outline.beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
      apply Repeat.priced live ag
      intro z active _
      apply gate p.first active ag
      · exact install active inv false (.nextExpr (.frame (extension n inv false)))
      · cases hit : p.access with
        | some r => exact r.run p.last ag active
        | none =>
          apply Repeat.priced active ag
          intro _ ready _
          apply p.last.check.unpack ready ag
          intro bit
          exact install ready inv bit (.nextExpr (.frame (extension n inv bit)))

end Join

private def access? : Expr → Option (Option Access × Expr)
  | .bind false [some i] (.meter fs (.apply name [] [e])) u => do
    if ok : admissible true 65536 e = true ∧ pureTypes name [] = none then
      return (some ⟨i,fs,name,e,ok.1,ok.2⟩,u)
    else none
  | e => some (none,e)

private def join? (inv : Bool) (e : Expr) : Option (Join inv) := do
  let .meter fees (.branch test (.literal (.uint z)) rhs) := e | none
  guard (z == 0)
  let (access,.meter fs (.apply "bool.word" [] [last])) ← access? rhs | none
  return ⟨← comparison? (!inv) test,access,⟨fs,← comparison? inv last⟩,fees⟩

/- Keep the suffix unchanged. A remaining use of the word, including
    its use by a fee, blocks the edit. -/
mutual
private def keep (q : Scope) (off : q.tracks = false) :
    (e : Expr) → Option (PLift (Code q e e))
  | .var i =>
    if h : q.retains i then some ⟨by
      have vis := ((Bool.and_eq_true _ _).mp h).1
      have key : q.subst.get? i = none := LocalTable.get?_eq_none
        (by simpa using ((Bool.and_eq_true _ _).mp h).2)
      simpa [Scope.read,key] using (Code.var (q := q) i vis)⟩ else none
  | .literal w => some ⟨.literal w⟩
  | .buffer => some ⟨.buffer⟩
  | .nextIter => some ⟨.nextIter⟩
  | .apply _ _ es => do return ⟨.apply (← keepArgs q off es).down⟩
  | .tuple es => do return ⟨.tuple (← keepArgs q off es).down⟩
  | .exitLoop e => do return ⟨.exitLoop (← keep q off e).down⟩
  | .setBuffer e => do return ⟨.setBuffer (← keep q off e).down⟩
  | .whileDo c e => do return ⟨.whileLoop (← keep q off c).down (← keep q off e).down⟩
  | .loop _ e => do return ⟨.loop (← keep q off e).down⟩
  | .assign i e => do
    if le : q.limit ≤ i then return ⟨.assign le (← keep q off e).down⟩ else none
  | .meter fs e => do
    if ok : fs.all q.keepFee then return ⟨.meter ok (← keep q off e).down⟩ else none
  | .bind _ ns e u => do
    if safe : q.clear ns then
      let h ← keep q off u
      return ⟨.bind safe (← keep q off e).down (by simpa [Simplify.Scope.extend,off] using h.down)⟩
    else none
  | .seq a b => do return ⟨.seq (← keep q off a).down (← keep q off b).down⟩
  | .branch c a b => do return ⟨.branch (← keep q off c).down (← keep q off a).down (← keep q off b).down⟩
  | .andThen a b => do return ⟨.andThen (← keep q off a).down (← keep q off b).down⟩
  | .orElse a b => do return ⟨.orElse (← keep q off a).down (← keep q off b).down⟩
  | _ => none
termination_by structural e => e

private def keepArgs (q : Scope) (off : q.tracks = false) :
    (es : List Expr) → Option (PLift (Codes q es es))
  | [] => some ⟨.nil⟩
  | e::es => do return ⟨.cons (← keep q off e).down (← keepArgs q off es).down⟩
termination_by structural es => es
end

structure Site where
  first : List Fee
  nested : Bool
  right : List Fee
  use : List Fee

structure Result (e : Expr) where
  term : Expr
  trace : Site
  valid : Code {} e term

private inductive Frame where
  | assign (writable : Bool) (ns : List (Option Nat))
  | discard

private def Frame.run : Frame → Expr → Expr → Expr
  | .assign w ns,e,u => .bind w ns e u
  | .discard,e,u => .seq e u

private def applyFrame (q : Scope) (off : q.tracks = false) (k : Frame) (v z : Expr)
    (tail : Expr) (code : Code q v z) : Option (PLift (Code q (k.run v tail) (k.run z tail))) := do
  let more ← keep q off tail
  match (dependent := true) k with
  | .discard => return ⟨.seq code more.down⟩
  | .assign _ ns =>
    if safe : q.clear ns then
      return ⟨.bind safe code (by simpa [Simplify.Scope.extend,off] using more.down)⟩
    else none

private def matchSite (n : Nat) (e : Expr) (k : Frame) (fs : List Fee) (c a b u : Expr) :
    Option (Result (.bind false [some n] e (k.run (.meter fs (.branch c a b)) u))) := do
  let .meter _ (.branch _ (.literal (.uint _)) _) := e | none
  let .apply op [] [.var i,.literal (.uint z)] := c | none
  guard (i == n && z == 0 && (op == "==" || op == "!="))
  let inv := op == "=="
  let p ← join? inv e
  if hits : e = p.original ∧ c = testZero inv n then
    let q := saved n inv
    if paid : fs.all q.keepFee then
      let left ← keep q rfl a
      let right ← keep q rfl b
      let worked ← applyFrame q rfl k (.meter fs (.branch (testZero inv n) a b))
        (.meter fs (.branch (.var n) a b)) u
        (.meter paid (.branch (condition n inv) left.down right.down))
      return ⟨.bind false [some n] p.changed (k.run (.meter fs (.branch (.var n) a b)) u),
        ⟨p.fees,p.access.isSome,p.last.fees,fs⟩,by
          rw [hits.1,hits.2]
          exact .extract (p.fragment n _ _) worked.down⟩
    else none
  else none

def candidate? : (e : Expr) → Option (Result e)
  | .bind false [some n] e (.seq (.meter fs (.branch c a b)) u) =>
    matchSite n e .discard fs c a b u
  | .bind false [some n] e (.bind w ns (.meter fs (.branch c a b)) u) =>
    matchSite n e (.assign w ns) fs c a b u
  | _ => none

end Decompiler.High.Track.Condition
