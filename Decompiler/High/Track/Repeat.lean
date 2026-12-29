import Decompiler.High.Track.RepeatScan

/-! A local pass for duplicated guards, including those inside loops.
    Facts start afresh at each interval. No assumption about a previous
    iteration is required at a backedge. -/
namespace Decompiler.High.Track.Repeat
open EvmLang.High Simplify
open DecompilerBase.Structured (Evidence)
open Decisions (History)
open private valuesKeepFee from Decompiler.High.Track.RepeatValues

private theorem bind {e f u v : EvmLang.High.Expr} {w ns} (first : Code {} e f) (tail : Code {} u v) :
    Code {} (.bind w ns e u) (.bind w ns f v) := by
  apply Code.bind _ first tail
  simp [Scope.clear,List.all_eq_true]

private theorem meter {e f : EvmLang.High.Expr} {fs} (part : Code {} e f) :
    Code {} (.meter fs e) (.meter fs f) :=
  .meter (List.all_eq_true.mpr (fun g _ => valuesKeepFee g)) part

mutual
private def unchanged : (e : EvmLang.High.Expr) → Option (PLift (Code {} e e))
  | .literal v => some ⟨.literal v⟩
  | .var n => some ⟨by simpa [Scope.read] using (Code.var (q := {}) n rfl)⟩
  | .buffer => some ⟨.buffer⟩
  | .nextIter => some ⟨.nextIter⟩
  | .apply _ _ es => do return ⟨.apply (← terms es).down⟩
  | .tuple es => do return ⟨.tuple (← terms es).down⟩
  | .setBuffer e => do return ⟨.setBuffer (← unchanged e).down⟩
  | .exitLoop e => do return ⟨.exitLoop (← unchanged e).down⟩
  | .assign n e => do return ⟨.assign (Nat.zero_le n) (← unchanged e).down⟩
  | .meter _ e => do return ⟨meter (← unchanged e).down⟩
  | .bind _ _ x y => do return ⟨bind (← unchanged x).down (← unchanged y).down⟩
  | .seq x y => do return ⟨.seq (← unchanged x).down (← unchanged y).down⟩
  | .branch c x y => do return ⟨.branch (← unchanged c).down (← unchanged x).down (← unchanged y).down⟩
  | .andThen x y => do return ⟨.andThen (← unchanged x).down (← unchanged y).down⟩
  | .orElse x y => do return ⟨.orElse (← unchanged x).down (← unchanged y).down⟩
  | .whileDo c e => do return ⟨.whileLoop (← unchanged c).down (← unchanged e).down⟩
  | .loop _ e => do return ⟨.loop (← unchanged e).down⟩
  | _ => none
termination_by structural e => e

private def terms : (es : List EvmLang.High.Expr) → Option (PLift (Codes {} es es))
  | [] => some ⟨.nil⟩
  | e::es => do return ⟨.cons (← unchanged e).down (← terms es).down⟩
termination_by structural es => es
end

structure Edit (source : EvmLang.High.Expr) where
  body : EvmLang.High.Expr
  history : History
  valid : Code {} source body

private def keep (e : EvmLang.High.Expr) : Option (Edit e) := do
  let h ← unchanged e
  return ⟨e,.same,h.down⟩

private def children (go : (e : EvmLang.High.Expr) → Option (Edit e)) : (e : EvmLang.High.Expr) → Option (Edit e)
  | .bind w ns a b => do
    let first ← go a
    let rest ← go b
    return ⟨.bind w ns first.body rest.body,Decisions.joined false first.history rest.history,
      bind first.valid rest.valid⟩
  | .seq a b => do
    let first ← go a
    let rest ← go b
    return ⟨.seq first.body rest.body,Decisions.joined false first.history rest.history,
      .seq first.valid rest.valid⟩
  | .branch c a b => do
    let test ← unchanged c
    let yes ← go a
    let no ← go b
    return ⟨.branch c yes.body no.body,Decisions.joined true yes.history no.history,
      .branch test.down yes.valid no.valid⟩
  | .meter fs e => do
    let t ← go e
    return ⟨.meter fs t.body,Decisions.metered fs t.history,meter t.valid⟩
  | .loop ks e => do
    let t ← go e
    return ⟨.loop ks t.body,if t.history.changed then .inside t.history else .same,.loop t.valid⟩
  | e => keep e

private def visit : Nat → (e : EvmLang.High.Expr) → Option (Edit e)
  | 0,e => keep e
  | fuel+1,e => do
    if let some part := scan? e then
      let tail ← visit fuel part.tail
      return ⟨part.wrap tail.body,part.history tail.history,.extract (part.verified tail.body) tail.valid⟩
    children (visit fuel) e

def optimize? (e : EvmLang.High.Expr) : Option (Edit e) := do
  let change ← visit 1024 e
  guard change.history.changed
  return change

def publish (e : Evidence) (edit : Edit e.document.body) : Evidence :=
  ⟨e.source,{e.document with body := edit.body,functions := []},
    Simplify.preserve (functions := []) (checkNames := false) e.proof edit.valid⟩

end Decompiler.High.Track.Repeat
