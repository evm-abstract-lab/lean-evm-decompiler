import Decompiler.High.Outline.Search
import Decompiler.High.Simplify.Rewrite

namespace Decompiler.High.Outline
open EvmLang EvmLang.High DecompilerBase.Structured

/-- A witness for the exact source prefix, constructed without ever
    comparing or copying the remaining program. -/
structure First (e : Expr) where
  line : Line
  tail : Expr
  same : line.wrap tail = e

def readLine : (e : Expr) → Option (First e)
  | .bind false [some n] (.meter (f::fs) v) b =>
    some ⟨⟨some n,f::fs,v⟩,b,rfl⟩
  | .bind false [some n] v b => some ⟨⟨some n,[],v⟩,b,rfl⟩
  | .seq (.meter (f::fs) (.setBuffer v)) b => some ⟨⟨none,f::fs,v⟩,b,rfl⟩
  | .seq (.setBuffer v) b => some ⟨⟨none,[],v⟩,b,rfl⟩
  | _ => none

structure Prefix (e : Expr) where
  lines : List Line
  tail : Expr
  same : block lines tail = e

def readLines (e : Expr) : Nat → Option (Prefix e)
  | 0 => some ⟨[],e,rfl⟩
  | n+1 => do
    let first ← readLine e
    let rest ← readLines first.tail n
    return ⟨first.line::rest.lines,rest.tail,by
      change first.line.wrap (block rest.lines rest.tail) = e
      rw [rest.same,first.same]⟩

/-- At a terminal handoff the primitive has already consumed the
    entire suffix. No new caller statement is emitted for the unit
    remainder. Regular calls reuse the existing tail by construction. -/
private def remainder {q ls names} (out : Delivery q ls names) (suffix : Expr) :
    Option {e : Expr // out.source e = suffix} :=
  match out with
  | .values _ | .image .. => some ⟨suffix,rfl⟩
  | .payload p .. =>
    if exactTail : p.src.source = suffix then some ⟨.literal .unit,exactTail⟩ else none

def replace (plan : Plan) (q : Simplify.Scope) (i : Nat) (e : Expr) : Option (Simplify.Step q e) := do
  let site ← plan.sites[i]?
  if site.count == 1 then
    let p ← Packing.parse? e
    let id := site.function
    if ok : p.source = e ∧ Simplify.unaryOutput p.name [] = false ∧
        q.table.find? (·.name == id) = some (Packing.declaration id p.bytes) then
      return ⟨.literal .unit,q,1,fun _ => p.replacement id,by
        intro v h
        rw [← ok.1]
        exact .extract (p.share id ok.2.1 ok.2.2 _ v) h⟩
    else none
  let first ← readLine e
  let rest ← readLines first.tail (site.count-1)
  let ending ← if site.terminal then Ending.parse? rest.tail |>.map some else some none
  let r ← recipe? q first.line rest.lines site.inputs site.live ending
  let ⟨f,checked⟩ ← declared? r site.function
  let ⟨suffix,matched⟩ ← remainder r.outputs rest.tail
  return ⟨suffix,r.outputs.next,site.count,r.use f.name,by
    intro out h
    have original : block (first.line::rest.lines) (r.outputs.source suffix) = e := by
      rw [matched]
      change first.line.wrap (block rest.lines rest.tail) = e
      rw [rest.same,first.same]
    exact Eq.mp (congrArg (fun input => Simplify.Code q input (r.use f.name out)) original)
      (.extract (share r checked suffix out) h)⟩

def Plan.apply? (plan : Plan) (body : Expr) :
    Option (Simplify.Result {table := plan.functions} body) :=
  Simplify.applyPlan {
    outlining := true
    endpoint := fun e => (Packing.parse? e).isSome
    replace := replace plan} plan.functions body

structure Result where
  evidence : Evidence
  calls : List Use
  typed : evidence.document.valid = true

def apply? (e : Evidence) (plan : Plan) : Option Result := do
  guard (!plan.functions.isEmpty)
  let r ← plan.apply? e.document.body
  let calls ← r.edits.removed.reverse.mapM (fun i => plan.sites[i]?)
  guard (calls.length == plan.sites.size)
  let candidate := Simplify.publish e r
  if ok : candidate.document.valid then return ⟨candidate,calls,ok⟩
  else none

def optimize? (e : Evidence) : Option Result :=
  apply? e (Search.search e.document.body)

end Decompiler.High.Outline
