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

def replace (plan : Plan) (q : Simplify.Scope) (i : Nat) (e : Expr) : Option (Simplify.Step q e) := do
  let site ← plan.sites[i]?
  let first ← readLine e
  let rest ← readLines first.tail (site.count-1)
  let r ← recipe? q first.line rest.lines site.inputs site.live
  let ⟨f,checked⟩ ← declared? r site.function
  return ⟨rest.tail,r.outputs.next,site.count,r.use f.name,by
    intro out h
    have original : block (first.line::rest.lines) rest.tail = e := by
      change first.line.wrap (block rest.lines rest.tail) = e
      rw [rest.same,first.same]
    exact Eq.mp (congrArg (fun input => Simplify.Code q input (r.use f.name out)) original)
      (.extract (share r checked rest.tail out) h)⟩

def Plan.apply? (plan : Plan) (body : Expr) :
    Option (Simplify.Result {table := plan.functions} body) :=
  Simplify.applyPlan {outlining := true,replace := replace plan} plan.functions body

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
