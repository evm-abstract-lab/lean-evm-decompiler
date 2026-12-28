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

private def chooseCall (q : Simplify.Scope) (site : Use) (e : Expr) :
    Option {t : Expr // Simplify.Code q e t} := do
  let ns := site.inputs
  let ⟨f,found⟩ ← (q.table.find? (·.name == site.function)).attach
  let image := f.params.head?.any (fun p => p.2 == .bytes)
  let ⟨body,result⟩ ← Selection.lower image (Selection.root image ns) e
  if ok : q.table ≠ [] ∧ q.subst.isEmpty = true ∧ (∀ n ∈ ns, q.visible n = true) ∧
      f.name = site.function ∧ f.params.map Prod.fst = Selection.indices image ns ∧ f.body = body then
    return ⟨.invoke f.name (Selection.actuals image ns),by
      obtain ⟨active,clean,known,identity,params,same⟩ := ok
      have chosen : Selection.Selects image (Selection.root image ns) e f.body := same.symm ▸ result
      have lookup : q.table.find? (·.name == f.name) = some f := by rw [identity]; exact found
      exact .extract (Selection.share chosen active clean known lookup params _ _) (.literal .unit)⟩
  else none

private def selectedRhs (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option {t : Expr // Simplify.Code q e t}
  | .meter fs body => do
    let ⟨v,code⟩ ← chooseCall q site body
    if paid : fs.all q.keepFee then return ⟨.meter fs v,.meter paid code⟩
    else none
  | e => chooseCall q site e

private def selectAt (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false names rhs body => do
    let ⟨out,code⟩ ← selectedRhs q site rhs
    if ok : q.clear names then
      return ⟨body,q.extend (names.filterMap id),site.count,Expr.bind false names out,
        fun tail => .bind ok code tail⟩
    else none
  | _ => none

def replace (plan : Plan) (q : Simplify.Scope) (i : Nat) (e : Expr) : Option (Simplify.Step q e) := do
  let site ← plan.sites[i]?
  if site.form == .selection then return ← selectAt q site e
  if site.form == .forwarded then
    let .bind false [some n] rhs tail := e | none
    let p ← Forwarded.parse? n rhs tail
    let id := site.function
    if ok : Forwarded.source p = e ∧ q.table ≠ [] ∧ q.subst.isEmpty = true ∧
        p.front.all q.keepFee = true ∧
        q.table.find? (·.name == id) = some (Forwarded.declaration id p.costs) then
      return ⟨.literal .unit,Forwarded.next q p,1,fun _ => Forwarded.replacement p id,by
        intro v h
        rw [← ok.1]
        exact .extract (Forwarded.share p id ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 _ v) h⟩
    else none
  if site.form == .packing then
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
  let ending ← if site.form == .payload then Ending.parse? rest.tail |>.map some else some none
  let ⟨f,found⟩ ← (q.table.find? (·.name == site.function)).attach
  let image := f.params.head?.any (fun p => p.2 == .bytes)
  let r ← recipe? q first.line rest.lines (Parameters.ofList image site.inputs) site.live ending
  let ⟨checked⟩ ← declared? r site.function f found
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
    Option (Simplify.Result {table := plan.functions,checkNames := true} body) :=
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
