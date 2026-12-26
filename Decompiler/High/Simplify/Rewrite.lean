import Decompiler.High.Simplify.Sound
import Decompiler.High.Simplify.Uses

/-!
Join pure expressions across intervening statements. Each successful
result contains the derivation for that exact tree. The lexical ordinal
of each removal is also retained for mapping the original operation to
its price and its consuming expression. A failed check leaves the entire
original certified program available.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High DecompilerBase.Structured

structure Edits where
  cursor : Nat := 0
  removed : List Nat := []

structure Result (q : Scope) (source : Expr) where
  value : Expr
  edits : Edits
  valid : Code q source value

private structure Args (q : Scope) (source : List Expr) where
  values : List Expr
  edits : Edits
  valid : Codes q source values

private structure Move (q : Scope) (w : Bool) (ns : List (Option Nat)) (rhs : Expr) where
  env : Scope
  fees : List Fee
  valid : ∀ {a b}, Code env a b → Code q (.bind w ns rhs a) (payFirst fees b)

private def move? (uses : Usage.Census) (i : Nat) (q : Scope) (w : Bool)
    (ns : List (Option Nat)) (rhs : Expr) (v : Expr) (checked : Code q rhs v) :
    Option (Move q w ns rhs) :=
  match (generalizing := true) w,ns,rhs,v with
  | false,[some n],.meter (f::fs) e,.meter (g::gs) e' => do
    guard (Usage.allows uses i e')
    if ok : q.limit ≤ n ∧ simple n e = true ∧ simple n e' = true then
      return ⟨q.define n e',f::fs,by
        intro a b h
        cases checked with
        | meter paid term => exact .omit ok.1 paid ok.2.1 ok.2.2 term h⟩
    else none
  | _,_,_,_ => none

mutual
private def rewrite (uses : Usage.Census) (q : Scope) (st : Edits) :
    (e : Expr) → Option (Result q e)
  | .literal v => some ⟨.literal v,st,.literal v⟩
  | .var n => some ⟨q.read n,st,.var n⟩
  | .buffer => some ⟨.buffer,st,.buffer⟩
  | .nextIter => some ⟨.nextIter,st,.nextIter⟩
  | .meter fees e => do
    if yes : fees.all q.keepFee then
      let a ← rewrite uses q st e
      return ⟨.meter fees a.value,a.edits,.meter yes a.valid⟩
    else none
  | .bind w ns rhs body => do
    let i := st.cursor
    let v ← rewrite uses q {st with cursor := i+1} rhs
    if let some plan := move? uses i q w ns rhs v.value v.valid then
      let t ← rewrite uses plan.env {v.edits with removed := i::v.edits.removed} body
      return ⟨payFirst plan.fees t.value,t.edits,plan.valid t.valid⟩
    if ok : q.clear ns then
      let t ← rewrite uses q v.edits body
      return ⟨.bind w ns v.value t.value,t.edits,.bind ok v.valid t.valid⟩
    else none
  | .assign n rhs => do
    if safe : q.limit ≤ n then
      let a ← rewrite uses q st rhs
      return ⟨.assign n a.value,a.edits,.assign safe a.valid⟩
    else none
  | .setBuffer value => do
    let a ← rewrite uses q st value
    return ⟨.setBuffer a.value,a.edits,.setBuffer a.valid⟩
  | .apply name fs es => do
    let args ← rewriteList uses q st es
    return ⟨.apply name fs args.values,args.edits,.apply args.valid⟩
  | .tuple es => do
    let args ← rewriteList uses q st es
    return ⟨.tuple args.values,args.edits,.tuple args.valid⟩
  | .seq a b => do
    let x ← rewrite uses q st a
    let y ← rewrite uses q x.edits b
    return ⟨.seq x.value y.value,y.edits,.seq x.valid y.valid⟩
  | .branch c a b => do
    let test ← rewrite uses q st c
    let x ← rewrite uses q test.edits a
    let y ← rewrite uses q x.edits b
    return ⟨.branch test.value x.value y.value,y.edits,.branch test.valid x.valid y.valid⟩
  | .andThen a b => do
    let x ← rewrite uses q st a
    let y ← rewrite uses q x.edits b
    return ⟨.andThen x.value y.value,y.edits,.andThen x.valid y.valid⟩
  | .orElse a b => do
    let x ← rewrite uses q st a
    let y ← rewrite uses q x.edits b
    return ⟨.orElse x.value y.value,y.edits,.orElse x.valid y.valid⟩
  | .loop ks body => do
    let t ← rewrite uses q st body
    return ⟨.loop ks t.value,t.edits,.loop t.valid⟩
  | .exitLoop value => do
    let t ← rewrite uses q st value
    return ⟨.exitLoop t.value,t.edits,.exitLoop t.valid⟩
  | _ => none
termination_by structural e => e

private def rewriteList (uses : Usage.Census) (q : Scope) (st : Edits) :
    (es : List Expr) → Option (Args q es)
  | [] => some ⟨[],st,.nil⟩
  | a::as => do
    let x ← rewrite uses q st a
    let xs ← rewriteList uses q x.edits as
    return ⟨x.value::xs.values,xs.edits,.cons x.valid xs.valid⟩
termination_by structural es => es
end

def optimize? (body : Expr) : Option (Result {} body) := do
  let uses := Usage.count body
  let out ← rewrite uses {} {} body
  guard (!out.edits.removed.isEmpty && out.edits.cursor == uses.size)
  return out

def publish (e : Evidence) (r : Result {} e.document.body) : Evidence :=
  ⟨e.source,{e.document with body := r.value},preserve e.proof r.valid⟩

theorem published_program (e : Evidence) (r : Result {} e.document.body) :
    (publish e r).source = e.source ∧ (publish e r).document.body = r.value ∧
    (publish e r).document.entryGas = e.document.entryGas ∧ (publish e r).document.code = e.document.code :=
  ⟨rfl,rfl,rfl,rfl⟩

end Decompiler.High.Simplify
