import Decompiler.High.Simplify.Sound
import Decompiler.High.Simplify.Reduction
import Decompiler.High.Simplify.Uses
import Decompiler.High.Simplify.Tuple
import Decompiler.High.Simplify.Reprice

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
  reductions : Reduction.Sites := {}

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

private def move? (uses : Usage.Census) (specialize : Bool) (i : Nat) (q : Scope) (w : Bool)
    (ns : List (Option Nat)) (rhs : Expr) (v : Expr) (checked : Code q rhs v) (body : Expr) :
    Option (Move q w ns rhs) :=
  match (generalizing := true) w,ns,rhs,v with
  | false,[some n],.meter (f::fs) e,.meter (g::gs) e' => do
    guard (Usage.allows uses specialize i e' n body)
    if ok : q.limit ≤ n ∧ simple n e = true ∧ simple n e' = true then
      return ⟨q.define n e',g::gs,by
        intro a b h
        cases checked with
        | extract h _ => have invalid := h.statement; contradiction
        | priced paid term => exact .omit ok.1 paid ok.2.1 ok.2.2 term h⟩
    else none
  | _,_,_,_ => none

private structure FlagMove (q : Scope) (w : Bool) (ns : List (Option Nat)) (body : Expr) where
  env : Scope
  rest : Expr
  valid : ∀ {a b out}, Code q a b → Code env rest out →
    Code q (.bind w ns a body) (.bind w ns b out)

/-- Keep the pair-producing operand and discard only the unpriced
    conversion used once in a zero test. The census controls size.
    The scope and execution checks establish correctness independently. -/
private def flagMove? (uses : Usage.Census) (i : Nat) (q : Scope) :
    (w : Bool) → (ns : List (Option Nat)) → (body : Expr) → Option (FlagMove q w ns body)
  | false,[some flag,none],.bind false [some n] (.apply "bool.word" [] [.var k]) rest => do
    let info ← uses[i]?
    guard (info.reads == 1 && !info.priced && info.budget > 0 && info.zeroTest.isSome)
    if ok : flag = k ∧ q.limit ≤ flag ∧ q.limit ≤ n then
      return ⟨q.withFlag flag n,rest,by
        intro a b out first body
        rw [← ok.1]
        exact .bindFlag ok.2.1 ok.2.2 first body⟩
    else none
  | _,_,_ => none

/-- A hook can replace a whole prefix, provided the remaining source
    and every admissible rewrite of its tail are accounted for. -/
structure Step (q : Scope) (src : Expr) where
  input : Expr
  next : Scope
  count : Nat
  wrap : Expr → Expr
  sound : ∀ {out}, Code next input out → Code q src (wrap out)

structure Strategy where
  uses : Usage.Census := #[]
  specialize : Bool := false
  outlining : Bool := false
  endpoint : Expr → Bool := fun _ => false
  replace : (q : Scope) → Nat → (e : Expr) → Option (Step q e) := fun _ _ _ => none

/-- Only shorten an outlined failure. Empty reverts and compact error
    frames already have dedicated syntax. Inspect through prices without
    moving any of them out of the failing arm. -/
private def revertsWithCall : Expr → Bool
  | .meter _ body => revertsWithCall body
  | .apply "revert" [] [.invoke ..] => true
  | _ => false

/-- The fixed codec can inline an unpriced conversion of a call flag
    into a branch condition. A short-circuit operator would expose a
    separate numeric temporary. Keep the branch for this direct use. -/
private def keepFlag : Bool → List (Option Nat) → Expr → Expr → Bool
  | false,[some n],.apply "bool.word" [] [.var _],.seq first _ => condition n first
  | _,_,_,_ => false
where
  condition (n : Nat) : Expr → Bool
    | .meter _ e => condition n e
    | .branch c _ _ => operand n c
    | _ => false
  operand (n : Nat) : Expr → Bool
    | .var i => i == n
    | .apply _ _ args => operands n args
    | _ => false
  operands (n : Nat) : List Expr → Bool
    | [] => false
    | a::as => operand n a || operands n as

private structure Statement (q : Scope) (source : Expr) where
  value : Expr
  edits : Edits
  valid : Discard q source value

/-- Only the head of a sequence may drop the passing unit. Outline the
    condition and failure once, in source order. A literal unit consumes
    no occurrence ordinal. Do not propagate this context into either arm. -/
private def statement (q : Scope) (go : Edits → (e : Expr) → Option (Result q e)) (st : Edits) :
    (e : Expr) → Option (Statement q e)
  | .meter fees e => do
    let ⟨bill,paid⟩ ← q.reprice? fees
    let t ← statement q go st e
    return ⟨.meter bill t.value,t.edits,.priced paid t.valid⟩
  | .branch c (.literal .unit) exit => do
    let test ← go st c
    let arm ← go test.edits exit
    if revertsWithCall arm.value then
      return ⟨.orElse test.value arm.value,arm.edits,.orElse test.valid arm.valid⟩
    return ⟨.branch test.value (.literal .unit) arm.value,arm.edits,
      .same (.branch test.valid (.literal .unit) arm.valid)⟩
  | .branch c exit (.literal .unit) => do
    let test ← go st c
    let arm ← go test.edits exit
    if revertsWithCall arm.value then
      return ⟨.andThen test.value arm.value,arm.edits,.andThen test.valid arm.valid⟩
    return ⟨.branch test.value arm.value (.literal .unit),arm.edits,
      .same (.branch test.valid arm.valid (.literal .unit))⟩
  | e => do
    let t ← go st e
    return ⟨t.value,t.edits,.same t.valid⟩

mutual
private def rewrite (plan : Strategy) :
    Nat → (q : Scope) → Edits → (e : Expr) → (keep : Bool := false) → Option (Result q e)
  | 0,_,_,_,_ => none
  | fuel+1,q,st,e,keep => do
    let last := plan.outlining && plan.endpoint e
    if plan.outlining && (Flow.meterInOperand e || last) then
      if let some edit := plan.replace q st.cursor e then
        let next := {cursor := st.cursor + edit.count, removed := st.cursor::st.removed : Edits}
        let t ← rewrite plan fuel edit.next next edit.input
        return ⟨edit.wrap t.value,t.edits,edit.sound t.valid⟩
    match (dependent := true) e with
    | .literal v => some ⟨.literal v,st,.literal v⟩
    | .var n => if ok : q.visible n then some ⟨q.read n,st,.var n ok⟩ else none
    | .buffer => some ⟨.buffer,st,.buffer⟩
    | .nextIter => some ⟨.nextIter,st,.nextIter⟩
    | .meter fees e => do
      let ⟨bill,paid⟩ ← q.reprice? fees
      let a ← rewrite plan fuel q st e
      return ⟨.meter bill a.value,a.edits,.priced paid a.valid⟩
    | .bind w ns rhs body => do
      let i := st.cursor
      -- The accepted right side and tuple contain no further binders.
      -- Record the single removal for the original fee and use paths.
      if !plan.outlining then
        if let some ⟨joined,proof⟩ := Tuple.combine? q w ns rhs body then
          return ⟨joined,{st with cursor := i+1, removed := i::st.removed},proof⟩
      let v ← rewrite plan fuel q {st with cursor := i+1} rhs
      if !plan.outlining then
        let j := v.edits.cursor
        if let some flag := flagMove? plan.uses j q w ns body then
          let advanced := {v.edits with cursor := j+1,removed := j::v.edits.removed}
          let t ← rewrite plan fuel flag.env advanced flag.rest
          return ⟨.bind w ns v.value t.value,t.edits,flag.valid v.valid t.valid⟩
      if let some move := move? plan.uses plan.specialize i q w ns rhs v.value v.valid body then
        let t ← rewrite plan fuel move.env {v.edits with removed := i::v.edits.removed} body
        return ⟨payFirst move.fees t.value,t.edits,move.valid t.valid⟩
      if ok : q.clear ns then
        let hold := plan.outlining && keepFlag w ns v.value body
        let t ← rewrite plan fuel (q.extend (ns.filterMap id)) v.edits body hold
        return ⟨.bind w ns v.value t.value,t.edits,.bind ok v.valid t.valid⟩
      else none
    | .assign n rhs => do
      if safe : q.limit ≤ n then
        let a ← rewrite plan fuel q st rhs
        return ⟨.assign n a.value,a.edits,.assign safe a.valid⟩
      else none
    | .setBuffer value => do
      let a ← rewrite plan fuel q st value
      return ⟨.setBuffer a.value,a.edits,.setBuffer a.valid⟩
    | .apply name fs es => do
      let st := if last then {st with cursor := st.cursor+1} else st
      let args ← rewriteList plan fuel q st es
      if plan.outlining || q.limit > 0 then
        let allWords := plan.outlining || plan.uses.size ≤ 96
        if let some ⟨v,ok⟩ := Reduction.constant? (fs := fs) name args.valid allWords then
          return ⟨v,args.edits,ok⟩
      if !plan.outlining && q.limit > 0 && (name == "==" || name == "!=" || name == "&" ||
            name == "+" || name == "-" || name == "cast") then
        if let some r := Reduction.apply? (name := name) (fs := fs) args.valid then
          let edits := {args.edits with
            reductions := args.edits.reductions.insert (st.cursor,r.source) r.shape}
          return ⟨r.value,edits,r.valid⟩
      return ⟨.apply name fs args.values,args.edits,.apply args.valid⟩
    | .tuple es => do
      let args ← rewriteList plan fuel q st es
      return ⟨.tuple args.values,args.edits,.tuple args.valid⟩
    | .seq a b => do
      let st := if plan.outlining then {st with cursor := st.cursor+1} else st
      if plan.outlining && !keep then
        let x ← statement q (fun s e => rewrite plan fuel q s e) st a
        let y ← rewrite plan fuel q x.edits b
        return ⟨.seq x.value y.value,y.edits,.discard x.valid y.valid⟩
      let x ← rewrite plan fuel q st a
      let y ← rewrite plan fuel q x.edits b
      return ⟨.seq x.value y.value,y.edits,.seq x.valid y.valid⟩
    | .branch c a b => do
      let test ← rewrite plan fuel q st c
      let x ← rewrite plan fuel q test.edits a
      let y ← rewrite plan fuel q x.edits b
      return ⟨.branch test.value x.value y.value,y.edits,.branch test.valid x.valid y.valid⟩
    | .andThen a b => do
      let x ← rewrite plan fuel q st a
      let y ← rewrite plan fuel q x.edits b
      return ⟨.andThen x.value y.value,y.edits,.andThen x.valid y.valid⟩
    | .orElse a b => do
      let x ← rewrite plan fuel q st a
      let y ← rewrite plan fuel q x.edits b
      return ⟨.orElse x.value y.value,y.edits,.orElse x.valid y.valid⟩
    | .whileDo c body => do
      let test ← rewrite plan fuel q st c
      let t ← rewrite plan fuel q test.edits body
      return ⟨.whileDo test.value t.value,t.edits,.whileLoop test.valid t.valid⟩
    | .loop ks body => do
      let t ← rewrite plan fuel q st body
      return ⟨.loop ks t.value,t.edits,.loop t.valid⟩
    | .exitLoop value => do
      let t ← rewrite plan fuel q st value
      return ⟨.exitLoop t.value,t.edits,.exitLoop t.valid⟩
    | _ => none
termination_by structural fuel => fuel

private def rewriteList (plan : Strategy) :
    Nat → (q : Scope) → Edits → (es : List Expr) → Option (Args q es)
  | 0,_,_,_ => none
  | _+1,_,st,[] => some ⟨[],st,.nil⟩
  | fuel+1,q,st,a::as => do
    let x ← rewrite plan fuel q st a
    let xs ← rewriteList plan fuel q x.edits as
    return ⟨x.value::xs.values,xs.edits,.cons x.valid xs.valid⟩
termination_by structural fuel => fuel
end

/-- The depth cap is a refusal criterion. Running out of this bound
    never becomes a language transition or a change in EVM behavior. -/
def applyPlan (plan : Strategy) (table : List Func) (body : Expr) :
    Option (Result {table,checkNames := plan.outlining} body) :=
  rewrite plan 1048576 {table,checkNames := plan.outlining} {} body

def optimize? (body : Expr) : Option (Result {} body) := do
  let uses := Usage.count body
  let out ← applyPlan {uses,specialize := Usage.specialize uses} [] body
  guard (!out.edits.removed.isEmpty && out.edits.cursor == uses.size)
  return out

def publish (e : Evidence) {table : List Func} {checkNames : Bool}
    (r : Result {table,checkNames} e.document.body) : Evidence :=
  ⟨e.source,{e.document with body := r.value, functions := table},preserve e.proof r.valid⟩

theorem published_program (e : Evidence) {table : List Func} {checkNames : Bool}
    (r : Result {table,checkNames} e.document.body) :
    (publish e r).source = e.source ∧ (publish e r).document.body = r.value ∧
    (publish e r).document.entryGas = e.document.entryGas ∧ (publish e r).document.code = e.document.code :=
  ⟨rfl,rfl,rfl,rfl⟩

end Decompiler.High.Simplify
