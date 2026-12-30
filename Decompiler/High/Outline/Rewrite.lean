import Decompiler.High.ExactMatch
import Decompiler.High.Images
import Decompiler.High.Outline.Fusion
import Decompiler.High.Outline.NestedPlan
import Decompiler.High.Outline.GuardedPlan
import Decompiler.High.Outline.ImageChainPlan
import Decompiler.High.Outline.ChoiceShare
import Decompiler.High.Outline.WordShare
import Decompiler.High.Outline.IndexShare
import Decompiler.High.Outline.IndexImage
import Decompiler.High.Outline.IndexInner
import Decompiler.High.Outline.WordOuter
import Decompiler.High.Outline.ReplyShare
import Decompiler.High.Outline.AccountCheck
import Decompiler.High.Outline.CheckedDirect
import Decompiler.High.Simplify.Rewrite
import Decompiler.High.Outline.GuardLast

namespace Decompiler.High.Outline
open EvmLang EvmLang.High DecompilerBase.Structured
local notation "Expr" => EvmLang.High.Expr

local instance : DecidableEq Expr := ExactMatch.expression
local instance : DecidableEq Func := ExactMatch.declaration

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

private def available? (q : Simplify.Scope) (j : Nat) :=
  (List.range (min j 32)).findSome? fun i =>
    let n := j-1-i
    if q.visible n || q.reserved.contains n then none else some n

private def copyImage (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false [some j,some k,some l] (.meter fees e) u => do
    let p ← WordLoop.parse? e
    let id := site.function
    if ok : k = j+1 ∧ l = j+2 ∧ p.source = e ∧ q.table ≠ [] ∧ q.subst.isEmpty = true ∧
        p.safe q = true ∧ fees.all q.keepFee = true ∧
        q.table.find? (·.name == id) = some (WordLoop.imageDecl id p.template) then
      return ⟨u,WordLoop.hidden q j,site.count,p.imageUse id fees,by
        intro v more
        obtain ⟨rfl,rfl,original,active,clean,safe,bill,found⟩ := ok
        rw [← original]
        exact .extract (p.imageOnly id j fees active clean safe bill found u v) more⟩
    else none
  | _ => none

private def copyWithSuffix (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false [some j,some k,some l] (.meter fees e) body => do
    let p ← WordLoop.parse? e
    let rest ← readLines body (site.count-8)
    let post ← WordLoop.suffix? q j p.args rest.lines site.live (site.form == .wordWindow)
    let id := site.function
    if ok : k = j+1 ∧ l = j+2 ∧ p.source = e ∧ q.table ≠ [] ∧ q.subst.isEmpty = true ∧
        p.safe q = true ∧ fees.all q.keepFee = true ∧
        q.table.find? (·.name == id) =
          some (WordLoop.extended id p.template (WordLoop.resultsTy post.results.live) post.tail) then
      return ⟨rest.tail,post.results.next,site.count,post.invoke (p := p) id fees,by
        intro v more
        obtain ⟨rfl,rfl,original,active,clean,safe,bill,found⟩ := ok
        have old := post.share (p := p) id fees active clean safe bill found rest.tail v
        rw [original,rest.same] at old
        exact .extract old more⟩
    else none
  | _ => none

private def directIndex (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false [some j] (.meter fees e) tail => do
    let ⟨p,same⟩ ← IndexLoop.parse? e
    let ns := site.inputs
    let id := site.function
    let plan ← IndexLoop.lower? p ns
    if ok : q.table ≠ [] ∧ q.subst.isEmpty = true ∧
        (∀ n ∈ ns, q.visible n = true) ∧ fees.all q.keepFee = true ∧
        q.table.find? (·.name == id) = some (plan.declaration id (site.form != .indexImage)) then
      if single : (site.form != .indexImage) = false then
        return ⟨tail,ScopeAfter q [j] [],site.count,IndexLoop.commit ns id fees,by
          intro v more
          obtain ⟨active,clean,known,bill,found⟩ := ok
          rw [single] at found
          rw [← same]
          exact .extract (plan.imageOnly id j fees active clean known bill found tail v) more⟩
      else
        have pair : (site.form != .indexImage) = true := by simpa using single
        if site.live.isEmpty then
          return ⟨tail,ScopeAfter q [j] [],site.count,IndexLoop.dropped ns id j fees,by
            intro v more
            obtain ⟨active,clean,known,bill,found⟩ := ok
            rw [pair] at found
            rw [← same]
            exact .extract (plan.discard id j fees active clean known bill found tail v) more⟩
        let tmp ← available? q j
        if gap : tmp < j ∧ q.visible tmp = false ∧ q.clear [some j] = true then
          return ⟨tail,IndexLoop.nextScope q j tmp,site.count,IndexLoop.caller ns id j tmp fees,by
            intro v more
            obtain ⟨active,clean,known,bill,found⟩ := ok
            rw [pair] at found
            rw [← same]
            exact .extract (plan.direct id j tmp fees gap.1 gap.2.1 gap.2.2 active clean known bill found tail v) more⟩
        else none
    else none
  | _ => none

/-- Reuse a hole in the lexical numbering below the results. The
    image can then be installed without introducing a nested block.
    With no such name the call uses a local installation instead. -/
private def directCopy (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false [some j,some k,some l] (.meter fees e) tail => do
    let p ← WordLoop.parse? e
    let id := site.function
    let tmp ← available? q j
    if ok : k = j+1 ∧ l = j+2 ∧ p.source = e ∧ tmp < j ∧ q.visible tmp = false ∧
        q.clear (WordLoop.names j) = true ∧ q.table ≠ [] ∧ q.subst.isEmpty = true ∧
        p.safe q = true ∧ fees.all q.keepFee = true ∧
        q.table.find? (·.name == id) = some (WordLoop.declaration id p.template) then
      return ⟨tail,WordLoop.outerNext q j tmp,site.count,p.outerArg id j tmp fees,by
        intro v more
        obtain ⟨rfl,rfl,body,small,hidden,clear,active,clean,safe,bill,found⟩ := ok
        rw [← body]
        exact .extract (p.shareOuterArg id j tmp fees small hidden clear active clean safe bill found tail v) more⟩
    else none
  | _ => none

/-- Check the two immutable bindings independently of the continuation.
    The length name becomes the local image and cannot be read later. -/
private def replaceReply (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false [some n] first (.bind false ns second tail) => do
    let ⟨p,matched⟩ ← (ReplyBuffer.parse? n first second).attach
    let id := site.function
    if ok : ns = ReplyBuffer.oldNames n ∧ q.tracks = true ∧ q.subst.isEmpty = true ∧
        p.prefixFees.all q.keepFee = true ∧
        q.table.find? (·.name == id) = some (ReplyBuffer.declaration id p.costs) then
      return ⟨tail,p.next q,site.count,p.call id,by
        intro v more
        obtain ⟨rfl,active,clean,bills,decl⟩ := ok
        rw [← ReplyBuffer.parsed matched tail]
        exact .extract (p.share id active clean bills decl tail v) more⟩
    else none
  | _ => none

/-- The direct and locally installed decoders must point to exactly the
    same proved decision and capture precisely its free variables. -/
private structure Decoder (q : Simplify.Scope) (ns : List Nat) (e : Expr) where
  f : Func
  image : Bool
  code : Checked.Choice image (Selection.root image ns) e f.body
  active : q.table ≠ []
  clean : q.subst.isEmpty = true
  known : ∀ n ∈ ns, q.visible n = true
  found : q.table.find? (·.name == f.name) = some f
  params : f.params.map Prod.fst = Selection.indices image ns

private def decoder? (q : Simplify.Scope) (site : Use) (e : Expr) :
    Option (Decoder q site.inputs e) := do
  let ns := site.inputs
  let ⟨f,found⟩ ← (q.table.find? (·.name == site.function)).attach
  let image := f.params.head?.any (fun p => p.2 == .bytes)
  let ⟨body,result⟩ ← Checked.lower image (Selection.root image ns) e
  if ok : q.table ≠ [] ∧ q.subst.isEmpty = true ∧ (∀ n ∈ ns, q.visible n = true) ∧
      f.name = site.function ∧ f.params.map Prod.fst = Selection.indices image ns ∧ f.body = body then
    let ⟨active,clean,known,identity,params,same⟩ := ok
    have chosen : Checked.Choice image (Selection.root image ns) e f.body := same.symm ▸ result
    return ⟨f,image,chosen,active,clean,known,by rw [identity]; exact found,params⟩
  else none

private def directChecked (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false [some j] (.meter (g::gs) e) u => do
    let tmp ← available? q j
    let decoder ← decoder? q site e
    let ns := site.inputs
    let fees := g::gs
    if ok : tmp < j ∧ q.visible tmp = false ∧ q.clear [some j] = true ∧
        Selection.actuals decoder.image ns ≠ [] ∧ fees.all q.keepFee = true then
      return ⟨u,ScopeAfter q [j,tmp] [j],site.count,
        Checked.direct decoder.image ns decoder.f.name j tmp fees,by
          intro v more
          obtain ⟨small,hidden,clear,inputs,bill⟩ := ok
          exact .extract (Checked.shareDirect j tmp fees decoder.code decoder.active decoder.clean
            decoder.known decoder.found decoder.params small hidden clear inputs bill u v) more⟩
    else none
  | _ => none

private def chooseCall (q : Simplify.Scope) (site : Use) (name : Nat) (e : Expr) :
    Option {t : Expr // Simplify.Code q e t} := do
  if site.form == .indexLoop then
    let ⟨p,same⟩ ← IndexLoop.parse? e
    let ns := site.inputs
    let id := site.function
    let plan ← IndexLoop.lower? p ns
    if ok : q.table ≠ [] ∧ q.subst.isEmpty = true ∧ (∀ n ∈ ns, q.visible n = true) ∧
        q.table.find? (·.name == id) = some (plan.declaration id) then
      return ⟨IndexLoop.inside p.index id ns,by
        obtain ⟨active,clean,known,found⟩ := ok
        rw [← same]
        exact .extract (plan.share id active clean known found _ _) (.literal .unit)⟩
    else none
  if site.form == .wordLoop then
    let p ← WordLoop.parse? e
    let id := site.function
    if ok : p.source = e ∧ p.safe q = true ∧
        q.table.find? (·.name == id) = some (WordLoop.declaration id p.template) then
      return ⟨p.call id,by
        rw [← ok.1]
        exact .extract (p.share id ok.2.1 ok.2.2 _ _) (.literal .unit)⟩
    else none
  let ns := site.inputs
  if site.form == .checked then
    let t ← decoder? q site e
    let temp := ns.foldl max name + 1
    return ⟨Checked.receive temp (.invoke t.f.name (Selection.actuals t.image ns)),
      .extract (Checked.share temp t.code t.active t.clean t.known t.found t.params _ _) (.literal .unit)⟩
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

private def selectedRhs (q : Simplify.Scope) (site : Use) (name : Nat) :
    (e : Expr) → Option {t : Expr // Simplify.Code q e t}
  | .meter fs body => do
    let ⟨v,code⟩ ← chooseCall q site name body
    if paid : fs.all q.keepFee then return ⟨.meter fs v,.meter paid code⟩
    else none
  | e => chooseCall q site name e

private def selectAt (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false names rhs body => do
    let ⟨out,code⟩ ← selectedRhs q site ((names.filterMap id).headD 0) rhs
    if ok : q.clear names then
      return ⟨body,q.extend (names.filterMap id),site.count,EvmLang.High.Expr.bind false names out,
        fun tail => .bind ok code tail⟩
    else none
  | _ => none

private def checkAt (q : Simplify.Scope) (e : Expr) : Option (Simplify.Step q e) := do
  let m ← AccountCheck.parse? e
  if ok : m.site.safe q then
    return ⟨m.tail,m.site.next q,2,m.site.replacement,fun {v} h => .extract (m.share ok v) h⟩
  else none

private def imageStep (q : Simplify.Scope) (site : Use) (out : ImageChoice.Destination)
    (fees : List Fee) (e u : Expr) : Option (Simplify.Step q (out.source (Meters fees e) u)) := do
  let ⟨p,same⟩ ← ImageChoice.parse? out.count e
  let ns := site.inputs
  let c ← ImageChoice.compile p ns
  let ⟨f,found⟩ ← (q.table.find? (·.name == site.function)).attach
  if ok : p.span = site.count ∧ q.table ≠ [] ∧ q.subst.isEmpty = true ∧
      out.count = p.yes.values.length ∧ out.count = p.no.values.length ∧
      (∀ n ∈ ns, q.visible n = true) ∧ fees.all q.keepFee = true ∧ f.name = site.function ∧
      f.params.map Prod.fst = 0 :: List.range' 1 ns.length ∧ f.body = c.body then
    return ⟨u,out.next q,site.count,out.install (call f.name fees .buffer ns),by
      intro v tail
      obtain ⟨_,active,clean,yes,no,known,bill,name,slots,body⟩ := ok
      have lookup : q.table.find? (·.name == f.name) = some f := by rw [name]; exact found
      rw [← same]
      exact .extract (c.share out active clean yes no known bill lookup slots body u v) tail⟩
  else none

private def imageRhs (q : Simplify.Scope) (site : Use) (out : ImageChoice.Destination)
    (u : Expr) : (e : Expr) → Option (Simplify.Step q (out.source e u))
  | .meter (f::fs) e => imageStep q site out (f::fs) e u
  | e => imageStep q site out [] e u

/-- Keep the original binding around a private installation if no
    free name is available below it. The extra slot cannot collide
    with the results being reloaded. -/
private def imageTuple (q : Simplify.Scope) (site : Use) (ns : List Nat) (rhs tail : Expr)
    (nonempty : ns ≠ []) (distinct : ns.Nodup) :
    Option (Simplify.Step q (.bind false (ns.map some) rhs tail)) := do
  if let some tmp := available? q (ns.headD 0) then
    if free : tmp ∉ ns then return ← imageRhs q site (.values ns tmp nonempty free) tail rhs
  let tmp := ns.max nonempty + 1
  have free : tmp ∉ ns := fun hit => Nat.not_succ_le_self _ (List.le_max_of_mem hit)
  imageRhs q site (.nested ns tmp nonempty free distinct) tail rhs

private def imageAt (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .seq e u => do
    guard site.live.isEmpty
    imageRhs q site .update u e
  | .bind false names rhs tail => do
    let ns := site.live
    if ok : ns.map some = names ∧ ns ≠ [] ∧ ns.Nodup then
      let step ← imageTuple q site ns rhs tail ok.2.1 ok.2.2
      return ⟨step.input,step.next,step.count,step.wrap,by
        intro v rest
        exact Eq.mp (congrArg (fun names =>
          Simplify.Code q (.bind false names rhs tail) (step.wrap v)) ok.1) (step.sound rest)⟩
    else none
  | _ => none

private def readPair (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false [some n] (.meter (f::fs) rhs) (.bind false [some k] (.meter gs second) u) => do
    let ⟨p,first⟩ ← WordRead.offset? rhs
    let ⟨r,last⟩ ← WordRead.offset? second
    let id := site.function
    if ok : gs = ReadPair.fees (.const r.toNat) ∧ n ≠ k ∧ q.table ≠ [] ∧
        q.subst.isEmpty = true ∧ (f::fs).all q.keepFee = true ∧
        q.table.find? (·.name == id) = some (ReadPair.declaration id) then
      return ⟨u,ScopeAfter q [k,n] [n,k],2,ReadPair.replacement n k id (f::fs) p r,by
        intro v tail
        obtain ⟨price,distinct,active,clean,bill,found⟩ := ok
        rw [← first,← last,price]
        exact .extract (ReadPair.share active clean bill found distinct p r u v) tail⟩
    else none
  | _ => none

private def literalRead (q : Simplify.Scope) (site : Use) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false [some n] (.meter (f::fs) rhs) u => do
    let ⟨addr,same⟩ ← WordRead.offset? rhs
    let id := site.function
    if ok : q.table ≠ [] ∧ q.subst.isEmpty = true ∧ (f::fs).all q.keepFee = true ∧
        q.table.find? (·.name == id) = some (WordRead.declaration id) then
      return ⟨u,ScopeAfter q [n] [n],1,WordRead.replacement n id (f::fs) addr,by
        intro v tail
        rw [← same]
        exact .extract (WordRead.share ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 n addr u v) tail⟩
    else none
  | _ => none

private def guardedAt (q : Simplify.Scope) (site : Use) (err : Nat) :
    (e : Expr) → Option (Simplify.Step q e)
  | .seq a (.bind false names decision (.seq b u)) => do
    let n::ns := site.inputs | none
    let ⟨p,same⟩ ← Guarded.parse? a names decision b
    let c ← Guarded.compile p (n::ns)
    let gate := site.function
    if ok : p.span = site.count ∧ (∀ i ∈ n::ns, i ∉ p.slots.ids) ∧
        q.table ≠ [] ∧ q.subst.isEmpty = true ∧ (∀ i ∈ n::ns, q.visible i = true) ∧
        p.prefixFees.all q.keepFee = true ∧
        q.table.find? (·.name == gate) = some (c.gate gate) ∧
        q.table.find? (·.name == err) = some (c.errors err) then
      return ⟨u,p.slots.next q,site.count,p.use gate err n ns,by
        intro v tail
        obtain ⟨_,stable,active,clean,known,bill,test,error⟩ := ok
        exact Eq.mp (congrArg (fun body =>
          Simplify.Code q body (p.use gate err n ns v)) (same u))
          (.extract (c.share active clean stable known bill test error u v) tail)⟩
    else none
  | _ => none

private def imageChainAt (q : Simplify.Scope) (site : Use) (width : Nat)
    (e : Expr) : Option (Simplify.Step q e) := do
  let first ← readLine e
  let head ← readLines first.tail (width-1)
  match eq : head.tail with
  | .bind false names (.meter (price::prices) raw) body =>
    let some a::more := names | none
    let ⟨choice,matched⟩ ← ImageChoice.parse? names.length raw
    let rest ← readLines body (site.count-width-choice.span)
    let p : ImageChain.Site := ⟨first.line,head.lines,a,more.head?.join,price::prices,choice,rest.lines⟩
    let c ← ImageChain.compile p site.inputs
    let r ← ImageChain.results? q p c.join.tail.finalNames site.live
    let ⟨f,found⟩ ← (q.table.find? (·.name == site.function)).attach
    if ok : p.slots = names ∧ p.span = site.count ∧ (∀ n ∈ site.inputs, q.visible n = true) ∧
        p.first.fees.all q.keepFee = true ∧ f.name = site.function ∧
        f.params.map Prod.fst = 0 :: List.range' 1 site.inputs.length ∧ f.body = c.body r.ids then
      return ⟨rest.tail,r.next,site.count,r.use f.name site.inputs,by
        intro out h
        obtain ⟨slots,_,known,bill,identity,params,same⟩ := ok
        have original : p.source rest.tail = e := by
          change first.line.wrap (block head.lines (.bind false p.slots
            (.meter (price::prices) choice.source) (block rest.lines rest.tail))) = e
          rw [slots,matched,rest.same,← eq,head.same,first.same]
        exact Eq.mp (congrArg (fun input =>
          Simplify.Code q input (r.use f.name site.inputs out)) original)
          (.extract (c.share r known bill (by rw [identity]; exact found) params same rest.tail out) h)⟩
    else none
  | _ => none

private def nestedAt (q : Simplify.Scope) (site : Use) (id count arity word : Nat)
    (e : Expr) : Option (Simplify.Step q e) := do
  let first ← readLine e
  let rest ← readLines first.tail (count-1)
  let tail ← readLines rest.tail (site.count-count)
  let p : Nested.Site := ⟨first.line,rest.lines,tail.lines,
    site.inputs.take arity,site.inputs.drop arity,word⟩
  let c ← Nested.compile p
  let r ← results? q p.lines c.last.finalNames site.live
  let ⟨f,found⟩ ← (q.table.find? (·.name == site.function)).attach
  if ok : 0 < count ∧ count < site.count ∧ (∀ n ∈ p.inputs, q.visible n = true) ∧
      p.first.fees.all q.keepFee = true ∧ f.name = site.function ∧
      q.table.find? (·.name == id) = some (c.producer id) ∧
      f.params.map Prod.fst = 0 :: List.range' 1 p.inputs.length ∧ f.body = c.body id r.selected then
    return ⟨tail.tail,r.next,site.count,Nested.use p r f.name,by
      intro out h
      obtain ⟨_,_,known,bill,identity,prior,params,body⟩ := ok
      have original : p.source tail.tail = e := by
        change first.line.wrap (block rest.lines (block tail.lines tail.tail)) = e
        rw [tail.same,rest.same,first.same]
      exact Eq.mp (congrArg (fun input =>
        Simplify.Code q input (Nested.use p r f.name out)) original)
        (.extract (c.share r known bill prior (by rw [identity]; exact found) params body tail.tail out) h)⟩
  else none

def replace (plan : Plan) (q : Simplify.Scope) (i : Nat) (e : Expr) : Option (Simplify.Step q e) := do
  let site ← plan.sites[i]?
  if let .lastIndex .. := site.form then return ← GuardLast.replace? q site.function site.inputs e
  if let .predicate _ := site.form then return ← GuardRead.replace? q site.function site.inputs e
  if let .nested id count arity word := site.form then
    return ← nestedAt q site id count arity word e
  if let .guarded err := site.form then return ← guardedAt q site err e
  if let .imageChain width := site.form then return ← imageChainAt q site width e
  if site.form == .imageChoice then return ← imageAt q site e
  if site.form == .literalRead then
    if site.count == 2 then return ← readPair q site e
    return ← literalRead q site e
  if site.form == .replyBuffer then return ← replaceReply q site e
  if site.form == .indexImage then return ← directIndex q site e
  if site.form == .indexLoop then return ← directIndex q site e <|> selectAt q site e
  if site.form == .wordImage then return ← copyImage q site e
  if site.form == .wordSuffix || site.form == .wordWindow then return ← copyWithSuffix q site e
  if site.form == .wordLoop then return ← directCopy q site e <|> selectAt q site e
  if site.form == .checked then return ← directChecked q site e <|> selectAt q site e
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

/-- A local account test introduces no declaration. Keep it distinct
    from genuine function calls when indexing the final document. -/
inductive Replacement where
  | call (site : Use)
  | account (first : Nat)
  | images (trace : Images.Trace)

def Plan.apply? (plan : Plan) (body : Expr) (checks := true) :
    Option (Simplify.Result {table := plan.functions,checkNames := true} body) :=
  Simplify.applyPlan {
    outlining := true
    endpoint := fun e => (Packing.parse? e).isSome
    replace := fun q i e => replace plan q i e <|> if checks then checkAt q e else none
  } plan.functions body

structure Result where
  evidence : Evidence
  edits : List Replacement
  typed : evidence.document.valid = true

private def applyWith (e : Evidence) (plan : Plan) (checks : Bool) : Option Result := do
  let r ← plan.apply? e.document.body checks
  guard (!r.edits.removed.isEmpty)
  let edits := r.edits.removed.reverse.map fun i => match plan.sites[i]? with
    | some site => Replacement.call site
    | none => Replacement.account i
  guard (edits.countP (· matches .call _) == plan.sites.size)
  let candidate := Simplify.publish e r
  if let some (next,trace) := Images.optimize? candidate then
    if ok : FastCheck.valid next.document then
      return ⟨next,.images trace::edits,by rw [← FastCheck.valid_eq]; exact ok⟩
  if ok : FastCheck.valid candidate.document then
    return ⟨candidate,edits,by rw [← FastCheck.valid_eq]; exact ok⟩
  else none

def apply? (e : Evidence) (plan : Plan) : Option Result := do
  guard (!plan.functions.isEmpty)
  -- A later price or statement can still use the sampled value.
  -- If the reduced scope fails, keep the original call-only plan.
  applyWith e plan true <|> applyWith e plan false

/-- Even a short procedure can check an account immediately before a
    call. Proving this local rewrite needs a lexical scope but no helper.
    The byte scan only schedules the checked traversal. -/
private def hasAccountTest (src : ByteArray) : Bool := Id.run do
  for i in [:src.size] do
    if src[i]? == some 0x3b && (src[i+1]? == some 0x15 || src[i+1]? == some 0x80) then return true
  return false

def optimize? (e : Evidence) (share := true) : Option Result := do
  let log := if share then Occurrences.scan e.document.body else #[]
  let (plan,tests) := if share then Search.collectWithTests log else ({},[])
  let attempt (p : Plan) := match Search.withTests? tests p with
    | some extra => apply? e extra <|> apply? e p
    | none => apply? e p
  if plan.functions.isEmpty then
    if let some extra := Search.withTests? tests plan then
      if let some result := apply? e extra then return result
    guard (hasAccountTest e.source)
    applyWith e plan true
  else
    let fused := Fusion.merge? log plan
    if let some paired := ImageChain.merge? log (fused.getD plan) then
      let combined := (Guarded.merge? log paired).getD paired
      if let some nested := Nested.merge? log combined then
        if let some result := attempt nested then return result
      if let some result := attempt combined then return result
    let base := fused.getD plan
    let guarded := Guarded.merge? log base
    if let some paired := Nested.merge? log (guarded.getD base) then
      if let some result := attempt paired then return result
    if let some joined := guarded then
      if let some result := attempt joined then return result
    if let some compact := fused then
      if let some result := attempt compact then return result
    attempt plan

end Decompiler.High.Outline
