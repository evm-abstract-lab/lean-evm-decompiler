import Decompiler.High.ExactMatch
import Decompiler.High.Track.Identities
import Decompiler.High.Track.BoundJoin
import Decompiler.High.Track.CopyLimits
import Decompiler.High.Track.FillMatch
import Decompiler.High.Track.BoundedGuard
import Decompiler.High.Track.Decisions
import Decompiler.High.Track.Implied
import Decompiler.High.Track.RefineLimits
import Decompiler.High.Track.Log
import Decompiler.High.Track.Continue
import Decompiler.High.Track.Seed
import Decompiler.High.Track.FailReply
import EvmLang.ErrorSyntax

/-!
Traverse a branch-sensitive prefix of the actual program. A guard must
establish the same context on all continuing paths. Unsupported effects
stop propagation locally. Discovery is bounded, with exact identity on
the suffix whenever a proof cannot be constructed.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

structure Change (dead : Bool) (q : Context) (old : EvmLang.High.Expr) where
  body : EvmLang.High.Expr
  edits : Nat
  history : Decisions.History
  correct : Tail dead q.holds old body

private def retains (q : Context) : Post := fun m x _ => q.holds m x

private structure Statement (q : Context) (old : EvmLang.High.Expr) where
  next : Context
  body : EvmLang.High.Expr
  edits : Nat
  valid : Prefix q.holds old body (retains next)

/-- A conditional can return through several local scopes. Only the
    resulting cells and facts about the single returned scalar escape.
    A false `mayReturn` rules out resuming the continuation. -/
private def yields (q : Context) (single : Bool) (info : Info) (mayReturn : Bool) : Post := fun m x vs =>
  q.holds m x ∧ mayReturn = true ∧ (single = true → ∃ v, vs = [v] ∧ info.matches v)

private structure Summary (single : Bool) (q : Context) (e : EvmLang.High.Expr) where
  cells : Cells
  sources : Sources
  pristine : Bool
  info : Info
  mayReturn : Bool
  valid : Prefix q.holds e e (yields {q with buffer := cells,sources,pristine} single info mayReturn)

namespace Summary
variable {single : Bool} {q : Context} {e u c : EvmLang.High.Expr}

private def next (t : Summary single q e) : Context := {q with buffer := t.cells,sources := t.sources,pristine := t.pristine}

private def statement (t : Summary false q e) : Statement q e :=
  ⟨t.next,e,0,by
    intro src d s x a b r pre after
    exact t.valid r pre (fun ready out => after ready out.1)⟩

private def write {cells : Cells} {sources : Sources} {pristine : Bool}
    (ok : Prefix q.holds e e (retains {q with buffer := cells,sources,pristine})) : Summary false q e :=
  ⟨cells,sources,pristine,.unknown,true,by
    intro src d s x a b r pre after
    exact ok r pre (fun ready kept => after ready ⟨kept,rfl,by simp⟩)⟩

private def value (info : Info) (ok : Prefix q.holds e e (Fact.post q info)) : Summary single q e :=
  ⟨q.buffer,q.sources,q.pristine,info,true,by
    intro src d s x a b r pre after
    exact ok r pre (fun ready out => after ready ⟨out.1,rfl,fun _ => out.2⟩)⟩

private def meter {fs} (t : Summary single q e) :
    Summary single q (.meter fs e) :=
  ⟨t.cells,t.sources,t.pristine,t.info,t.mayReturn,by
    intro src d s x a b r pre after
    have h := Prefix.priced (fees := fs) true t.valid r pre after
    exact h⟩

private def seq (first : Summary false q e) (body : Summary single first.next u) :
    Summary single q (.seq e u) :=
  ⟨body.cells,body.sources,body.pristine,body.info,first.mayReturn && body.mayReturn,by
    intro src d s x a b r pre after
    apply Run.step (liveStep r rfl) (liveStep r rfl)
    apply first.valid r pre
    intro t vs ready out
    apply Run.step (liveStep ready rfl) (liveStep ready rfl)
    apply body.valid ready out.1
    intro z ws live result
    exact after live ⟨result.1,(Bool.and_eq_true _ _).mpr ⟨out.2.1,result.2.1⟩,result.2.2⟩⟩

/-- Pop the actual binding before resuming. Even when the inner name
    shadows an outer name, the outer definitions come from `pre`. -/
private def bind (n : Nat) (first : Summary true q e)
    (body : Summary single (first.next.push n first.info) u) :
    Summary single q (.bind false [some n] e u) :=
  ⟨body.cells,body.sources.without n,body.pristine,body.info,first.mayReturn && body.mayReturn,by
    intro src d s x a b r pre after
    apply Run.step (liveStep r rfl) (liveStep r rfl)
    apply first.valid r pre
    intro t vs ready out
    obtain ⟨v,rfl,known⟩ := out.2.2 rfl
    have enter (ks) : d.step (machine t x (.bind [some n] u::ks) (.values [v])) =
        some (machine t ((n,v)::x) (.pop 1::ks) (.eval u),[]) := by
      apply liveStep ready; cases v <;> rfl
    apply Run.step (enter a) (enter b)
    apply body.valid ready (Context.add out.1 n known)
    intro z ws live result
    exact Run.step (liveStep live rfl) (liveStep live rfl)
      (after live ⟨⟨result.1.1,pre.2,Sources.dropName result.1.shared,result.1.initial⟩,
        (Bool.and_eq_true _ _).mpr ⟨out.2.1,result.2.1⟩,result.2.2⟩)⟩

/-- Snapshots may describe different byte arrays. Keep only complete
    address/word pairs shared by the two bounded result images. -/
private def agree : Info → Info → Info
  | .snapshot xs, .snapshot ys =>
    let right := ys.take 8
    .snapshot ((xs.take 8).filter fun cell => decide (cell ∈ right))
  | a,b => a.common b

private theorem agree_snapshot (xs ys : Cells) :
    ∃ cells, agree (.snapshot xs) (.snapshot ys) = .snapshot cells ∧ cells.length ≤ 8 ∧
      ∀ cell, cell ∈ cells ↔ cell ∈ xs.take 8 ∧ cell ∈ ys.take 8 := by
  rw [agree]
  refine ⟨_,rfl,?_,by simp⟩
  exact Nat.le_trans (List.length_filter_le ..) (List.length_take_le ..)

private theorem agree_matches {a b : Info} {v : Scalar} (h : a.matches v ∨ b.matches v) :
    (agree a b).matches v := by
  unfold agree
  split
  · rename_i xs ys
    obtain ⟨_,eq,_,shared⟩ := agree_snapshot xs ys
    rw [agree] at eq
    rw [eq]
    rcases h with ⟨m,rfl,rep⟩ | ⟨m,rfl,rep⟩
    · exact ⟨m,rfl,fun p w mem => rep p w (List.mem_of_mem_take ((shared _).mp mem).1)⟩
    · exact ⟨m,rfl,fun p w mem => rep p w (List.mem_of_mem_take ((shared _).mp mem).2)⟩
  · exact Info.common_matches h

private theorem restrict (t : Summary single q e) {cells : Cells} {sources : Sources} {pristine : Bool} {info : Info} {live : Bool}
    (keep : t.mayReturn = true → live = true ∧ cells ⊆ t.cells ∧ sources ⊆ t.sources)
    (fresh : t.mayReturn = true → pristine = true → t.pristine = true)
    (result : single = true → t.mayReturn = true → ∀ {v}, t.info.matches v → info.matches v) :
    Prefix q.holds e e (yields {q with buffer := cells,sources,pristine} single info live) := by
  intro src d s x a b r pre after
  apply t.valid r pre
  intro z vs ready out
  obtain ⟨possible,subset,seen⟩ := keep out.2.1
  refine after ready ⟨⟨fun p w mem => out.1.1 p w (subset mem),out.1.2,
      (fun p n mem => out.1.shared p n (seen mem)),fun h => out.1.initial (fresh out.2.1 h)⟩,possible,?_⟩
  intro one
  obtain ⟨v,eq,known⟩ := out.2.2 one
  exact ⟨v,eq,result one out.2.1 known⟩

/-- Join memory and result facts independently on returning paths.
    A proven exit cannot invalidate the other arm's facts. -/
private def join (ok : admissible true limit c = true) (yes : Summary single q e)
    (no : Summary single q u) : Summary single q (.branch c e u) :=
  let cells := if !yes.mayReturn then no.cells else if !no.mayReturn then yes.cells else
    yes.cells.filter (fun cell => decide (cell ∈ no.cells))
  let sources := if !yes.mayReturn then no.sources else if !no.mayReturn then yes.sources else
    yes.sources.filter (fun link => decide (link ∈ no.sources))
  let pristine := (!yes.mayReturn || yes.pristine) && (!no.mayReturn || no.pristine)
  let info := match single,yes.mayReturn,no.mayReturn with
    | true,true,true => agree yes.info no.info
    | true,true,false => yes.info
    | true,false,true => no.info
    | _,_,_ => .unknown
  ⟨cells,sources,pristine,info,yes.mayReturn || no.mayReturn,Prefix.branch ok
    (yes.restrict (by
      intro hy
      cases hn : no.mayReturn <;> simp [cells,sources,hy,hn,List.subset_def]
      exact ⟨fun _ _ h _ => h,fun _ _ h _ => h⟩) (by
      intro hy h; simpa [hy] using ((Bool.and_eq_true _ _).mp h).1) (by
      intro rfl hy v h
      cases hn : no.mayReturn <;> simp only [info,hy,hn]
      · exact h
      · exact agree_matches (.inl h)))
    (no.restrict (by
      intro hn
      cases hy : yes.mayReturn <;> simp [cells,sources,hy,hn,List.subset_def]) (by
      intro hn h; simpa [hn] using ((Bool.and_eq_true _ _).mp h).2) (by
      intro rfl hn v h
      cases hy : yes.mayReturn <;> simp only [info,hy,hn]
      · exact h
      · exact agree_matches (.inr h)))⟩

/-- With one continuing arm, preserve its entire result, including snapshots. -/
private theorem join_one (ok : admissible true limit c = true) (yes : Summary true q e)
    (no : Summary true q u) (only : yes.mayReturn ≠ no.mayReturn) :
    (join ok yes no).info = if yes.mayReturn then yes.info else no.info := by
  cases hy : yes.mayReturn <;> cases hn : no.mayReturn <;> simp_all [join]

/-- Retain a word known by every continuing arm, provided at least one can return. -/
private theorem join_word (ok : admissible true limit c = true) (yes : Summary true q e)
    (no : Summary true q u) {w : UInt256} (live : (yes.mayReturn || no.mayReturn) = true)
    (left : yes.mayReturn = true → yes.info = .word w)
    (right : no.mayReturn = true → no.info = .word w) :
    (join ok yes no).info = .word w := by
  cases hy : yes.mayReturn <;> cases hn : no.mayReturn <;> simp_all [join,agree,Info.common_word]

end Summary

open private Erase.site? Erase.Site.dst Erase.Site.len Erase.Site.valid
  from Decompiler.High.Track.ExternalCopy

/-- Preserve the original assignment on both sides, including a possible
    strict-slice failure. Only successful executions reach the new context. -/
private def externalCopy? (q : Context) (rhs : EvmLang.High.Expr) :
    Option (Summary false q (.setBuffer rhs)) := do
  let site ← Erase.site? (fun _ _ => true) rhs
  let dst := Fact.derive q 5 (Erase.Site.dst site)
  let width := Fact.derive q 5 (Erase.Site.len site)
  let next := CopyLimits.after q dst.info width.info
  return Summary.write (cells := next.buffer) (sources := next.sources) (pristine := next.pristine) (by
    intro src d s x a b r pre after
    rcases Erase.Site.valid site (d := d) (x := x) (ks := a) r with
      ⟨_,path,live,bad⟩ | ⟨p,n,data,pos,len,size,steps⟩
    · exact Run.stopped r.live path live bad
    let t := Erase.changeMemory s (MachineState.writeBytes s.memory data p.toNat)
    exact Run.silent (a := machine t x a (.values [.unit])) (b := machine t x b (.values [.unit]))
      r.live r.live (steps s.memory a) (steps s.memory b)
      (after (Erase.ready r _) (CopyLimits.ok_of_fetch pre dst width (pos s.memory) (len s.memory) size)))

private def write? (q : Context) : (e : EvmLang.High.Expr) → Option (Summary false q e)
  | .tuple xs =>
    if ok : admissibleList true limit xs then
      some (Summary.write (cells := q.buffer) (sources := q.sources) (pristine := q.pristine) (Prefix.tuple ok))
    else none
  | .setBuffer e =>
    if ok : admissible true limit e then
      let g := Fact.derive q 5 e
      let saved := Sources.save q e
      some (Summary.write (cells := (g.updated saved).buffer) (sources := saved.sources)
        (pristine := false) (g.store saved ok))
    else externalCopy? q e
  | .apply "evm.sstore" [] [k,v] =>
    if ok : admissibleList true limit [k,v] then
      some (Summary.write (cells := q.buffer) (sources := q.sources) (pristine := q.pristine) (Write.through .storage ok))
    else none
  | .apply "evm.tstore" [] [k,v] =>
    if ok : admissibleList true limit [k,v] then
      some (Summary.write (cells := q.buffer) (sources := q.sources) (pristine := q.pristine) (Write.through .transient ok))
    else none
  | .apply name [] args =>
    if ok : logging name ∧ admissibleList true limit args then
      some (Summary.write (cells := q.buffer) (sources := q.sources) (pristine := q.pristine) (logging_prefix (P := q.holds) ok.1 ok.2))
    else do
      let k ← Transfer.recognize name
      if ok : name = k.name ∧ Transfer.supported true args then
        return (by
          rw [ok.1]
          exact Summary.write (cells := (Transfer.updated q args).buffer)
            (sources := (Transfer.updated q args).sources)
            (pristine := (Transfer.updated q args).pristine) (Transfer.discard k ok.2))
      else none
  | e => do
    if !q.sources.isEmpty || !q.buffer.isEmpty then
      if let some clear := WordFill.check? q e then
        let next := WordFill.before q clear.lo
        return Summary.write (cells := next.buffer) (sources := next.sources)
          (pristine := next.pristine) clear.valid
      if let some stable := passive? 32 e then
        return Summary.write (cells := q.buffer) (sources := q.sources)
          (pristine := q.pristine) (Passive.prefix stable.down _)
    let cert ← Scoped.certify? e
    return Summary.write (cells := []) (sources := []) (pristine := false) (Scoped.Cert.forward cert.down)

open private Erase.frozen? Erase.slice? from Decompiler.High.Track.ExternalCopy in
/-- The actual statement dispatcher reaches the range transfer for every
    supported native slice, including expressions with dynamic indices. -/
private theorem write_external (q : Context) {name op : String} {dst off len : EvmLang.High.Expr}
    (native : name = "evm.calldata" ∨ name = "evm.code" ∨ name = "evm.returndata")
    (kind : op = "slice_zero_padded" ∨ op = "slice")
    (ok : simple limit dst ∧ simple limit off ∧ simple limit len) :
    let rhs := Erase.write dst (.apply op [] [.apply name [] [],off,len])
    (write? q (.setBuffer rhs)).map Summary.next =
      some (CopyLimits.after q (Fact.derive q 5 dst).info (Fact.derive q 5 len).info) := by
  have impure : unaryOutput name [] = false := by rcases native with rfl | rfl | rfl <;> rfl
  have miss : admissible true limit (Erase.write dst (.apply op [] [.apply name [] [],off,len])) = false := by
    simp [Erase.write,admissible,admissibleList,impure]
  obtain ⟨rule,cut⟩ : ∃ rule, Erase.slice? op = some rule := by
    rcases kind with rfl | rfl <;> exact ⟨_,rfl⟩
  obtain ⟨read,get⟩ : ∃ read, Erase.frozen? (.apply name [] []) = some read := by
    rcases native with rfl | rfl | rfl <;> exact ⟨_,rfl⟩
  simp only [write?,miss,Bool.false_eq_true,↓reduceDIte,externalCopy?]
  simp only [Erase.write,Erase.site?,cut,get,bind,Option.bind_some,ok,↓reduceDIte]
  rfl

open private read? from Decompiler.High.Track.Derive

/-- Derive arm-local facts without folding. Accept a native read only
    with the proof for its original expression. -/
private def leaf? (single : Bool) (q : Context) (e : EvmLang.High.Expr) : Option (Summary single q e) := do
  if ok : admissible true limit e then
    let g := Fact.derive q 5 e
    return Summary.value g.info (Prefix.pure ok ok (fun _ _ _ pre hit =>
      ⟨hit,pre,_,rfl,g.sound pre hit⟩))
  if let some v := read? q e then
    if same : v.output = e then
      return Summary.value v.info (by
        intro src d s x a b r pre after
        have ok := v.valid r pre after
        rw [same] at ok
        exact ok)
  if h : single = false then h.symm ▸ write? q e else none

/-- Both arms draw from a shared node budget. Unknown effects stop
    the whole join. Only a proved exit can rule out a continuation. -/
private def summarize : Nat → (single : Bool) → (q : Context) → (e : EvmLang.High.Expr) →
    Option (Summary single q e × Nat)
  | 0,_,_,_ => none
  | fuel+1,single,q,.meter fs e => do
    let (t,left) ← summarize fuel single q e
    return (t.meter (fs := fs),left)
  | fuel+1,single,q,.bind false [some n] e u => do
    let (t,left) ← summarize fuel true q e
    let (body,rest) ← summarize (min fuel left) single (t.next.push n t.info) u
    return (t.bind n body,rest)
  | fuel+1,single,q,.seq e u => do
    let (t,left) ← summarize fuel false q e
    let (body,rest) ← summarize (min fuel left) single t.next u
    return (t.seq body,rest)
  | fuel+1,single,q,.branch c a b => do
    if ok : admissible true limit c then
      let (yes,left) ← summarize fuel single q a
      let (no,rest) ← summarize (min fuel left) single q b
      return (Summary.join ok yes no,rest)
    else none
  | fuel+1,_,q,.apply "revert" [] [arg] =>
    if ok : admissible true limit arg then
      some (⟨[],[],false,.unknown,false,Prefix.never (Tail.revert ok)⟩,fuel)
    else (Erase.externalExit? (.apply "revert" [] [arg])).map fun exit =>
      (⟨[],[],false,.unknown,false,Prefix.never (Erase.IndependentExit.tail exit.down)⟩,fuel)
  | fuel+1,_,q,.apply "invalid" [] [] =>
    some (⟨[],[],false,.unknown,false,Prefix.never Tail.invalid⟩,fuel)
  | fuel+1,single,q,e => do return (← leaf? single q e,fuel)
termination_by fuel => fuel
decreasing_by all_goals omega

private def branch? (single : Bool) (q : Context) (e : EvmLang.High.Expr) : Option (Summary single q e) := do
  let conditional : Bool := match e with | .branch .. | .meter _ (.branch ..) => true | _ => false
  guard (conditional = true)
  return (← summarize 128 single q e).1

/-- Preserve the entire RHS and shadow the name with the result fact.
    An unknown result erases any previous fact for that name. -/
def branchBinding? (q : Context) (n : Nat) (e : EvmLang.High.Expr) : Option (Binding q n e) := do
  let t ← branch? true q e
  return ⟨t.next.push n t.info,e,0,fun body => Tail.bind t.valid (by
    intro m x vs out
    obtain ⟨v,eq,known⟩ := out.2.2 rfl
    exact ⟨v,eq,Context.add out.1 n known⟩) body⟩

open private Context.get_push from Decompiler.High.Track.Facts

theorem branchBinding?_shape {q n e} {b : Binding q n e} (ok : branchBinding? q n e = some b) :
    b.output = e ∧ b.edits = 0 ∧
    ∃ cells sources pristine info, b.next = ({q with buffer := cells,sources,pristine} : Context).push n info ∧
      (∀ k, b.next.get k = if k = n then info else q.get k) ∧
      Prefix q.holds e e (fun m x vs =>
        ∃ v, vs = [v] ∧ info.matches v ∧ b.next.holds m ((n,v)::x)) := by
  simp only [branchBinding?,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨t,_,eq⟩ := ok
  cases eq
  refine ⟨rfl,rfl,t.cells,t.sources,t.pristine,t.info,rfl,fun k => Context.get_push t.next n k t.info,?_⟩
  intro src d s x a b r pre after
  apply t.valid r pre
  intro z vs ready out
  obtain ⟨v,eq,known⟩ := out.2.2 rfl
  exact after ready ⟨v,eq,known,Context.add out.1 n known⟩

private structure Arm (q : Context) (old : EvmLang.High.Expr) where
  body : EvmLang.High.Expr
  edits : Nat
  valid : Prefix q.holds old body (retains q)

private def arm (q : Context) (attempt : (e : EvmLang.High.Expr) → Option (Change true q e)) :
    (e : EvmLang.High.Expr) → Option (Arm q e)
  | .literal .unit => some ⟨.literal .unit,0,Prefix.unit _⟩
  | e => do
    let a ← attempt e
    return ⟨a.body,a.edits,Prefix.never (Q := retains q) a.correct⟩

private def unpriced (q : Context) (attempt : (e : EvmLang.High.Expr) → Option (Change true q e)) :
    (e : EvmLang.High.Expr) → Option (Statement q e)
  | .branch c a b => do
    if ok : admissible true limit c then
      let yes ← arm q attempt a
      let no ← arm q attempt b
      return ⟨q,.branch c yes.body no.body,yes.edits+no.edits,Prefix.branch (Q := retains q) ok yes.valid no.valid⟩
    else none
  | e => (write? q e).map Summary.statement

private def statement (dead : Bool) (q : Context) (attempt : (e : EvmLang.High.Expr) → Option (Change true q e)) :
    (e : EvmLang.High.Expr) → Option (Statement q e)
  | .meter fs e => do
    let t ← unpriced q attempt e
    return ⟨t.next,.meter (q.adjustFees dead fs) t.body,t.edits,
      Prefix.priced (fees := fs) (Q := retains t.next) dead t.valid⟩
  | e => unpriced q attempt e

private def unchanged (dead : Bool) (q : Context) (e : EvmLang.High.Expr) : Option (Change dead q e) :=
  if h : dead = false then some ⟨e,0,.same,by subst dead; exact Tail.keep _ _⟩ else none

/-- Only inspect scoped results missed by the specialized rules. A
    single named branch already had its own, more precise summary. -/
private def scopedResult (ns : List (Option Nat)) : EvmLang.High.Expr → Bool
  | .branch .. => match ns with | [some _] => false | _ => true
  | .tuple .. | .loop .. | .bind .. | .seq .. => true
  | _ => false

private def results? (dead : Bool) (q : Context) (ns : List (Option Nat)) (e : EvmLang.High.Expr) :
    Option (Transfer.Binding q ns e) := do
  if let some call := Transfer.binding? dead q ns e then return call
  guard (scopedResult ns (match e with | .meter _ a => a | _ => e))
  let (t,_) ← summarize 128 false q e
  return Transfer.bindMany ns t.next t.statement.valid

private def reply? (dead : Bool) (q : Context) (n : Nat) (e : EvmLang.High.Expr) : Option (Binding q n e) := do
  let input ← results? dead q [some n] e
  return ⟨input.next,input.term,0,input.valid⟩

/-- In an unrolled copy a word address is often a base plus a field
    offset. Keep that relation in the read and in its price so different
    instances can still share a body. The base, effective address and
    loaded word retain their full facts in the forward environment. -/
private def copyRead? (dead : Bool) (q : Context) (n : Nat)
    (next : (b : Bool) → (facts : Context) → (e : EvmLang.High.Expr) → Option (Change b facts e))
    (e : EvmLang.High.Expr) :
    (u : EvmLang.High.Expr) → Option (Change dead q (.bind false [some n] e u))
  | .bind false [some k] read tail => do
    let .meter _ (.apply "+" [] [.var base,.literal (.uint _)]) := e | none
    guard (!dead && (q.get base).word?.isSome)
    let .meter _ (.apply "unpack_bytes" [.uint 256]
      [.apply "slice_zero_padded" [] [.buffer,.var addr,.literal (.uint _)]]) := read | none
    guard (addr == n)
    -- A read can feed the next store directly or through one binding.
    -- In the direct form an exact value is better than a shared load.
    let direct ← match tail with
      | .bind false [_] _ (.seq (.meter _ (.setBuffer _)) _) => some false
      | .seq (.meter _ (.setBuffer (.apply "overlay" [] [.buffer,_,
          .apply "pack_bytes" [.uint 256] [.var v]]))) _ => if v == k then some true else none
      | _ => none
    let first ← binding? true true q n e
    if direct then
      if let some forward := binding? true false first.next k read then
        guard (forward.edits == 0)
    let second ← binding? true true first.next k read
    let t ← next dead second.next tail
    return ⟨.bind false [some n] first.output (.bind false [some k] second.output t.body),
      t.edits,t.history.after 2,first.enter (second.enter t.correct)⟩
  | _ => none

private def emptyExit? (dead : Bool) (q : Context) (e : EvmLang.High.Expr) :
    Option (Change dead q e) := do
  if h : q.pristine then
    let edit ← EmptyViews.rewrite? (P := q.holds) (fun valid => valid.initial h) e
    return ⟨edit.output,1,.same,edit.correct⟩
  else none

private def removeIdentity (q : Context) (n : Nat) :
    (e : EvmLang.High.Expr) → Option (Binding q n e)
  | .meter fees e => do
    let v ← identity? q e
    return ⟨q.push n v.info,.meter (q.adjustFees false fees) v.output,v.edits,
      fun body => Tail.bind (Prefix.priced (fees := fees) false v.valid) Fact.bind body⟩
  | e => do
    let v ← identity? q e
    return ⟨q.push n v.info,v.output,v.edits,fun body => Tail.bind v.valid Fact.bind body⟩

private abbrev Continue := (dead : Bool) → (q : Context) → (e : EvmLang.High.Expr) →
  Option (Change dead q e)

/-- The original JUMPI is still paid. Proving the predicate selects
    one arm lets its own stronger summary reach later bindings. -/
private def chooseBinding? (q : Context) (n : Nat) :
    (e : EvmLang.High.Expr) → Option (Binding q n e × Decisions.History)
  | .meter fs (.branch c yes no) => do
    guard (Decisions.jump fs)
    let ⟨b,known⟩ ← Implied.select? q c
    let chosen := if b then yes else no
    let (t,_) ← summarize 128 true q chosen
    let input : Binding q n (.meter fs (.branch c yes no)) :=
      ⟨t.next.push n t.info,.meter (q.adjustFees false fs) chosen,1,
        fun body => Tail.bind
          (Prefix.priced (fees := fs) false (known.part (yes := yes) (no := no) t.valid))
          (by
            intro m x vs out
            obtain ⟨v,eq,held⟩ := out.2.2 rfl
            exact ⟨v,eq,Context.add out.1 n held⟩) body⟩
    return (input,.meter fs (.selected b .same))
  | _ => none

/-- If the statement is decided, summarize just the chosen branch.
    Otherwise a guard can still narrow a word on its continuing edge. -/
private def refineGuard? (q : Context) (attempt : (e : EvmLang.High.Expr) → Option (Change true q e))
    (fs : List Fee) (c : EvmLang.High.Expr) (pass : Bool) (exit : EvmLang.High.Expr) :
    Option (Statement q (.meter fs (guardArm c pass exit))) := do
  let bound ← RefineLimits.refine? q c pass
  if ok : admissible true limit c then
    let done ← attempt exit
    return ⟨bound.next,.meter (q.adjustFees false fs) (guardArm c pass done.body),done.edits,
      Prefix.priced (fees := fs) (Q := retains bound.next) false
        (Prefix.refineGuard (R := bound.next.holds) ok bound.valid done.correct)⟩
  else none

private def refineStatement? (q : Context) (attempt : (e : EvmLang.High.Expr) → Option (Change true q e))
    (fs : List Fee) (c : EvmLang.High.Expr) : (yes no : EvmLang.High.Expr) →
    Option (Statement q (.meter fs (.branch c yes no)))
  | .literal .unit,e => refineGuard? q attempt fs c true e
  | e,.literal .unit => refineGuard? q attempt fs c false e
  | _,_ => none

private def chooseStatement? (q : Context) (attempt : (e : EvmLang.High.Expr) → Option (Change true q e)) :
    (e : EvmLang.High.Expr) → Option (Statement q e × Decisions.History)
  | .meter fs (.branch c yes no) => do
    guard (Decisions.jump fs)
    if let some ⟨b,known⟩ := Implied.select? q c then
      let chosen := if b then yes else no
      let (t,_) ← summarize 128 false q chosen
      let first := t.statement
      return (⟨first.next,.meter (q.adjustFees false fs) first.body,first.edits+1,
        Prefix.priced (fees := fs) (Q := retains first.next) false
          (known.part (yes := yes) (no := no) first.valid)⟩,.meter fs (.selected b .same))
    return (← refineStatement? q attempt fs c yes no,.same)
  | _ => none

private def chooseTail? (dead : Bool) (q : Context) (next : Continue) (fs : List Fee) :
    (e : EvmLang.High.Expr) → Option (Change dead q (.meter fs e))
  | .branch c yes no => do
    guard (Decisions.jump fs)
    let ⟨b,known⟩ ← Implied.select? q c
    let t ← next dead q (if b then yes else no)
    return ⟨.meter (q.adjustFees dead fs) t.body,t.edits+1,.meter fs (.selected b t.history),
      Tail.priced (fees := fs) (known.tail (yes := yes) (no := no) t.correct)⟩
  | _ => none

private def narrow (q : Context) (c : EvmLang.High.Expr) (b : Bool) : RefineLimits.Refinement q c b :=
  (RefineLimits.refine? q c b).getD ⟨q,fun pre _ => pre⟩

private def advance (allow dead : Bool) (q : Context) (next : Continue) :
    (e : EvmLang.High.Expr) → Option (Change dead q e)
  | .bind false [some n] e u => do
    if let some copy := copyRead? dead q n next e u then return copy
    let (input,history) ← (if allow && !dead then chooseBinding? q n e else none) <|>
      (binding? (!dead) false q n e <|> branchBinding? q n e <|> reply? dead q n e).map (·,.same)
    let input := if !dead && input.edits == 0 then (removeIdentity q n e).getD input else input
    -- A compact error frame owns its whole binding sequence, including
    -- the initial cursor. Specializing that cursor alone would undo the
    -- checked abbreviation on a terminal arm of an ordinary branch.
    guard (input.edits == 0 || (ExactMatch.frame (.bind false [some n] e u)).isNone)
    let t ← next dead input.next u
    return ⟨.bind false [some n] input.output t.body,input.edits+t.edits,
      Decisions.joined false history t.history,input.enter t.correct⟩
  | .bind false ns e u => do
    let input ← results? dead q ns e
    let t ← next dead input.next u
    return ⟨.bind false ns input.term t.body,t.edits,t.history.after,input.valid t.correct⟩
  | .seq a b => do
    -- Keep the fast unit/exit guard path. A returning statement arm
    -- with its own stores needs the same join as a bound conditional.
    let (first,history) ← (if allow && !dead then chooseStatement? q (next true q) a else none) <|>
      (statement dead q (next true q) a <|> (branch? false q a).map Summary.statement).map (·,.same)
    let more ← next dead first.next b
    return ⟨.seq first.body more.body,first.edits+more.edits,Decisions.joined false history more.history,
      Tail.seq (R := first.next.holds) first.valid (fun kept => kept) more.correct⟩
  | .meter fees e => do
    if allow && !dead then
      if let some choice := chooseTail? dead q next fees e then return choice
    let t ← next dead q e
    return ⟨.meter (q.adjustFees dead fees) t.body,t.edits,Decisions.metered fees t.history,
      Tail.priced (fees := fees) t.correct⟩
  | .branch c a b => do
    if ok : admissible true limit c then
      let arm := fun flag => if allow && !dead then narrow q c flag else
        (⟨q,fun pre _ => pre⟩ : RefineLimits.Refinement q c flag)
      let yes ← next dead (arm true).next a
      let no ← next dead (arm false).next b
      return ⟨.branch c yes.body no.body,yes.edits+no.edits,Decisions.joined true yes.history no.history,
        Tail.restrict ok (arm true).valid (arm false).valid yes.correct no.correct⟩
    else none
  | .apply "revert" [] [arg] =>
    if let some edit := emptyExit? dead q (.apply "revert" [] [arg]) then some edit
    else if ok : admissible true limit arg then
      some ⟨.apply "revert" [] [arg],0,.same,Tail.never (Tail.revert ok)⟩
    else (Erase.externalExit? (.apply "revert" [] [arg])).map fun exit =>
      ⟨.apply "revert" [] [arg],0,.same,Erase.IndependentExit.tail exit.down⟩
  | .apply "invalid" [] [] => some ⟨.apply "invalid" [] [],0,.same,Tail.never Tail.invalid⟩
  | .apply "return" [] [arg] => emptyExit? dead q (.apply "return" [] [arg])
  | _ => none

private def walk (allow : Bool) : Nat → (dead : Bool) → (q : Context) → (e : EvmLang.High.Expr) → Option (Change dead q e)
  | 0,dead,q,e => unchanged dead q e
  | fuel+1,dead,q,e =>
    match (if dead then none else BoundedGuard.step? q e) with
    | some guard => do
      let t ← walk allow fuel dead guard.next guard.tail
      let frames := match e with | .bind .. => 3 | _ => 1
      return ⟨guard.emit t.body,t.edits,t.history.after frames,guard.correct t.correct⟩
    | none => advance allow dead q (walk allow fuel) e <|> unchanged dead q e

def optimize? {src} (a : Flow.Region src 0 []) (allow : Bool) : Option (Evidence × Decisions.History) := do
  let initial := entryFacts a.body
  let t ← walk allow 1024 false initial a.body
  guard (t.edits > 0)
  return (⟨src,⟨[],t.body,src.data.toList,.evm64⟩,Run.fromStart (startRegion a)
    (fun _ r empty => t.correct r (entryFacts_ok a.body empty) (fun _ => rfl))⟩,t.history)

end Decompiler.High.Track
