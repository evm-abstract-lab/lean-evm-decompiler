import Decompiler.High.Track.CommonValue
import Decompiler.High.Track.ExternalCopy

/-!
Reuse a slot calculation, word-array length or checked address before
inlining its first result. Every native operation still executes in
order, including its effects on access warmth, charges and events.
Compare only pure expressions with the same live inputs. No value
escapes its defining branch.
-/
namespace Decompiler.High.Track.Common
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured
open private Decompiler.High.Track.Scoped.inspect? from Decompiler.High.Track.LoopScan

private structure Edit (inner : Bool) (q : Table) (source : EvmLang.High.Expr) where
  body : EvmLang.High.Expr
  valid : Claim inner q source body

private structure Step (q : Table) (ns : List (Option Nat)) (e : EvmLang.High.Expr) where
  next : Table
  value : EvmLang.High.Expr
  changed : Bool
  checked : ∀ {inner u v}, Claim inner next u v →
    Claim inner q (.bind false ns e u) (.bind false ns value v)

/-- A reused amount already occupies a local if the next copy takes
    its price from it. The copy may first sample the calldata size.
    Reusing two otherwise inline expressions can introduce a binder.
    These are scheduling hints only. Reuse checks the live operands. -/
private def billedLength (id : Nat) : EvmLang.High.Expr → Bool
  | .bind false _ (.meter _ (.var _)) tail
  | .bind false _ (.meter _ (.apply "evm.calldatasize" [] [])) tail
  | .bind false _ (.apply "evm.calldatasize" [] []) tail => billedLength id tail
  | .seq (.meter fees _) _ | .bind _ _ (.meter fees _) _ =>
    fees.any fun f => match f with
      | .memory _ _ (.var n) _ | .returnRange _ _ _ (.var n) _
      | .ranges _ _ _ (.var n) _ | .accountRange _ _ _ (.var n) _ => n == id
      | _ => false
  | _ => false

/-- A length followed by an extra header word often belongs to a
    repeated array allocation. Do not promote a comparison operand
    to a new top-level binding just because a later copy needs it. -/
private def withHeader (id : Nat) : EvmLang.High.Expr → Bool
  | .bind false _ (.meter _ (.apply "+" [] [.var i,.literal (.uint k)])) _
  | .bind false _ (.meter _ (.apply "+" [] [.literal (.uint k),.var i])) _ =>
    id == i && k == 32
  | _ => false

/-- Preserve a cast used by an upcoming account check. Bound the
    lookahead independently of the size of the continuation. -/
private def account (id : Nat) : Nat → EvmLang.High.Expr → Bool
  | _+1, .bind false _ (.meter _ (.apply "evm.extcodesize" [] [.var i])) _
  | _+1, .bind false _ (.apply "evm.extcodesize" [] [.var i]) _ => id == i
  | k+1, .bind false _ _ tail | k+1, .seq _ tail => account id k tail
  | _,_ => false

/-- Store aliases only while tracking at least one calculation. Never
    substitute a value just to shorten a chain of variable names. -/
private def compute? (q : Table) (tail : EvmLang.High.Expr) :
    (ns : List (Option Nat)) → (e : EvmLang.High.Expr) → Option (Step q ns e)
  | [some n],.meter fs e => do
    let key := match e with
      | .apply "slot.mapping" [] _ | .apply "slot.array" [] _ => true
      | .apply "cast" [.address] [.var _] => account n 12 tail
      | .apply "*" [] [.literal (.uint k),.var _]
      | .apply "*" [] [.var _,.literal (.uint k)] => k == 32 && (withHeader n tail || billedLength n tail)
      | _ => false
    guard (key || (!q.isEmpty && (e matches .var _)))
    if simpleTerm : simple n e then
      let term := normalize q e
      if key then
        match found : q.find? (fun item => item.2 == term) with
        | some (k,value) =>
          -- Reuse at a new allocation only if another use has
          -- already kept this stride live. Otherwise it can cost
          -- an extra binding to share a comparison operand.
          let useful := !(e matches .apply "*" ..) || billedLength n tail ||
            q.any (fun (_,v) => v == .var k)
          if ok : useful ∧ value = term ∧ k < n then
            return ⟨save q n (.var k),.meter fs (.var k),true,by
              intro inner u v rest
              have mem := List.mem_of_find?_eq_some found
              rw [ok.2.1] at mem
              exact reuse simpleTerm mem ok.2.2 rest⟩
        | none => pure ()
      if fresh : simple n term then
        return ⟨save q n term,.meter fs e,false,fun rest => remember simpleTerm fresh rest⟩
    none
  | _,_ => none

variable {q : Table} {u v e f c : EvmLang.High.Expr} {inner : Bool} {fs : List Fee}

private theorem billed (h : Claim inner q u v) : Claim inner q (.meter fs u) (.meter fs v) := by
  cases inner
  · intro src d s x a b r pre eq
    simpa only [List.map_id] using
      (metered (fees := fs) (a := a) (b := b) (u := u) (v := v)
        (d := d) (x := x) id (fun _ _ => rfl) r (fun live _ => h live pre eq))
  · intro src d s x a b r pre next
    simpa only [List.map_id] using
      (metered (fees := fs) (a := a) (b := b) (u := u) (v := v)
        (d := d) (x := x) id (fun _ _ => rfl) r (fun live _ => h live pre next))

private theorem branch (ok : admissible true limit c = true)
    (yes : Claim inner q e f) (no : Claim inner q u v) :
    Claim inner q (.branch c e u) (.branch c f v) := by
  cases inner
  · exact Tail.branch ok yes no
  · exact Prefix.branch (P := available q) (Q := fun _ _ _ => True) ok yes no

private theorem bind {ns} (head : Claim true q e f) (rest : Claim inner (keep q ns) u v) :
    Claim inner q (.bind false ns e u) (.bind false ns f v) := by
  cases inner
  · exact Safe.binding head rest
  · exact Gives.binding head rest

private theorem seq (head : Claim true q e f) (rest : Claim inner q u v) :
    Claim inner q (.seq e u) (.seq f v) := by
  cases inner
  · exact Safe.seq head rest
  · exact Gives.seq head rest

/-- Carry immutable names across an unchanged external byte copy.
    Reuse the exact same transfer proved by the memory pass. Demand
    full equality at the end and provide equal input memories. A copy
    that would be removed cannot furnish this witness. -/
private def throughCopy? : Nat → (e : EvmLang.High.Expr) →
    Option (PLift (Erase.Keeps Eq true e e))
  | 0,_ => none
  | fuel+1,.meter _ e => do return ⟨Erase.Keeps.meter (← throughCopy? fuel e).down⟩
  | fuel+1,.bind false _ a b => do
    return ⟨Erase.Keeps.bind (← throughCopy? fuel a).down (← throughCopy? fuel b).down⟩
  | fuel+1,.seq a b => do
    return ⟨Erase.Keeps.seq (← throughCopy? fuel a).down (← throughCopy? fuel b).down⟩
  | _+1,.setBuffer e => do
    if ok : admissible true limit e then return ⟨Scoped.Cert.keep (Scoped.Cert.store ok)⟩
    let .same pre ok ← Erase.keepExternal? .full e | none
    return ⟨ok.require (fun m _ h => by cases h; exact pre.refl m)⟩
  | fuel+1,e => do
    let pass ← Decompiler.High.Track.Scoped.inspect? (fuel+1) false [] e
    return ⟨Scoped.Cert.keep pass.down⟩

private theorem preserved (part : Erase.Keeps Eq true e e) : Gives q e e := by
  intro src d s x a b r _ after
  refine part (m := s.memory) r rfl (by simp) ?_
  intro t m vs _ ready eq
  subst m
  exact after ready trivial

/-- Defer the expensive prefix proof until there is a later edit.
    An unsupported effect prevents rewrites across it. -/
private def original (inner : Bool) (q : Table) (e : EvmLang.High.Expr) : Option (Edit inner q e) := do
  if same : inner = true then
    if let some pass := Decompiler.High.Track.Scoped.inspect? 48 false [] e then
      return ⟨e,by rw [same]; exact Gives.same (q := q) pass.down⟩
    guard (q.any fun (_,key) => key matches .apply "*" [] _)
    let pass ← throughCopy? 24 e
    return ⟨e,by rw [same]; exact preserved pass.down⟩
  else return ⟨e,by rw [Bool.eq_false_iff.mpr same]; exact Tail.keep _ _⟩

private def composite : EvmLang.High.Expr → Bool
  | .meter _ e => composite e
  | .branch .. | .bind .. | .seq .. => true
  | _ => false

private def walk : Nat → (inner : Bool) → (q : Table) → (e : EvmLang.High.Expr) → Option (Edit inner q e)
  | 0,_,_,_ => none
  | fuel+1,inner,q,.meter fs e => do
    let change ← walk fuel inner q e
    return ⟨.meter fs change.body,billed change.valid⟩
  | fuel+1,inner,q,.bind false ns a b => do
    if let some step := compute? q b ns a then
      let result := walk fuel inner step.next b
      guard (step.changed || result.isSome)
      let t ← result <|> original inner step.next b
      return ⟨.bind false ns step.value t.body,step.checked t.valid⟩
    let next := if q.isEmpty then [] else keep q ns
    let left := if composite a then walk fuel true q a else none
    let right := walk fuel inner next b
    guard (left.isSome || right.isSome)
    let l ← left <|> original true q a
    let r ← right <|> original inner next b
    have ids : next = keep q ns := by
      unfold next
      split
      · rename_i empty; cases q <;> first | rfl | contradiction
      · rfl
    return ⟨.bind false ns l.body r.body,bind l.valid (ids ▸ r.valid)⟩
  | fuel+1,inner,q,.seq a b => do
    let left := if composite a then walk fuel true q a else none
    let right := walk fuel inner q b
    guard (left.isSome || right.isSome)
    let l ← left <|> original true q a
    let r ← right <|> original inner q b
    return ⟨.seq l.body r.body,seq l.valid r.valid⟩
  | fuel+1,inner,q,.branch c a b => do
    let left := walk fuel inner q a
    let right := walk fuel inner q b
    guard (left.isSome || right.isSome)
    if ok : admissible true limit c then
      let l ← left <|> original inner q a
      let r ← right <|> original inner q b
      return ⟨.branch c l.body r.body,branch ok l.valid r.valid⟩
    else none
  | _+1,_,_,_ => none
termination_by structural fuel => fuel

def optimize? (e : Evidence) : Option Evidence := do
  let result ← walk 1024 false [] e.document.body
  let valid : Safe [] e.document.body result.body := result.valid
  return ⟨e.source,{e.document with body := result.body},Run.fromStart e.proof
    (fun _ r _ => valid r (by simp [available]) (fun _ => rfl))⟩

end Decompiler.High.Track.Common
