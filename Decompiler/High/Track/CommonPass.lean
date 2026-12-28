import Decompiler.High.Track.CommonValue

/-!
Reuse a slot calculation before inlining its first result. The two
native operations still execute in order, including their effects on
access warmth, charges, values and events. Compare only pure expressions
with the same live inputs. No value escapes its defining branch.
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

/-- Store aliases only while tracking at least one calculation. Never
    substitute a value just to shorten a chain of variable names. -/
private def compute? (q : Table) :
    (ns : List (Option Nat)) → (e : EvmLang.High.Expr) → Option (Step q ns e)
  | [some n],.meter fs e => do
    let key := match e with
      | .apply "slot.mapping" [] _ | .apply "slot.array" [] _ => true
      | _ => false
    guard (key || (!q.isEmpty && (e matches .var _)))
    if simpleTerm : simple n e then
      let term := normalize q e
      if key then
        match found : q.find? (fun item => item.2 == term) with
        | some (k,value) =>
          if ok : value = term ∧ k < n then
            return ⟨save q n (.var k),.meter fs (.var k),true,by
              intro inner u v rest
              have mem := List.mem_of_find?_eq_some found
              rw [ok.1] at mem
              exact reuse simpleTerm mem ok.2 rest⟩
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

/-- Defer the expensive prefix proof until there is a later edit.
    An unsupported effect prevents rewrites across it. -/
private def original (inner : Bool) (q : Table) (e : EvmLang.High.Expr) : Option (Edit inner q e) := do
  if same : inner = true then
    let pass ← Decompiler.High.Track.Scoped.inspect? 48 false [] e
    return ⟨e,by rw [same]; exact Gives.same (q := q) pass.down⟩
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
    if let some step := compute? q ns a then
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
