import Decompiler.High.Track.Prices

/-!
An initial update has a known base at the start of a message. Evaluate a
bounded, closed store with the language primitives, then check a compact
encoding against that result. The store keeps its own resource schedule.
-/
namespace Decompiler.High.Track.Initial
open EvmLang EvmLang.High EvmSemantics DecompilerBase.Structured Simplify

def entry : Pre := fun mem env => mem = .empty ∧ env = []

structure Rewrite (e : Expr) where
  term : Expr
  valid : Tail false entry e term

def publish (e : Evidence) (edit : Rewrite e.document.body) : Evidence :=
  ⟨e.source,{e.document with body := edit.term},Run.fromStart e.proof
    (fun _ ready start => edit.valid ready ⟨start,rfl⟩ (fun _ => rfl))⟩

private theorem priced (groups : List (List Fee)) {e f}
    (same : Prefix entry e f (fun _ _ _ => True)) :
    Prefix entry (groups.foldr Expr.meter e) (groups.foldr Expr.meter f) (fun _ _ _ => True) := by
  induction groups with
  | nil => exact same
  | cons fs groups ih =>
    intro src d s x a b r start resume
    have h := metered (fees := fs) (u := groups.foldr Expr.meter e) (v := groups.foldr Expr.meter f)
      (d := d) (x := x) (a := a) (b := b)
      id (fun _ _ => rfl) r (fun ready eq => ih ready (eq.symm ▸ start) resume)
    simpa only [List.map_id, List.foldr_cons] using h

private theorem set (groups : List (List Fee)) {e f tail}
    (old : admissible true 0 e = true)
    (fresh : admissible true 0 f = true)
    (eq : fetch .empty [] f = fetch .empty [] e) :
    Tail false entry (.seq (groups.foldr Expr.meter (.setBuffer e)) tail)
      (.seq (groups.foldr Expr.meter (.setBuffer f)) tail) := by
  have write : Prefix entry (.setBuffer e) (.setBuffer f) (fun _ _ _ => True) := by
    refine Prefix.storeEq (P := entry) (Q := fun _ _ _ => True) old fresh ?_ (fun _ _ _ _ _ => trivial)
    rintro _ _ w ⟨rfl,rfl⟩ h
    exact eq.trans h
  intro src d s x a b r pre eqStacks
  exact Tail.seq (P := entry) (R := fun _ _ => True) (Q := fun _ _ _ => True)
    (priced groups (e := .setBuffer e) (f := .setBuffer f) write)
    (fun _ => trivial) (Tail.keep (fun _ _ => True) tail) r pre eqStacks

/-- Restrict the host computation before evaluating the first overlay.
    In particular an arbitrary 256-bit offset cannot trigger allocation. -/
def bounded : Expr → Bool
  | .apply "overlay" [] [.buffer,.literal (.uint p),
      .apply "pack_bytes" [.uint k] [.literal (.uint _)]] =>
    p.toNat ≤ 480 && (k == 256 || k == 8)
  | .apply "abi.packed_store" [.uint 256,.uint 256] [.buffer,
      .literal (.uint p),.literal (.uint _),.literal (.uint q),.literal (.uint _)] =>
    p.toNat ≤ 480 && q.toNat ≤ 480
  | _ => false

def compact? (bytes : Octets) : Option Expr := do
  let rest := bytes.dropWhile (· == 0)
  let pad := bytes.length - rest.length
  if bytes.length ≤ 12 then return .literal (.bytes bytes)
  let zeros := Expr.apply "bytes.zeros" [] [.literal (.uint (.ofNat pad))]
  if rest.isEmpty then return zeros
  if pad ≤ 12 then return .literal (.bytes bytes)
  guard (rest.length ≤ 12)
  return .apply "++" [] [zeros,.literal (.bytes rest)]

def fold? : (e : Expr) → Option (Rewrite e)
  | .seq (.meter fees first) tail => do
    let ⟨rhs,more,shape⟩ ← Erase.storeSite? first
    guard (bounded rhs)
    if safe : admissible true 0 rhs then
      let value := fetch .empty [] rhs
      let some (.bytes bytes) := value | none
      let result ← compact? bytes
      if checked : admissible true 0 result ∧ fetch .empty [] result = value then
        return ⟨.seq ((fees::more).foldr Expr.meter (.setBuffer result)) tail, by
          rw [shape]
          exact set (fees::more) safe checked.1 checked.2⟩
      else none
    else none
  | _ => none

/-- Folding changes only the RHS, keeping every input meter in place. -/
theorem fold_result {rhs result tail : Expr} {bytes : Octets}
    (fees : List Fee) (groups : List (List Fee)) (nonempty : ∀ fs ∈ groups, fs ≠ [])
    (small : bounded rhs) (safe : admissible true 0 rhs)
    (value : fetch .empty [] rhs = some (.bytes bytes)) (compact : compact? bytes = some result)
    (fresh : admissible true 0 result) (equal : fetch .empty [] result = some (.bytes bytes)) :
    ∃ edit, fold? (.seq (.meter fees (groups.foldr Expr.meter (.setBuffer rhs))) tail) = some edit ∧
      edit.term = .seq ((fees::groups).foldr Expr.meter (.setBuffer result)) tail := by
  simp [fold?,Erase.storeSite?_groups groups rhs nonempty,guard,small,safe,value,compact,fresh,equal]

end Decompiler.High.Track.Initial
