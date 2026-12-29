import Decompiler.High.LocalTable
import EvmLang.Inline
import Batteries.Tactic.OpenPrivate

/-!
Map local IDs to lexical binder positions with `LocalTable`.
Kernel reduction and the native index agree on every lookup.
The fixed language census supplies the eligibility checks.
-/
namespace Decompiler.High.LocalCensus
open EvmLang.High
open private Inline.weight Inline.first Inline.storageDecode Inline.Env
  Inline.count Inline.scan Inline.scanList from EvmLang.Inline

private abbrev Env := LocalTable Nat
private abbrev Census := Array Inline.Info

@[inline] private def count (env : Env) (out : Census) (n : Nat) : Census :=
  match env.get? n with
  | some i => out.modify i fun info => {info with count := info.count + 1}
  | none => out

private def binderName (writable : Bool) (names : List (Option Nat)) (v body : Expr) : Option Nat :=
  match names with
  | [some n] =>
    if !writable && ((Inline.weight v ≤ 9 && Inline.first n body) || Inline.storageDecode n v body)
    then some n else none
  | _ => none

/-- Ineligible binders still hide every named result. Erase them in one
    pass over the original list, skipping discarded results. -/
@[inline] private def extend (env : Env) (names : List (Option Nat)) (i : Nat) : Option Nat → Env
  | some n => env.insert n i
  | none => names.foldl (fun e n => n.elim e e.erase) env

mutual
private def scan (env : Env) (out : Census) : Expr → Census
  | .literal _ | .buffer | .nextIter => out
  | .var n => count env out n
  | .assign n v => scan env (count env out n) v
  | .meter _ v | .setBuffer v | .loop _ v | .exitLoop v => scan env out v
  | .seq a b | .andThen a b | .orElse a b | .whileDo a b => scan env (scan env out a) b
  | .forIn n a b | .builder n a b =>
    let out := scan env out a
    scan (env.erase n) out b
  | .bind writable names v body =>
    let name := binderName writable names v body
    let i := out.size
    -- Reserve the position before visiting the value in the outer scope.
    let out := scan env (out.push {name}) v
    scan (extend env names i name) out body
  | .branch c a b => scan env (scan env (scan env out c) a) b
  | .tuple xs | .apply _ _ xs | .invoke _ xs => scanList env out xs
termination_by structural e => e

private def scanList (env : Env) (out : Census) : List Expr → Census
  | [] => out
  | e::es => scanList env (scan env out e) es
termination_by structural es => es
end

/-- Each function and the main body start with a fresh lexical scope
    and append their bindings to the same census. -/
def candidates (d : Document) : Array Inline.Info :=
  scan {} (d.functions.foldl (fun out f => scan {} out f.body) #[]) d.body

private def Agrees (env : Env) (ref : Inline.Env) : Prop :=
  ∀ n, env.get? n = ref[n]?

private theorem agrees_empty : Agrees {} {} := by
  intro n
  simp

variable {env : Env} {ref : Inline.Env}

private theorem Agrees.insert (h : Agrees env ref) (n i : Nat) :
    Agrees (env.insert n i) (ref.insert n i) := by
  intro k
  simp [LocalTable.get?_insert, Std.HashMap.getElem?_insert, h k]

private theorem Agrees.erase (h : Agrees env ref) (n : Nat) :
    Agrees (env.erase n) (ref.erase n) := by
  intro k
  simp [LocalTable.get?_erase, Std.HashMap.getElem?_erase, h k]

private theorem Agrees.extend (h : Agrees env ref) (names : List (Option Nat)) (i : Nat)
    (name : Option Nat) :
    Agrees (extend env names i name) (match name with
      | some n => ref.insert n i
      | none => (names.filterMap id).foldl (·.erase ·) ref) := by
  cases name with
  | some n => exact h.insert n i
  | none =>
    induction names generalizing env ref with
    | nil => exact h
    | cons n ns ih =>
      cases n with
      | none => exact ih h
      | some n => exact ih (h.erase n)

private theorem count_eq (h : Agrees env ref) (out : Census) (n : Nat) :
    count env out n = Inline.count ref out n := by
  rw [count, Inline.count, h n]
  cases ref[n]? <;> rfl

mutual
private theorem scan_eq {env : Env} {ref : Inline.Env} (h : Agrees env ref)
    (out : Census) (e : Expr) :
    scan env out e = Inline.scan ref out e := by
  cases e with
  | literal _ | buffer | nextIter => rfl
  | var n => exact count_eq h out n
  | assign n v => rw [scan, Inline.scan, count_eq h, scan_eq h _ v]
  | meter _ v | setBuffer v | loop _ v | exitLoop v => exact scan_eq h out v
  | seq a b | andThen a b | orElse a b | whileDo a b =>
    rw [scan, Inline.scan, scan_eq h out a, scan_eq h _ b]
  | forIn n a b | builder n a b =>
    rw [scan, Inline.scan, scan_eq h out a, scan_eq (h.erase n) _ b]
  | bind w ns v body =>
    rw [scan]
    dsimp only
    rw [scan_eq h _ v]
    exact scan_eq (h.extend ns out.size (binderName w ns v body)) _ body
  | branch c a b =>
    rw [scan, Inline.scan, scan_eq h out c, scan_eq h _ a, scan_eq h _ b]
  | tuple xs | apply _ _ xs | invoke _ xs => exact scanList_eq h out xs
termination_by structural e

private theorem scanList_eq {env : Env} {ref : Inline.Env} (h : Agrees env ref)
    (out : Census) (es : List Expr) :
    scanList env out es = Inline.scanList ref out es := by
  cases es with
  | nil => rfl
  | cons e es => rw [scanList, Inline.scanList, scan_eq h out e, scanList_eq h _ es]
termination_by structural es
end

/-- Binder order, names and counts agree for every document, with no bound on local IDs. -/
theorem candidates_eq (d : Document) : candidates d = Inline.candidates d := by
  simp only [candidates, Inline.candidates, scan_eq agrees_empty]

end Decompiler.High.LocalCensus
