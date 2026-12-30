import Decompiler.High.Track.Decisions
import Decompiler.High.Track.Size

/-!
Repeated RETURNDATASIZE at message entry often supplies zero operands.
Follow only operations whose normal return preserves the empty buffer.
No fact crosses an interaction or a backedge. Every replaced sample
still pays its own base charge, including on a failing path.
-/
namespace Decompiler.High.Track.EntryReply
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open Decisions (History)
open private Decompiler.High.Track.Decisions.readNative from Decompiler.High.Track.CachedField
open ReplyRead (chargeStep)

private abbrev E := EvmLang.High.Expr
private abbrev size : E := .apply "evm.returndatasize" [] []
private abbrev zero : E := .literal (.uint 0)

variable {e f u v : E} {src : ByteArray} {d : Document} {s : State}
  {x : Locals} {a b : List Kont} {fs : List Fee}

private abbrev Gives := ReplyRead.Gives .empty

private def Safe (u v : E) : Prop :=
  ∀ ⦃src d s x ks⦄, Ready src s → s.returnData = .empty →
    Run d (machine s x ks (.eval u)) (machine s x ks (.eval v))

private theorem unchanged (op : Flow.Read) : Gives (.apply op.name [] []) (.apply op.name [] []) := by
  intro src d s x a b r empty next
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  have call := Decompiler.High.Track.Decisions.readNative op r
  dsimp only at call
  split at call
  · apply Run.step (nativeStep r op.rule.enters call r.top) (nativeStep r op.rule.enters call r.top)
    exact next ((r.deduct _).raw _ _) empty
  · exact Run.step (nativeStep r op.rule.enters call r.top) (nativeStep r op.rule.enters call r.top)
      (Run.endAt (r.raw _ _).faultDone (r.raw _ _).faultDone)

/-- Only a returning sample delivers zero. The fault branch retains
    the pre-charge gas and the original exceptional observation. -/
private theorem known (op : Flow.Read) (value : ∀ s : State, s.returnData = .empty → op.value s = 0) :
    Gives (.apply op.name [] []) (.meter [.fixed (Gas.baseCost .Osaka op.op)] zero) := by
  intro src d s x a b r empty next
  apply Decisions.chargedRead op r
  · intro t live
    rw [value s empty]
    exact liveStep live rfl
  intro t live _ same
  exact next live (same.trans empty)

private theorem initial : Gives size (.meter [.fixed 2] zero) :=
  known .returndatasize (fun s h => by rw [Read.value,h]; rfl)

private theorem Safe.priced (part : Safe e f) : Safe (.meter fs e) (.meter fs f) := by
  intro src d s x ks ready empty
  induction fs generalizing s with
  | nil => exact Run.step (liveStep ready rfl) (liveStep ready rfl) (part ready empty)
  | cons _ _ ih => exact chargeStep ready empty (fun _ r h => ih r h)

private theorem prefixed : Gives (.meter fs size) (.meter (fs ++ [.fixed 2]) zero) := by
  intro src d s x a b ready empty next
  induction fs generalizing s with
  | nil => exact Run.left ready.live (.one (liveStep ready rfl)) (initial ready empty next)
  | cons _ _ ih => exact chargeStep ready empty (fun _ r h => ih r h)

private theorem Safe.bind {n : Nat} (lhs : Gives e f) (rhs : Safe u v) :
    Safe (.bind false [some n] e u) (.bind false [some n] f v) := by
  intro src d s x ks r empty
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply lhs r empty
  intro t w ready still
  have enter (body) : d.step (machine t x (.bind [some n] body::ks) (.values [w])) =
      some (machine t ((n,w)::x) (.pop 1::ks) (.eval body),[]) := by
    apply liveStep ready; cases w <;> rfl
  exact Run.step (enter u) (enter v) (rhs ready still)

private theorem Safe.seq (lhs : Gives e e) (rhs : Safe u v) : Safe (.seq e u) (.seq e v) := by
  intro src d s x ks r empty
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply lhs r empty
  intro t w ready still
  exact Run.step (liveStep ready rfl) (liveStep ready rfl) (rhs ready still)

open private Decompiler.High.Track.choose from Decompiler.High.Track.Control

private theorem Safe.branch {c : E} {k : Nat} (test : admissible true k c)
    (yes : Safe e f) (no : Safe u v) : Safe (.branch c e u) (.branch c f v) :=
  fun _ _ _ _ _ r h => Decompiler.High.Track.choose r test (fun _ => yes r h) (fun _ => no r h)

private theorem store {k} (ok : admissible true k e) : Gives (.setBuffer e) (.setBuffer e) := by
  intro src d s x a b r empty next
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply evaluated r ok ok (fun _ hit => hit)
  intro value hit
  clear hit
  cases value <;> try exact Run.stuck r.live r.live (liveStep r rfl)
  rename_i bs
  let t := {s with memory := ⟨bs.toArray⟩}
  have ready : Ready src t := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
  exact Run.step (liveStep r rfl) (liveStep r rfl) (next ready empty)

open private Decompiler.High.Track.readSize from Decompiler.High.Track.Size

/-- MSIZE still samples the paid expansion at its actual position.
    Its successful evaluation keeps the reply buffer unchanged. -/
private theorem paidSize : Gives sizeExpr sizeExpr := by
  intro src d s x a b r empty next
  let value := Scalar.uint (MachineState.msize s.toMachineState)
  exact Run.silent (a := machine s x a (.values [value])) (b := machine s x b (.values [value]))
    r.live r.live (Decompiler.High.Track.readSize r a) (Decompiler.High.Track.readSize r b) (next r empty)

open private Decompiler.High.Track.reads from Decompiler.High.Track.Independent

/-- This list excludes CALL, its relatives and creation. A successful
    transfer could replace the return data even if its output length is
    zero. Leave the entire suffix from that operation intact. -/
private def keeps? : Nat → (e : E) → Option (PLift (Gives e e))
  | 0,_ => none
  | fuel+1,.meter _ body => do return ⟨ReplyRead.Gives.priced (← keeps? fuel body).down⟩
  | _+1,.apply "*" [] [.literal (.uint n),.apply "resource.paid_words" [] []] =>
    if h : n = 32 then h.symm ▸ some ⟨paidSize⟩ else none
  | _+1,.apply name [] [] => do
    let ⟨op,h⟩ ← (Decompiler.High.Track.reads.find? (fun r : Read => r.name == name)).attach
    have hit := List.find?_some h
    have eq : op.name = name := eq_of_beq hit
    return ⟨by rw [← eq]; exact unchanged op⟩
  | _+1,.setBuffer e =>
    if ok : admissible true 1048576 e then some ⟨store ok⟩
    else (ReplyRead.copy? e).map fun h => ⟨h.down .empty⟩
  | _+1,e =>
    if ok : admissible true 1048576 e then some ⟨by
      intro _ _ _ _ _ _ r empty next
      apply evaluated r ok ok (fun _ hit => hit)
      exact fun _ _ => next r empty⟩
    else none

private structure Input (e : E) where
  value : E
  history : History
  valid : Gives e value

private def input? : (e : E) → Option (Input e)
  | .apply "evm.returndatasize" [] [] => some ⟨.meter [.fixed 2] zero,.reused,initial⟩
  | .meter fs (.apply "evm.returndatasize" [] []) => do
    guard (fs.length < 128)
    return ⟨.meter (fs ++ [.fixed 2]) zero,.meter fs .reused,prefixed⟩
  | e => do return ⟨e,.same,(← keeps? 4 e).down⟩

structure Edit (source : EvmLang.High.Expr) where
  term : EvmLang.High.Expr
  history : History
  private starts : Bool
  private adjacent : Bool
  private valid : Safe source term

private def keep (e : E) : Edit e := ⟨e,.same,false,false,fun _ _ _ _ _ _ _ => Run.same _⟩

private def visit : Nat → (e : E) → Edit e
  | 0,e => keep e
  | fuel+1,.bind false [some n] a b =>
    match input? a with
    | none => keep _
    | some first =>
      let t := visit fuel b
      let hit := first.history.changed
      if hit || t.history.changed then
        ⟨.bind false [some n] first.value t.term,.pair first.history t.history,
          hit,t.adjacent || (hit && t.starts),Safe.bind first.valid t.valid⟩
      else keep _
  | fuel+1,.seq a b =>
    match keeps? 4 a with
    | none => keep _
    | some h =>
      let t := visit fuel b
      if t.history.changed then
        ⟨.seq a t.term,.pair .same t.history,false,t.adjacent,Safe.seq h.down t.valid⟩
      else keep _
  | fuel+1,.branch c a b =>
    if ok : admissible true 1048576 c then
      let l := visit fuel a
      let r := visit fuel b
      if l.history.changed || r.history.changed then
        ⟨.branch c l.term r.term,.branch l.history r.history,false,l.adjacent || r.adjacent,
          Safe.branch ok l.valid r.valid⟩
      else keep _
    else keep _
  | fuel+1,.meter fs e =>
    let t := visit fuel e
    if t.history.changed then ⟨.meter fs t.term,.meter fs t.history,false,t.adjacent,Safe.priced t.valid⟩
    else keep _
  | _+1,e => keep e

/-- The pass never exports entry facts past an interaction. In
    particular a declined or reverted child need not have returned any
    particular number of bytes. Check both forms emitted by the producer. -/
private theorem stopAtInteraction {name : String}
    (op : (∃ k : Message, name = k.name) ∨ name = "evm.create_from" ∨ name = "evm.create2_from")
    (xs : List E) (fees : List Fee) (tail : E) (fuel : Nat) (result : Option Nat) :
    let call := EvmLang.High.Expr.apply name [] xs
    let head := EvmLang.High.Expr.meter fees call
    (visit fuel (.seq call tail)).term = .seq call tail ∧
    (visit fuel (.seq head tail)).term = .seq head tail ∧
    (visit fuel (.bind false [result,none] call tail)).term = .bind false [result,none] call tail ∧
    (visit fuel (.bind false [result,none] head tail)).term = .bind false [result,none] head tail := by
  rcases op with ⟨k,rfl⟩ | rfl | rfl
  · cases k <;> cases fuel <;> cases result <;> cases xs <;> exact ⟨rfl,rfl,rfl,rfl⟩
  all_goals cases fuel <;> cases result <;> cases xs <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Schedule a rewrite only for an entry prefix with consecutive
    samples. Isolated return-data forwarding retains its own idiom. -/
def optimize? (e : EvmLang.High.Expr) : Option (Edit e) := do
  let change := visit 32 e
  guard change.adjacent
  return change

def publish (e : Evidence) (change : Edit e.document.body) : Evidence :=
  ⟨e.source,{e.document with body := change.term},Run.fromFresh e.proof
    (fun _ ready _ _ empty => change.valid ready empty)⟩

end Decompiler.High.Track.EntryReply
