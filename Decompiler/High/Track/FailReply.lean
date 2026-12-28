import Decompiler.High.Track.ExternalCopy
import Decompiler.High.Track.Actions

/-!
A RETURN or REVERT can read the current reply, calldata or code without
consulting the private buffer. Strict slices keep their original failure
path, including when the requested range exceeds the reply after a CALL.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Gives Frozen frozen? apply3 threeArgs collect from Decompiler.High.Track.ExternalCopy

/-- The exit can run with unrelated buffers and continuations. -/
def IndependentExit (e : EvmLang.High.Expr) : Prop :=
  ∀ {src d s m x a b}, Ready src s →
    Run d (machine s x a (.eval e)) (machine (changeMemory s m) x b (.eval e))

theorem IndependentExit.tail {dead P e} (done : IndependentExit e) : Tail dead P e e := by
  intro src d s x a b r _ _
  exact done (m := s.memory) r

theorem IndependentExit.keeps {through P Q e} (done : IndependentExit e) :
    Keeps P through e e Q := by
  intro src d s m x a b r _ _ _
  exact done r

private def Payload (e : EvmLang.High.Expr) : Prop :=
  ∀ {src d s x}, Ready src s → ∃ value, ∀ m, Gives d (changeMemory s m) x e value

private theorem slicePayload {op : String} {source off len : EvmLang.High.Expr} {i j : Nat}
    (kind : unaryOutput op [] = true) (get : Frozen source)
    (start : simple i off = true) (count : simple j len = true) :
    Payload (.apply op [] [source,off,len]) := by
  intro src d s x r
  obtain ⟨bytes,read⟩ := get r
  refine ⟨apply3 op (some (Bytes.snapshot bytes)) (compute x off) (compute x len),fun m => ?_⟩
  have active := ready r m
  exact threeArgs active kind (read m) (fun ks => evaluate x ks active.live off start)
    (fun ks => evaluate x ks active.live len count)

/-- A direct local is read in place, so any identifier is valid. -/
private def simpleIndex? : (e : EvmLang.High.Expr) → Option (PLift (∃ k, simple k e = true))
  | .var n => some ⟨⟨n+1,by simp [simple,admissible]⟩⟩
  | e => if ok : simple limit e then some ⟨⟨limit,ok⟩⟩ else none

private def payload? : (e : EvmLang.High.Expr) → Option (PLift (Payload e))
  | .apply op [] [source,off,len] => do
    if cut : op = "slice" ∨ op = "slice_zero_padded" then
      let get ← frozen? source
      let start ← simpleIndex? off
      let count ← simpleIndex? len
      return ⟨by
        obtain ⟨_,pos⟩ := start.down
        obtain ⟨_,size⟩ := count.down
        exact slicePayload (by rcases cut with rfl | rfl <;> rfl) get.down pos size⟩
    else none
  | e => do
    let get ← frozen? e
    return ⟨by
      intro src d s x r
      obtain ⟨bytes,read⟩ := get.down r
      exact ⟨some (Bytes.snapshot bytes),fun m => read m⟩⟩

private theorem exitPayload {name : String} {arg : EvmLang.High.Expr}
    (result : name = "return" ∨ name = "revert") (payload : Payload arg) :
    IndependentExit (.apply name [] [arg]) := by
  intro src d s m x a b r
  obtain ⟨value,eval⟩ := payload (d := d) (x := x) r
  have path (n ks) :
      Arrives d (machine (changeMemory s n) x ks (.args (.prim name []) [] [arg]))
        (value.map fun v => machine (changeMemory s n) x ks (.args (.prim name []) [v] [])) := by
    refine collect (ready r n) (eval n) ?_ (fun miss => by rw [miss]; rfl)
    intro v hit
    rw [hit]
    exact ⟨0,.nil _⟩
  apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
  cases value with
  | none =>
    obtain ⟨_,steps,live,stuck⟩ := path s.memory a
    exact Run.stopped (ready r m).live steps live stuck
  | some v =>
    refine Run.silent (a := machine s x a (.args (.prim name []) [v] []))
      (b := machine (changeMemory s m) x b (.args (.prim name []) [v] []))
      (ready r m).live r.live (path s.memory a) (path m b) ?_
    rcases result with rfl | rfl <;>
      cases v <;> try exact Run.stuck r.live (ready r m).live (liveStep r rfl)
    · rename_i data
      exact finish (vs := [.bytes data]) (kind := .Returned) (data := ⟨data.toArray⟩) r
        (by intro _ _ _ _ _; rfl) (fun _ => rfl)
        (by simp [State.isDone,State.isHalted,State.isRunning,r.top])
    · rename_i data
      exact finish (vs := [.bytes data]) (kind := .Reverted) (data := ⟨data.toArray⟩) r
        (by intro _ _ _ _ _; rfl) (fun _ => rfl)
        (by simp [State.isDone,State.isHalted,State.isRunning,r.top])

/-- Accept a whole frozen source or a strict or zero-padded slice of it. -/
def externalExit? : (e : EvmLang.High.Expr) → Option (PLift (IndependentExit e))
  | .apply name [] [arg] => do
    if result : name = "return" ∨ name = "revert" then
      let payload ← payload? arg
      return ⟨exitPayload result payload.down⟩
    else none
  | _ => none

/-- The post-CALL reply idiom is recognized for every local identifier. -/
private theorem recognizesReply (n : Nat) {name : String} (exit : name = "return" ∨ name = "revert") :
    (externalExit? (.apply name [] [.apply "slice" []
      [.apply "evm.returndata" [] [],.literal (.uint 0),.var n]])).isSome = true := by
  rcases exit with rfl | rfl <;> rfl

end Decompiler.High.Track.Erase
