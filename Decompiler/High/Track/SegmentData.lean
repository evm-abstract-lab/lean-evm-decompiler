import Decompiler.High.Track.Segment

/-!
Data operations in an unchanged loop body. A postcondition describes only
normal returns. The two machines still match operand failures, native
charges and terminal exits before reaching either continuation.
-/
namespace Decompiler.High.Track.Segment
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Decompiler.High.Track.Scoped.scalar from Decompiler.High.Track.LoopData

variable {m : ByteArray} {x : Locals} {Q : Post} {K : OnTransfer}

theorem term {e : EvmLang.High.Expr} {limit : Nat} (ok : Simplify.admissible true limit e = true)
    (after : ∀ v, fetch m x e = some v → Q m x [v]) : Segment m x e Q K := by
  intro src d n s a b r mem next _
  subst m
  exact Decompiler.High.Track.Scoped.scalar r ok (fun v hit => next r (after v hit))

theorem tuple {es : List EvmLang.High.Expr} {limit : Nat}
    (ok : Simplify.admissibleList true limit es = true)
    (after : ∀ vs, readTerms (some (.bytes m.data.toList)) x es = some vs → Q m x vs) :
    Segment m x (.tuple es) Q K := by
  intro src d n s a b r mem next _
  subst m
  apply Scoped.Follows.step (liveStep r rfl) (liveStep r rfl)
  apply Scoped.arguments r ok
  intro vs read
  apply Scoped.Follows.step (liveStep r rfl) (liveStep r rfl)
  rw [List.append_nil,List.reverse_reverse]
  exact next r (after vs read)

theorem store {rhs : EvmLang.High.Expr} {limit : Nat}
    (ok : Simplify.admissible true limit rhs = true)
    (after : ∀ bs, fetch m x rhs = some (.bytes bs) → Q ⟨bs.toArray⟩ x [.unit]) :
    Segment m x (.setBuffer rhs) Q K := by
  intro src d n s a b r mem next _
  subst m
  apply Scoped.Follows.step (liveStep r rfl) (liveStep r rfl)
  apply Decompiler.High.Track.Scoped.scalar r ok
  intro v hit
  cases v <;> try exact .ofRun (.stuck r.live r.live (liveStep r rfl))
  case bytes bs =>
    exact Scoped.Follows.step (liveStep r rfl) (liveStep r rfl)
      (next (Erase.ready r ⟨bs.toArray⟩) (after bs hit))

theorem independent {name : String} {es : List EvmLang.High.Expr} {limit : Nat}
    (ok : Simplify.admissibleList true limit es = true) (safe : Track.independent name = true)
    (after : ∀ vs, Q m x vs) : Segment m x (.apply name [] es) Q K := by
  intro src d n s a b r mem next _
  apply Scoped.Follows.step (liveStep r rfl) (liveStep r rfl)
  apply Scoped.arguments r ok
  intro vs _
  rw [List.append_nil]
  have enters := independent_enters safe
  cases hit : EvmLang.High.native name vs s with
  | none =>
    refine Scoped.Follows.ofRun (Run.stuck r.live r.live ?_)
    rw [step_live r.live,enters,List.reverse_reverse,hit]
    rfl
  | some output =>
    obtain ⟨t,vals,events⟩ := output
    obtain ⟨_,top,resume⟩ := independent_step safe r hit m
    apply Scoped.Follows.step (nativeStep r enters hit top) (nativeStep r enters hit top)
    cases done : t.isDone with
    | true => exact .ofRun (.endAt done done)
    | false =>
      obtain ⟨ready,same⟩ := resume done
      exact next ready (by rw [same,mem]; exact after vals)

private theorem packedWord {v data : Scalar}
    (hit : oneValue "pack_bytes" [.uint 256] [v] = some data) :
    ∃ w : UInt256, data = Bytes.snapshot (IR.be32 w) := by
  have pack (w : UInt256) : oneValue "pack_bytes" [.uint 256] [.uint w] =
      some (Bytes.snapshot (IR.be32 w)) := by
    have encoded : pureValues "pack_bytes" [.uint 256] [.uint w] =
        some [Bytes.snapshot (IR.be32 w)] := Bytes.packValue false w
    rw [oneValue,encoded]
    rfl
  cases v <;> try contradiction
  all_goals
    rename_i w
    exact ⟨w,Option.some.inj (hit.symm.trans (pack w))⟩

/-- A successful full-width store writes exactly the packed word at the
    known destination, even when the value register is unconstrained. -/
theorem wordStore {pointer value : Nat} {target : UInt256}
    (addr : x.lookup pointer = some (.uint target))
    (after : ∀ w : UInt256, Q (MachineState.writeBytes m (IR.be32 w) target.toNat) x [.unit]) :
    Segment m x (.setBuffer (.apply "overlay" []
      [.buffer,.var pointer,.apply "pack_bytes" [.uint 256] [.var value]])) Q K := by
  apply store (limit := max pointer value + 1)
  · have hp := Nat.lt_succ_of_le (Nat.le_max_left pointer value)
    have hv := Nat.lt_succ_of_le (Nat.le_max_right pointer value)
    simp only [admissible,admissibleList,hp,hv,decide_true]
    rfl
  intro bs hit
  cases found : x.lookup value with
  | none => simp [fetch,readTerm,readTerms,addr,found] at hit
  | some v =>
    simp only [fetch,readTerm,readTerms,addr,found,bind,Option.pure_def,Option.bind_some] at hit
    cases packed : oneValue "pack_bytes" [.uint 256] [v] <;> rw [packed] at hit
    · contradiction
    obtain ⟨w,rfl⟩ := packedWord packed
    change some (Bytes.snapshot (MachineState.writeBytes ⟨m.data.toList.toArray⟩
      ⟨(IR.be32 w).data.toList.toArray⟩ target.toNat)) = some (.bytes bs) at hit
    simp [Bytes.snapshot] at hit
    rw [← hit]
    simpa using after w

end Decompiler.High.Track.Segment
