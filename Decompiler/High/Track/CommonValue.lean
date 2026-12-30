import Decompiler.High.Track.CommonAliases
import Decompiler.High.Track.CommonEffect

namespace Decompiler.High.Track.Common
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

variable {q : Table} {u v e : EvmLang.High.Expr} {fs : List Fee} {n k : Nat}

/-- The new expression reads only names below `n`. Each retained entry
    has both its name and all its operands below `n` as well. -/
private theorem installed {m : ByteArray} {env : Locals} {w : Scalar}
    (pre : available q m env) (pure : simple n e = true) (hit : compute env e = some w) :
    available (save q n e) m ((n,w)::env) := by
  have older (i : Nat) (low : i < n) : ((n,w)::env).lookup i = env.lookup i := by
    simp [List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt low)]
  intro i f mem
  rcases List.mem_cons.mp mem with eq | kept
  · cases eq
    refine ⟨pure,?_⟩
    simpa [List.lookup] using ((compute_congr older e pure).trans hit).symm
  · obtain ⟨prior,below⟩ := List.mem_filter.mp (List.mem_of_mem_take kept)
    have low : i < n := by simpa using below
    obtain ⟨ok,value⟩ := pre i f prior
    refine ⟨ok,?_⟩
    rw [older i low,value]
    exact compute_congr (fun j lt => (older j (Nat.lt_trans lt low)).symm) f ok

/-- At the end of a block, stop without consulting its caller. Inside a
    binding or a sequence, account for every value and the exact locals
    returned to its continuation. -/
def Claim (inner : Bool) (q : Table) (e f : EvmLang.High.Expr) : Prop :=
  if inner then Gives q e f else Safe q e f

private def records (q : Table) (n : Nat) (key : EvmLang.High.Expr) : Post :=
  fun m x vs => ∃ w, vs = [w] ∧ available (save q n key) m ((n,w)::x)

/-- Keep the old charge list even if the operand now names a prior value.
    Install the normalized expression as evidence only on successful return. -/
private theorem readValue {key f : EvmLang.High.Expr}
    (source : simple n e = true) (fresh : simple n f = true) (pure : simple n key = true)
    (same : ∀ {m env}, available q m env → compute env f = compute env e)
    (memo : ∀ {m env}, available q m env → compute env key = compute env e) :
    Prefix (available q) (.meter fs e) (.meter fs f) (records q n key) := by
  intro src d s x a b ready pre after
  conv => rhs; rw [← List.map_id fs]
  apply metered id (fun _ _ => rfl) ready
  intro t rt _
  have first := evaluate (d := d) x a rt.live e source
  cases hit : compute x e with
  | none =>
    rw [hit] at first
    obtain ⟨_,steps,active,stuck⟩ := first
    exact Run.stopped rt.live steps active stuck
  | some w =>
    have second := evaluate (d := d) x b rt.live f fresh
    rw [hit] at first
    rw [same pre,hit] at second
    exact Run.silent (a := machine t x a (.values [w])) (b := machine t x b (.values [w]))
      rt.live rt.live first second (after rt ⟨w,rfl,installed pre pure ((memo pre).trans hit)⟩)

private theorem bound {key e' : EvmLang.High.Expr} {inner : Bool}
    (first : Prefix (available q) e e' (records q n key)) (tail : Claim inner (save q n key) u v) :
    Claim inner q (.bind false [some n] e u) (.bind false [some n] e' v) := by
  cases inner with
  | false => exact Tail.bind first (fun h => h) tail
  | true =>
    intro src d s x a b r pre after
    apply Run.step (liveStep r rfl) (liveStep r rfl)
    apply first r pre
    rintro t _ ready ⟨w,rfl,post⟩
    have enter (body ks) : d.step (machine t x (.bind [some n] body::ks) (.values [w])) =
        some (machine t ((n,w)::x) (.pop 1::ks) (.eval body),[]) := by
      apply liveStep ready; cases w <;> rfl
    apply Run.step (enter u a) (enter v b)
    apply (show Gives (save q n key) u v from tail) ready post
    intro z vs active _
    exact Run.step (liveStep active rfl) (liveStep active rfl) (after active trivial)

theorem remember {inner : Bool} (pure : simple n e = true)
    (fresh : simple n (normalize q e) = true) (tail : Claim inner (save q n (normalize q e)) u v) :
    Claim inner q (.bind false [some n] (.meter fs e) u) (.bind false [some n] (.meter fs e) v) :=
  bound (readValue pure pure fresh (fun _ => rfl) (fun h => normalize_ok h _)) tail

theorem reuse {inner : Bool} (pure : simple n e = true) (old : (k,normalize q e) ∈ q)
    (lt : k < n) (tail : Claim inner (save q n (.var k)) u v) :
    Claim inner q (.bind false [some n] (.meter fs e) u) (.bind false [some n] (.meter fs (.var k)) v) := by
  have same {m env} (h : available q m env) : compute env (.var k) = compute env e :=
    (h _ _ old).2.trans (normalize_ok h e)
  have simpleRead : simple n (.var k) = true := decide_eq_true lt
  exact bound (readValue pure simpleRead simpleRead same same) tail

end Decompiler.High.Track.Common
