import Decompiler.High.Track.FillLoop
import Decompiler.High.Track.Passive
import Decompiler.High.Track.CopyLimits
import Decompiler.High.Track.WordSources

/-!
The first possible destination protects a prefix of memory on every
successful return, including returns reached through a passive suffix.
Keep only complete words, including variable addresses whose largest
possible value still fits. Never infer how many iterations execute.
-/
namespace Decompiler.High.Track.WordFill
open EvmLang EvmLang.High EvmSemantics EVM
open Simplify (admissibleList readTerm readTerms)
open private Sources.resolved_interval from Decompiler.High.Track.WordSources

def Plan.run (r : Plan) (dst input : EvmLang.High.Expr) : EvmLang.High.Expr :=
  .bind true [some r.reg,some (r.reg+1)] (.tuple [dst,input]) (.loop r.types r.body)

def before (q : Context) (lo : Nat) : Context :=
  CopyLimits.after q (.bounded lo UInt256.size) .unsigned

private def Same (old : ByteArray) (lo : Nat) (m : ByteArray) :=
  ∀ i, i+32 ≤ lo → MachineState.readWord m i = MachineState.readWord old i

private theorem stable (old : ByteArray) (lo : Nat) : Stable lo (Same old lo) := by
  intro m addr w prior left i fit
  rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (by omega)]
  exact prior i fit

private theorem recover {q : Context} {m z : ByteArray} {lo : Nat} {x : Locals}
    (start : q.holds m x) (same : Same m lo z) : (before q lo).holds z x := by
  obtain ⟨cells,known,dynamic,initial⟩ :=
    CopyLimits.retained q (.bounded lo UInt256.size) .unsigned
  simp only [Info.interval?,CopyLimits.Apart,reduceCtorEq,false_and,exists_false,false_or,
    Option.some.injEq,exists_eq_left',or_false,and_false] at cells known dynamic initial
  refine ⟨?_,start.definitions,?_,fun h => (initial.mp h).elim⟩
  · intro i v atI
    obtain ⟨seen,fit⟩ := (cells i v).mp atI
    exact (same _ fit).trans (start.contents i v seen)
  intro key k atI
  cases key with
  | const i =>
    obtain ⟨seen,fit⟩ := (known i k).mp atI
    obtain ⟨a,whereAt,value⟩ := start.shared _ _ seen
    cases whereAt
    exact ⟨i,rfl,by rw [same _ fit];exact value⟩
  | var n =>
    obtain ⟨seen,⟨a,b⟩,range,fit⟩ := (dynamic n k).mp atI
    obtain ⟨i,whereAt,value⟩ := start.shared _ _ seen
    have top := (Sources.resolved_interval start whereAt range).2
    exact ⟨i,whereAt,by rw [same i (Nat.le_trans (Nat.add_le_add_right top 32) fit)];exact value⟩

private theorem pair {m : ByteArray} {x : Locals} {dst input : EvmLang.High.Expr} {vs}
    (hit : readTerms (some (.bytes m.data.toList)) x [dst,input] = some vs) :
    ∃ v u, vs = [v,u] ∧ fetch m x dst = some v := by
  cases a : fetch m x dst <;> cases b : fetch m x input <;>
    simp [fetch,readTerms] at a b hit
  all_goals simp [a,b] at hit
  exact ⟨_,_,hit.symm,rfl⟩

theorem fill {q : Context} {r : Plan} {dst input u : EvmLang.High.Expr}
    {ns : List (Option Nat)} {fees : List Fee} {k lo hi a b : Nat}
    (args : admissibleList true k [dst,input] = true)
    (start : (Fact.atom q dst).info.interval? = some (lo,hi)) (room : hi+32 < UInt256.size)
    (stop : (q.get r.last).interval? = some (a,b)) (fits : b+32 ≤ UInt256.size)
    (safe : independent r.read = true) (early : r.last < r.reg) (tail : Passive u) :
    let e := EvmLang.High.Expr.bind false ns (.meter fees (r.run dst input)) u
    Prefix q.holds e e (fun z y _ => (before q lo).holds z y) := by
  dsimp only
  apply Segment.prefix
  intro m x pre
  have space : Space x r.last := by
    intro v lookup
    obtain ⟨w,rfl,_,upper⟩ := Info.interval (pre.definitions.1 r.last v lookup) stop
    exact ⟨w,rfl,by omega⟩
  apply Segment.thenPassive
  case tail => exact @tail
  apply Segment.meter
  apply Segment.bind (R := fun t y vs =>
    t = m ∧ y = x ∧ readTerms (some (.bytes m.data.toList)) x [dst,input] = some vs)
  · apply Segment.tuple args
    exact fun _ hit => ⟨rfl,rfl,hit⟩
  intro z y vs facts _
  obtain ⟨rfl,rfl,hit⟩ := facts
  obtain ⟨v,t,rfl,seen⟩ := pair hit
  obtain ⟨p,rfl,lower,upper⟩ := Info.interval ((Fact.atom _ _).sound pre seen) start
  dsimp only
  apply loop (r := r) (x := _) (a := p) (u := t) safe early space (stable _ _)
  · intro _ _; rfl
  · exact ⟨lower,by omega⟩
  · intro endMem env _ preserved restored _
    exact ⟨restored,recover pre preserved⟩

end Decompiler.High.Track.WordFill
