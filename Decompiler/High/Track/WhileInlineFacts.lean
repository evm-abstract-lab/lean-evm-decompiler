import Decompiler.High.Track.WhileTest

/-!
Paths in the replacement are ordinary forward operand paths. They are
computed together with the new operand and do not depend on the names
or values assigned to other locals at runtime.
-/
namespace Decompiler.High.Track.WhileTest.Inline
open EvmLang EvmLang.High

def atPath : Expr → Path → Option Expr
  | e, [] => some e
  | .apply _ _ es, i::is => es[i]?.bind (fun e => atPath e is)
  | _, _ => none
termination_by structural _ p => p

mutual
/-- Every reported path points to the original variable and to the
    inserted operand in the actual transformed expression. -/
theorem located (n : Nat) (value e : Expr) (path : Path)
    (hit : path ∈ (insert n value e).2) :
    atPath e path = some (.var n) ∧ atPath (insert n value e).1 path = some value := by
  cases e <;> try solve | simp [insert] at hit
  case var i =>
    by_cases same : i = n
    · subst i
      have nil : path = [] := by simpa [insert] using hit
      subst path
      simp [atPath,insert]
    · simp [insert,same] at hit
  case apply op fs es =>
    obtain ⟨j,p,a,b,same,src,dst,left,right⟩ := locatedArgs n value 0 es path hit
    rw [same,Nat.zero_add]
    simp [atPath,insert,src,dst,left,right]
termination_by structural e

private theorem locatedArgs (n : Nat) (value : Expr) (first : Nat) (es : List Expr) (path : Path)
    (hit : path ∈ (insertArgs n value first es).2) :
    ∃ j p a b, path = (first+j)::p ∧ es[j]? = some a ∧
      (insertArgs n value first es).1[j]? = some b ∧
      atPath a p = some (.var n) ∧ atPath b p = some value := by
  cases es with
  | nil => simp [insertArgs] at hit
  | cons e es =>
    simp only [insertArgs,List.mem_append] at hit
    rcases hit with head | rest
    · obtain ⟨p,here,rfl⟩ := List.mem_map.mp head
      exact ⟨0,p,e,(insert n value e).1,rfl,rfl,rfl,located n value e p here⟩
    · obtain ⟨j,p,a,b,same,src,dst,found⟩ := locatedArgs n value (first+1) es path rest
      refine ⟨j+1,p,a,b,?_,src,dst,found⟩
      rwa [show first + (j+1) = first+1+j from by omega]
termination_by structural es
end

end Decompiler.High.Track.WhileTest.Inline

namespace Decompiler.High.Track.WhileTest
open EvmLang EvmLang.High

private theorem same_operands {c : Condition.Comparison true} {test : Expr}
    (selected : Condition.comparison? true test = some c) :
    ∃ src dst args, c.original = .apply src [] args ∧ c.changed = .apply dst [] args := by
  unfold Condition.comparison? at selected
  split at selected <;> try contradiction
  split at selected <;> try contradiction
  split at selected <;> try contradiction
  simp only [bind,Option.bind_eq_some_iff] at selected
  obtain ⟨_,_,selected⟩ := selected
  split at selected <;> try contradiction
  cases selected
  exact ⟨_,_,_,rfl,rfl⟩

/-- A reported location recovers both original meter boundaries and
    the exact operand path in the old and new comparisons. The read's
    private scope still applies to the original body. -/
theorem inlined_path {i temp : Nat} {e : Expr} {result : Header i temp e} {site : Inlined}
    (found : header? i temp e = some result)
    (inline : result.site.inlined = some site) :
    ∃ n read old fresh, result.site.nested = true ∧
      result.counter.scope = Simplify.Scope.hide n ∧
      Simplify.admissible true 65536 read = true ∧
      result.site.gate.all (Choice.independent n) = true ∧
      e = .meter result.site.first (.bind false [some n] (.meter site.fees read)
        (.meter result.site.gate (.branch old (.exitLoop (.var i)) result.counter.body))) ∧
      result.counter.condition = .meter result.site.first (.meter site.fees (.meter result.site.gate fresh)) ∧
      Inline.atPath old site.path = some (.var n) ∧ Inline.atPath fresh site.path = some read := by
  unfold header? at found
  split at found <;> try contradiction
  all_goals
    simp only [bind,Option.bind_eq_some_iff] at found
    obtain ⟨c,pick,found⟩ := found
    split at found <;> try contradiction
  · cases found
    contradiction
  rename_i first n load gate test j body checked
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  split at found
  · split at found
    · split at found
      · cases found
        cases inline
        rename_i fees value _ _ allowed _ path hit
        obtain ⟨left,right⟩ := Inline.located n value c.changed path (by rw [hit]; simp)
        have source : Inline.atPath test path = some (.var n) := by
          obtain ⟨_,_,_,original,changed⟩ := same_operands pick
          rw [checked.2.1,original]
          rw [changed] at left
          cases path with
          | nil => simp [Inline.atPath] at left
          | cons => exact left
        refine ⟨n,value,test,(Inline.insert n value c.changed).1,
          rfl,rfl,allowed.1,allowed.2,?_,rfl,source,right⟩
        exact congrArg (fun k => Expr.meter first (.bind false [some n] (.meter fees value)
          (.meter gate (.branch test (.exitLoop (.var k)) body)))) checked.1
      · cases found; contradiction
    · cases found; contradiction
  · cases found; contradiction

end Decompiler.High.Track.WhileTest
