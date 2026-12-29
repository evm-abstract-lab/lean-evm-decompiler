import Decompiler.High.Outline.GuardedResult
import Decompiler.High.Track.RepeatExits

/-!
Keep the actual REVERT in the caller. Inside the pure byte function
only the selected payload and its original prices run. An unaffordable
price or failed operand never reaches the subsequent native action.
-/
namespace Decompiler.High.Outline.Guarded
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open private Decompiler.High.Track.Repeat.revertArgs from Decompiler.High.Track.RepeatExits

private def pending := Kont.collect (.prim "revert" []) [] []

variable {d d' : Document} {s : State} {x y z : Locals} {ks ls : List Kont}
  {R : Machine → Machine → Prop} {p : Site} {ns : List Nat} {err : Nat}

private theorem failureBody {f : Failure} (e : Payload f) (live : s.isDone = false)
    (matchEnv : Matches root x z s.memory) :
    Pair d d' R (machine s x ks (.eval f.source))
      (machine s z (.restore y::pending::ls) (.eval e.body)) := by
  refine e.generated.lowered.run
    (u := Meters f.prices (.apply "revert" [] [f.bytes])) (v := Meters e.fees e.value.term)
    live matchEnv false (by simp) ?_
  intro t active same xs env m _ kept rel
  apply e.paid.run rel.lookup active
  intro w ready unchanged
  let base := withMemory w m
  let locals := xs++x
  let rest := popMany xs ks
  let op := Target.prim "revert" []
  have running : base.isDone = false := ready
  have start : d.step (machine base locals rest (.eval (.apply "revert" [] [f.bytes]))) =
      some (machine base locals rest (.args op [] [f.bytes]),[]) := by rw [step_live running]; rfl
  have operand : d.step (machine base locals rest (.args op [] [f.bytes])) =
      some (machine base locals (pending::rest) (.eval f.bytes),[]) := by rw [step_live running]; rfl
  apply before ((Silent.one start).then (.one operand)) ⟨0,.nil _⟩
  apply value ready rel e.value
  intro v
  have mem : withMemory w m = w := by rw [kept e.pure,← same,← unchanged]; rfl
  rw [mem]
  have collect (doc env k) : Document.step doc (machine w env (pending::k) (.values [v])) =
      some (machine w env k (.args op [v] []),[]) := by rw [step_live ready]; rfl
  exact before (.one (collect d locals rest))
    ((returnFrom ready [v] e.generated.lines.length).then (.one (collect d' y ls)))
    (Decompiler.High.Track.Repeat.revertArgs ready v)

private theorem run (c : Compiled p ns) (first : Bool) (live : s.isDone = false)
    (hit : readTerm (some (contents s.memory)) y p.before = some (.boolean (!first)))
    (found : d'.functions.find? (·.name == err) = some (c.errors err)) :
    Pair d d' R
      (machine s x ks (.eval (if first then p.first.source else p.second.source)))
      (machine s y ls (.eval (p.reject err))) := by
  let op := Target.prim "revert" []
  let outer := pending::ls
  let target := Target.fn err
  let args := [Expr.buffer,p.before]
  let input := [contents s.memory,Scalar.boolean (!first)]
  let env : Locals := [(0,contents s.memory),(1,.boolean (!first))]
  let rest := Kont.restore y::outer
  have start : d'.step (machine s y ls (.eval (p.reject err))) =
      some (machine s y ls (.args op [] [p.call err]),[]) := by rw [step_live live]; rfl
  have next : d'.step (machine s y ls (.args op [] [p.call err])) =
      some (machine s y outer (.eval (p.call err)),[]) := by rw [step_live live]; rfl
  have enter : d'.step (machine s y outer (.eval (p.call err))) =
      some (machine s y outer (.args target [] args),[]) := by rw [step_live live]; rfl
  have allowed : admissibleList true limit args = true :=
    (Bool.and_eq_true _ _).mpr ⟨rfl,(Bool.and_eq_true _ _).mpr ⟨c.front.source,rfl⟩⟩
  have readArgs : readTerms (image s true) y args = some input := by
    change readTerm (image s true) y p.before = _ at hit
    simp only [args,readTerms,readTerm,hit]
    rfl
  have take := evaluateList (d := d') true y outer live target [] args allowed
  rw [readArgs] at take
  have call : d'.step (machine s y outer (.args target (input.reverse++[]) [])) =
      some (machine s env rest (.eval (c.errors err).body),[]) := by
    rw [step_live live]
    change (do
      let f ← d'.functions.find? (fun (v : Func) => v.name == err)
      guard (f.params.length == input.length)
      let xs := (f.params.map Prod.fst).zip input
      some (machine s xs rest (.eval f.body),[])) = _
    rw [found]; rfl
  have begin : d'.step (machine s env rest (.eval (c.errors err).body)) =
      some (machine s env (.choose c.second.body c.first.body::rest) (.eval (.var 1)),[]) := by
    rw [step_live live]; rfl
  have read : d'.step (machine s env (.choose c.second.body c.first.body::rest) (.eval (.var 1))) =
      some (machine s env (.choose c.second.body c.first.body::rest) (.values [.boolean (!first)]),[]) := by
    rw [step_live live]; rfl
  have route : d'.step (machine s env (.choose c.second.body c.first.body::rest) (.values [.boolean (!first)])) =
      some (machine s env rest (.eval (if first then c.first.body else c.second.body)),[]) := by
    rw [step_live live]; cases first <;> rfl
  have matched : Matches root x env s.memory := ⟨fun _ => rfl,fun _ => by decide,by intro i j eq; contradiction⟩
  apply before ⟨0,.nil _⟩ ((Silent.one start).then ((Silent.one next).then ((Silent.one enter).then
    (Silent.then take ((Silent.one call).then ((Silent.one begin).then ((Silent.one read).then (.one route))))))))
  cases first
  · exact failureBody c.second live matched
  · exact failureBody c.first live matched

theorem Compiled.reject {v : Expr} (c : Compiled p ns) (first : Bool)
    (live : s.isDone = false) (stable : Chooses p y first)
    (found : d'.functions.find? (·.name == err) = some (c.errors err)) (a b flag : Scalar)
    (hit : readTerm (image s true) (p.slots.values a b flag ++ y) p.after = some (.boolean false)) :
    Pair d d' R
      (machine s x ks (.eval (if first then p.first.source else p.second.source)))
      (machine s y (p.bind err v::ls)
        (.values [a,b,flag])) := by
  apply before ⟨0,.nil _⟩ (c.choose live a b flag false hit)
  exact run c first live (stable a b flag s.memory) found

end Decompiler.High.Outline.Guarded
