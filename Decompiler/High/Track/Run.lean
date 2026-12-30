import Decompiler.High.Simplify.Terms

/-!
Checked prefix transformations. Once the continuations coincide, both
machines execute exactly the same code, even if the suffix diverges.
Before then, native transitions have identical event lists. Each source
step unmatched by the target strictly reduces the remaining silent rank.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

private inductive Walk (d : Document) : Nat → Machine → Machine → Prop where
  | same (m) : Walk d 0 m m
  | closed {x y : Machine} : x.done = y.done → d.step x = none → Walk d 0 x y
  | paid {k x y a b es} : d.step x = some (a,es) → d.step y = some (b,es) →
      Walk d k a b → Walk d 0 x y
  | before {k x y a} : y.done = false → d.step x = some (a,[]) → Walk d k a y →
      Walk d (k+1) x y
  | after {k x y b} : x.done = false → d.step y = some (b,[]) → Walk d k x b →
      Walk d k x y
  /-- A matched physical step, possibly repeated indefinitely. The
      child does not have to terminate. On return it may resume a
      transformation with a new finite silent rank. -/
  | sync {x y} {R : Machine → Machine → Prop} {post : Nat → Machine → Machine → Prop}
      (current : R x y)
      (advance : ∀ p q, R p q → p.done = q.done ∧
        ∀ t es, d.step p = some (t,es) → ∃ u, d.step q = some (u,es) ∧ (R t u ∨ ∃ i, post i t u))
      (resume : ∀ i t u, post i t u → Walk d i t u) : Walk d 0 x y

def Run (d : Document) (x y : Machine) := ∃ k, Walk d k x y

namespace Run
variable {d : Document} {x y a b : Machine} {es : List Event}

theorem same (m : Machine) : Run d m m := ⟨_,.same m⟩

theorem stuck (live : x.done = false) (active : y.done = false)
    (blocked : d.step x = none) : Run d x y :=
  ⟨_,.closed (live.trans active.symm) blocked⟩

theorem endAt (left : x.done = true) (right : y.done = true) : Run d x y :=
  ⟨_,.closed (left.trans right.symm) (Document.halted left)⟩

theorem step (one : d.step x = some (a,es)) (two : d.step y = some (b,es))
    (rest : Run d a b) : Run d x y := by
  obtain ⟨k,h⟩ := rest
  exact ⟨_,.paid one two h⟩

theorem sync (R : Machine → Machine → Prop) (current : R x y)
    (advance : ∀ p q, R p q → p.done = q.done ∧
      ∀ t es, d.step p = some (t,es) → ∃ u, d.step q = some (u,es) ∧ (R t u ∨ Run d t u)) :
    Run d x y :=
  ⟨_,.sync (post := Walk d) current advance (fun _ _ _ done => done)⟩

private theorem live (step : d.step x = some (y,es)) : x.done = false := by
  cases h : x.done
  · rfl
  · rw [Document.halted h] at step; contradiction

theorem left (active : y.done = false) (path : Silent d x a) (last : Run d a y) :
    Run d x y := by
  suffices aux : ∀ {n s events t}, Steps (language d) n s events t →
      events = [] → Run d t y → Run d s y by
    obtain ⟨n,h⟩ := path
    exact aux h rfl last
  intro n s events t p
  induction p with
  | nil => exact fun _ h => h
  | cons one _ ih =>
    intro eq tail
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    obtain ⟨k,h⟩ := ih rfl tail
    exact ⟨_,.before active one h⟩

theorem right (active : x.done = false) (path : Silent d y b) (last : Run d x b) :
    Run d x y := by
  suffices aux : ∀ {n s events t}, Steps (language d) n s events t →
      events = [] → Run d x t → Run d x s by
    obtain ⟨n,h⟩ := path
    exact aux h rfl last
  intro n s events t p
  induction p with
  | nil => exact fun _ h => h
  | cons one _ ih =>
    intro eq tail
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    obtain ⟨k,h⟩ := ih rfl tail
    exact ⟨_,.after active one h⟩

theorem silent (active : y.done = false) (reached : a.done = false)
    (first : Silent d x a) (second : Silent d y b) (last : Run d a b) :
    Run d x y := left active first (right reached second last)

theorem stopped (active : y.done = false) (first : Silent d x a)
    (reached : a.done = false) (bad : d.step a = none) : Run d x y :=
  left active first (stuck reached active bad)

/-- Entering a sequence or binding on the right is silent. A block
    inheriting prices from an erased write can already be past that step. -/
theorem entered (run : Run d x y) (advance : d.step y = some (b,[])) (active : b.done = false) :
    Run d x b := by
  obtain ⟨_,path⟩ := run
  induction path with
  | same => exact left active (.one advance) (same _)
  | closed done absent => exact stuck (done.trans (live advance)) active absent
  | paid one two rest =>
    cases Option.some.inj (advance.symm.trans two)
    exact ⟨_,.before active one rest⟩
  | before _ one _ ih => exact left active (.one one) (ih advance)
  | after _ two rest =>
    cases Option.some.inj (advance.symm.trans two)
    exact ⟨_,rest⟩
  | @sync x y R post current move resume =>
    obtain ⟨done,step⟩ := move _ _ current
    cases hit : d.step x with
    | none => exact stuck (done.trans (live advance)) active hit
    | some result =>
      obtain ⟨t,es⟩ := result
      obtain ⟨q,other,last⟩ := step _ _ hit
      cases Option.some.inj (advance.symm.trans other)
      refine left active (.one hit) ?_
      rcases last with again | ⟨_,endAt⟩
      · exact ⟨_,.sync again move resume⟩
      · exact ⟨_,resume _ _ _ endAt⟩

private theorem simulation (d : Document) : Simulation (language d) (language d) (Walk d) where
  finished := by
    intro k x y h
    cases h with
    | same => rfl
    | closed h _ => exact h
    | paid l r _ => exact (live l).trans (live r).symm
    | before active l _ => exact (live l).trans active.symm
    | after active r _ => exact active.trans (live r).symm
    | sync start move _ => exact (move _ _ start).1
  advance := by
    intro k x y z events h
    induction h with
    | same => exact fun step => ⟨_,_,1,Steps.one step,.same _,by omega⟩
    | closed _ blocked =>
      intro actual
      change d.step _ = _ at actual
      rw [blocked] at actual; contradiction
    | paid l r rest =>
      intro actual
      cases Option.some.inj (l.symm.trans actual)
      exact ⟨_,_,1,Steps.one r,rest,by omega⟩
    | before _ one rest =>
      intro actual
      cases Option.some.inj (one.symm.trans actual)
      exact ⟨_,_,0,.nil _,rest,by omega⟩
    | after _ step _ ih =>
      intro actual
      obtain ⟨j,w,n,path,last,_⟩ := ih actual
      exact ⟨j,w,n+1,.cons step path,last,by omega⟩
    | sync start move resume =>
      intro actual
      obtain ⟨q,other,next⟩ := (move _ _ start).2 _ _ actual
      rcases next with again | ⟨_,last⟩
      · exact ⟨_,_,1,Steps.one other,.sync again move resume,by omega⟩
      · exact ⟨_,_,1,Steps.one other,resume _ _ _ last,by omega⟩

private theorem body (d : Document) (e : Expr) :
    language {d with body := e} = language d := rfl

/-- Input.start supplies empty memory and empty return data only at
    message entry. Internal regions may have either input populated.
    The precompile dispatch has no transformed continuation. -/
def fromFresh {src d v} (valid : Certificate src d)
    (sound : ∀ s, Ready ⟨d.code.toArray⟩ s → s.memory = .empty → s.activeWords = 0 →
      s.returnData = .empty → Run d (machine s [] [] (.eval d.body)) (machine s [] [] (.eval v))) :
    Certificate src {d with body := v} := by
  have sim : Simulation (language d) (language {d with body := v}) (Walk d) := by
    rw [body]; exact simulation d
  apply transport valid sim
  intro i
  change Run d (machine ((input i).start d.code) [] [] (.start d.body))
    (machine ((input i).start d.code) [] [] (.start v))
  let s := (input i).start d.code
  have enter (e : Expr) : d.step (machine s [] [] (.start e)) =
      if precompileActive s then
        (do let (t,es) ← dispatchPrecompile s
            some (machine t [] [] (.values []),es))
      else some (machine s [] [] (.eval e),[]) := by
    rw [step_live (show s.isDone = false from rfl)]
    simp only [transition]
    split <;> rfl
  cases active : precompileActive s with
  | false =>
    have h (e) := enter e
    simp only [active,Bool.false_eq_true,ite_false] at h
    exact step (h _) (h _) (sound s ⟨rfl,rfl,rfl,rfl,active⟩ rfl rfl rfl)
  | true =>
    have eq : d.step (machine s [] [] (.start d.body)) = d.step (machine s [] [] (.start v)) := by
      rw [enter,enter,active]; rfl
    cases out : d.step (machine s [] [] (.start d.body)) with
    | none => exact stuck rfl rfl out
    | some stepResult =>
      obtain ⟨m,es⟩ := stepResult
      exact step out (eq.symm.trans out) (same m)

def fromEntry {src d v} (valid : Certificate src d)
    (sound : ∀ s, Ready ⟨d.code.toArray⟩ s → s.memory = .empty → s.activeWords = 0 →
      Run d (machine s [] [] (.eval d.body)) (machine s [] [] (.eval v))) :
    Certificate src {d with body := v} :=
  fromFresh valid (fun s live empty words _ => sound s live empty words)

def fromStart {src d v} (valid : Certificate src d)
    (sound : ∀ s, Ready ⟨d.code.toArray⟩ s → s.memory = .empty →
      Run d (machine s [] [] (.eval d.body)) (machine s [] [] (.eval v))) :
    Certificate src {d with body := v} :=
  fromEntry valid (fun s live empty _ => sound s live empty)

def certify {src u v} (a : Flow.Region src 0 []) (old : a.body = u)
    (sound : ∀ d s, Ready src s → Run d (machine s [] [] (.eval u)) (machine s [] [] (.eval v))) :
    Certificate src ⟨[],v,src.data.toList,.evm64⟩ := by
  subst u
  apply fromStart (startRegion a)
  intro s ready _
  exact sound _ s (by cases src; simpa using ready)

end Run
end Decompiler.High.Track
