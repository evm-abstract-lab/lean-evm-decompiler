import Decompiler.High.Track.TailAssign.Stack

/-!
At a terminal scalar expression the original block first releases its
locals, binds the temporary and assigns the destination. The new block
updates that same destination through the private locals, then releases
them. A nonlocal control transfer skips the pending assignment entirely.
-/
namespace Decompiler.High.Track.TailAssign
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured
open private Simplify.Stacks.untouched from Decompiler.High.Simplify.Stack

variable {d : Document} {s : State} {x y : Locals} {a b : List Kont}
  {ks : List Nat} {i k : Nat} {v : Scalar} {e : Expr} {l r u t : Machine}

theorem names_update (write : update.run i v x = some y) : names y = names x := by
  induction x generalizing y with
  | nil => rw [update.nil] at write; contradiction
  | cons pair rest ih =>
    obtain ⟨n,w⟩ := pair
    rw [update.cons] at write
    split at write
    · cases write; rfl
    · cases sub : update.run i v rest with
      | none => simp [sub] at write
      | some zs =>
        simp [sub] at write
        subst y
        exact congrArg (n :: ·) (ih sub)

theorem splitNames {ids : List Nat} (shape : names x = ids ++ ks) :
    ∃ front rest : Locals, x = front ++ rest ∧ names front = ids ∧ names rest = ks := by
  refine ⟨x.take ids.length,x.drop ids.length,(List.take_append_drop ..).symm,?_,?_⟩
  all_goals simp [names,List.map_take,List.map_drop,show x.map Prod.fst = ids ++ ks from shape]

private theorem dropAll {c : Control} (pops : List Nat) (live : s.isDone = false)
    (pop : ∀ env stack n, transition d (machine s env (.pop n::stack) c) =
      some (machine s (List.drop n env) stack c,[])) :
    Silent d (machine s x (pops.map Kont.pop ++ a) c)
      (machine s (x.drop pops.sum) a c) := by
  induction pops generalizing x with
  | nil => exact ⟨0,.nil _⟩
  | cons n rest ih =>
    apply Silent.then (.one ((step_live live).trans (pop ..)))
    rw [List.sum_cons,← List.drop_drop]
    exact ih

private theorem assigned (live : s.isDone = false) (write : update.run i v x = some y) :
    Silent d (machine s x (.assign i::a) (.values [v])) (machine s y a (.values [.unit])) := by
  apply Silent.one
  rw [step_live live,update.step,write]
  rfl

private theorem followed (first : d.step l = some (u,[])) (more : Silent d u t) :
    Segment (language d) l [] t := by
  obtain ⟨n,path⟩ := more
  exact ⟨n,.cons first path⟩

private theorem positive (first : Silent d (machine s x a (.eval e)) (machine s x a (.values [v])))
    (more : Silent d (machine s x a (.values [v])) t) :
    Segment (language d) (machine s x a (.eval e)) [] t := by
  obtain ⟨n,path⟩ := first
  obtain ⟨m,rest⟩ := more
  cases n with
  | zero => cases path
  | succ n => exact ⟨m+n,path.append rest⟩

private theorem blocked (right : d.step r = some (u,[])) (ready : u.done = false)
    (path : Silent d l t) (live : t.done = false) (bad : d.step t = none) : Moves d k l r := by
  obtain ⟨n,steps⟩ := path
  cases n with
  | zero => cases steps; exact Moves.stuck bad
  | succ n => exact Moves.segments ⟨n,steps⟩ ⟨0,Steps.one right⟩ ready (.closed (live.trans ready.symm) bad)

namespace Pending
variable (p : Pending)

private theorem release {c : Control} (live : s.isDone = false) (front : Locals)
    (shape : names front = p.keys)
    (pop : ∀ env stack n, transition d (machine s env (.pop n::stack) c) =
      some (machine s (List.drop n env) stack c,[])) :
    Silent d (machine s (front++x) (p.right a) c) (machine s x a c) := by
  have count : p.pops.sum = front.length := by rw [p.count,← shape]; simp [names]
  simpa only [right,count,List.drop_left] using dropAll (x := front++x) (a := a) p.pops live pop

/-- A transfer through a pending statement drops the original temporary
    continuation as well as all the scopes preceding the assignment. -/
theorem escape {jump : Option (List Scalar)} (live : s.isDone = false)
    (stack : Frames ks a b) (shape : names x = p.keys ++ ks)
    (first : d.step l = some (machine s x (p.left a) (.transfer jump),[]))
    (other : d.step r = some (machine s x (p.right b) (.transfer jump),[])) : Moves d k l r := by
  obtain ⟨front,rest,rfl,head,tail⟩ := splitNames shape
  have drop (bs : List Kont) :=
    p.release (d := d) (x := rest) (a := bs) (c := .transfer jump) live front head (fun _ _ _ => rfl)
  have skip : d.step (machine s rest (p.saved::a) (.transfer jump)) =
      some (machine s rest a (.transfer jump),[]) := by rw [step_live live]; rfl
  rw [← tail] at stack
  exact Moves.segments (followed first ((drop _).then (.one skip))) (followed other (drop _))
    live (.transfer stack)

private theorem installed {i t : Nat} (job : p.job = .one i t) (live : s.isDone = false) :
    Silent d (machine s x (p.saved::a) (.values [v]))
      (machine s ((t,v)::x) (.assign i::.pop 1::a) (.values [v])) := by
  let entry := machine s ((t,v)::x) (.pop 1::a) (.eval (.assign i (.var t)))
  let load := machine s ((t,v)::x) (.assign i::.pop 1::a) (.eval (.var t))
  refine (Silent.one (b := entry) ?_).then ((Silent.one (b := load) ?_).then (.one ?_))
  · rw [step_live live,saved,job,Action.temps,Action.emit,bindStep]
    cases v <;> rfl
  · rw [step_live live]; rfl
  · rw [step_live live]
    change (do let z ← List.lookup t ((t,v)::x)
               some (machine s ((t,v)::x) (.assign i::.pop 1::a) (.values [z]),[])) = _
    rw [show List.lookup t ((t,v)::x) = some v by simp]
    rfl

/-- Evaluate the actual final expression before attempting either
    assignment. A lookup failure or ill-typed primitive is still stuck. -/
theorem terminal {i t : Nat} (job : p.job = .one i t) (diff : i ≠ t) (live : s.isDone = false) (stack : Frames ks a b)
    (shape : names x = p.keys ++ ks) (ok : admissible true 65536 e = true) :
    Moves d k (machine s x (p.left a) (.eval e)) (machine s x (p.right b) (.eval (.assign i e))) := by
  have openAssign : d.step (machine s x (p.right b) (.eval (.assign i e))) =
      some (machine s x (.assign i::p.right b) (.eval e),[]) := by rw [step_live live]; rfl
  have source := evaluateWith (d := d) true x (p.left a) live e ok
  have target := evaluateWith (d := d) true x (.assign i::p.right b) live e ok
  cases val : readTerm (image s true) x e with
  | none =>
    rw [val] at source
    obtain ⟨_,path,ready,stuck⟩ := source
    exact blocked openAssign live path ready stuck
  | some z =>
    rw [val] at source target
    obtain ⟨front,rest,rfl,head,tail⟩ := splitNames shape
    have drop := p.release (d := d) (a := p.saved::a) (x := rest)
      (c := .values [z]) live front head (fun _ _ _ => rfl)
    have endLeft := drop.then (p.installed job live)
    have old := Simplify.Stacks.untouched i z [(t,z)] rest
      (by simp [diff])
    simp only [List.cons_append,List.nil_append] at old
    cases write : update.run i z rest with
    | none =>
      rw [write] at old
      refine blocked openAssign live (Silent.then source endLeft) live ?_
      rw [step_live live,update.step,old]; rfl
    | some result =>
      have new := Simplify.Stacks.untouched i z front rest
        (by change i ∉ names front; rw [head]; simpa [job,Action.clear] using p.clear)
      rw [write] at old new
      have left : Silent d (machine s (front++rest) (p.left a) (.values [z]))
          (machine s result a (.values [.unit])) := by
        refine endLeft.then ((assigned live old).then (.one ?_))
        rw [step_live live]; rfl
      have right := (assigned (d := d) (a := p.right b) live new).then
        (p.release (x := result) live front head (fun _ _ _ => rfl))
      have ids := (names_update write).trans tail
      rw [← ids] at stack
      exact Moves.segments (positive source left) (followed openAssign (Silent.then target right))
        live (.values stack)

end Pending
end Decompiler.High.Track.TailAssign
