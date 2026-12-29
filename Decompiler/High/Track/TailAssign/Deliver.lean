import Decompiler.High.Track.TailAssign.Expression

/-!
Deliver ordinary results in lockstep. A binding immediately preceding
a pending assignment adds a block of fresh names to its lexical path.
Intermediate results use the language's full tuple and reply rules.
-/
namespace Decompiler.High.Track.TailAssign
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Simplify.names_added from Decompiler.High.Simplify.Deliver

variable {d : Document} {s : State} {x : Locals} {a b : List Kont}
  {vs : List Scalar} {ks ids : List Nat} {l r : Kont} {u v : Expr}
  {jump : Option (List Scalar)}

private theorem bind {ns : List (Option Nat)} (rank : Nat) (live : s.isDone = false)
    (next : ∀ extra : Locals, names extra = ns.filterMap id →
      Related d rank (machine s (extra++x) (.pop extra.length::a) (.eval u))
        (machine s (extra++x) (.pop extra.length::b) (.eval v))) :
    Moves d 0 (machine s x (.bind ns u::a) (.values vs))
      (machine s x (.bind ns v::b) (.values vs)) := by
  by_cases fit : ns.length = (valuesFor ns vs).length
  · let extra := added ns (valuesFor ns vs)
    have put (bs : List Kont) (e : Expr) :
        transition d (machine s x (.bind ns e::bs) (.values vs)) =
          some (machine s (extra++x) (.pop extra.length::bs) (.eval e),[]) := by
      rw [bindStep]
      simp [fit,guard,extra]
    exact Moves.pair live (put ..) (put ..) (next extra (Simplify.names_added ns _ fit))
  · apply Moves.stuck
    rw [step_live live,bindStep]
    simp [fit,guard]

private theorem put {n : Nat} (live : s.isDone = false) (stack : Frames (names x) a b) :
    Moves d 0 (machine s x (.assign n::a) (.values vs)) (machine s x (.assign n::b) (.values vs)) := by
  rcases vs with _|⟨v,_|⟨_,_⟩⟩ <;> try (apply Moves.stuck; rw [step_live live]; rfl)
  cases write : update.run n v x with
  | none => apply Moves.stuck; rw [step_live live,update.step,write]; rfl
  | some y =>
    rw [← names_update write] at stack
    exact .pair live (by rw [update.step,write]; rfl) (by rw [update.step,write]; rfl) (.values stack)

private theorem range {n : Nat} {body : Expr} (live : s.isDone = false) (stack : Frames (names x) a b) :
    Moves d 0 (machine s x (.range n body::a) (.values vs))
      (machine s x (.range n body::b) (.values vs)) := by
  rcases vs with _|⟨v,_|⟨_,_⟩⟩ <;> try (apply Moves.stuck; rw [step_live live]; rfl)
  have go (bs : List Kont) : transition d (machine s x (.range n body::bs) (.values [v])) =
      (do let w ← v.numeric
          some (machine s x bs (.runLoop (.range n 0 w.toNat body)),[])) := rfl
  cases got : v.numeric with
  | none => apply Moves.stuck; rw [step_live live,go,got]; rfl
  | some value => exact .pair live (by rw [go,got]; rfl) (by rw [go,got]; rfl) (.run stack .range)

private theorem pushValues (live : s.isDone = false) (stack : Frames (names x) a b)
    (frame : Frame l r) :
    Moves d 0 (machine s x (l::a) (.values vs)) (machine s x (r::b) (.values vs)) := by
  cases frame with
  | bind code =>
    apply bind 1 live
    intro extra _
    apply Related.eval _ code
    simpa [names] using Frames.block (names extra) stack
  | assign => exact put live stack
  | next code => exact .pair live rfl rfl (.eval stack code)
  | leave => exact .pair live rfl rfl (.transfer stack)
  | boundary mode => exact .pair live rfl rfl (.run stack mode)
  | range => exact range live stack
  | collect =>
    rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> first
    | exact .pair live rfl rfl (.args stack)
    | apply Moves.stuck; rw [step_live live]; rfl
  | choose yes no =>
    rcases vs with _|⟨v,_|⟨_,_⟩⟩ <;> try (apply Moves.stuck; rw [step_live live]; rfl)
    all_goals cases v <;> try (apply Moves.stuck; rw [step_live live]; rfl)
    rename_i bit
    cases bit
    · exact .pair live rfl rfl (.eval stack no)
    · exact .pair live rfl rfl (.eval stack yes)
  | setBuffer =>
    rcases vs with _|⟨v,_|⟨_,_⟩⟩ <;> try (apply Moves.stuck; rw [step_live live]; rfl)
    all_goals cases v <;> try (apply Moves.stuck; rw [step_live live]; rfl)
    exact .pair live rfl rfl (.values stack)
  | build =>
    rcases vs with _|⟨v,_|⟨_,_⟩⟩ <;> try (apply Moves.stuck; rw [step_live live]; rfl)
    all_goals cases v <;> try (apply Moves.stuck; rw [step_live live]; rfl)
    exact .pair live rfl rfl (.eval (.freeze stack) (.same _))

private theorem dropped (shape : names x = ids ++ ks) : names (x.drop ids.length) = ks := by
  obtain ⟨front,rest,rfl,head,tail⟩ := splitNames shape
  rw [← head,show (names front).length = front.length by simp [names],List.drop_left]
  exact tail

private theorem frozen {n : Nat} (live : s.isDone = false) (stack : Frames ks a b)
    (shape : names x = n :: ks) :
    Moves d 0 (machine s x (.freeze n::a) (.values vs))
      (machine s x (.freeze n::b) (.values vs)) := by
  obtain _|⟨⟨i,w⟩,rest⟩ := x
  · contradiction
  change i::names rest = n::ks at shape
  obtain ⟨rfl,rfl⟩ := List.cons.inj shape
  cases w <;> try (apply Moves.stuck; rw [step_live live]; rfl)
  rename_i data
  have endAt (bs : List Kont) : transition d
      (machine s ((i,.bytes data)::rest) (.freeze i::bs) (.values vs)) =
      some (machine s rest bs (.values [.bytes data]),[]) := by
    change (do guard (i == i)
               some (machine s rest bs (.values [.bytes data]),[])) = _
    rw [beq_self_eq_true]; rfl
  exact .pair live (endAt a) (endAt b) (.values stack)

theorem Moves.values (live : s.isDone = false) (stack : Frames ks a b)
    (shape : names x = ks) :
    Moves d 0 (machine s x a (.values vs)) (machine s x b (.values vs)) := by
  cases stack with
  | empty => apply Moves.stuck; rw [step_live live]; rfl
  | push rest frame => rw [← shape] at rest; exact pushValues live rest frame
  | block ids rest =>
    rw [← dropped shape] at rest
    exact .pair live rfl rfl (.values rest)
  | restore rest => exact .pair live rfl rfl (.values rest)
  | freeze rest => exact frozen live rest shape
  | pendingNext p rest code => exact .pair live rfl rfl (.tail p rest shape code)
  | pendingBind p rest clear code =>
    apply bind 0 live
    intro extra added
    have free : p.index ∉ names extra := by rw [added]; exact clear
    rw [← show (names extra).length = extra.length by simp [names]]
    apply Related.tail (p.extend (names extra) free) rest _ code
    change names (extra ++ x) = (names extra ++ p.keys) ++ _
    rw [show names (extra ++ x) = names extra ++ names x from List.map_append,shape,List.append_assoc]

theorem Moves.transfer (live : s.isDone = false) (stack : Frames ks a b)
    (shape : names x = ks) :
    Moves d 0 (machine s x a (.transfer jump)) (machine s x b (.transfer jump)) := by
  cases stack with
  | empty | restore => apply Moves.stuck; rw [step_live live]; rfl
  | push rest frame =>
    rw [← shape] at rest
    cases frame <;> try exact .pair live rfl rfl (.transfer rest)
    rename_i mode
    cases jump
    · exact .pair live rfl rfl (.run rest mode)
    · exact .pair live rfl rfl (.values rest)
  | block ids rest =>
    rw [← dropped shape] at rest
    exact .pair live rfl rfl (.transfer rest)
  | @freeze _ _ _ n rest =>
    rw [← dropped (ids := [n]) shape] at rest
    exact .pair live rfl rfl (.transfer rest)
  | pendingNext p rest _ | pendingBind p rest _ _ =>
    exact p.escape (jump := jump) live rest shape ((step_live live).trans rfl) ((step_live live).trans rfl)

end Decompiler.High.Track.TailAssign
