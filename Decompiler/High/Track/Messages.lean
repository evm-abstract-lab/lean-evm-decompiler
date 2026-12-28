import Decompiler.High.Track.MessageStep
import Decompiler.High.Track.Feed

/-!
Forward facts survive a disjoint output window. Backward demands include
the input view even on a failed call. Every returning path carries the
real status and return data into the original scope.
-/
namespace Decompiler.High.Track.Transfer
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Erase Simplify
open private Decompiler.High.Track.Erase.install Decompiler.High.Track.Erase.installed
  from Decompiler.High.Track.Agreement

variable {q : Context} {k : Message} {args : List EvmLang.High.Expr} {e f u v : EvmLang.High.Expr}

def updated (q : Context) (args : List EvmLang.High.Expr) : Context :=
  let writes := (ranges q args).2
  {q with
    buffer := writes.keep q.buffer
    sources := writes.retained q.sources
    pristine := q.pristine && writes.len.any (·.toNat == 0)}

private def replies (q : Context) : Post := fun m x vs =>
  q.holds m x ∧ ∃ flag data, vs = [.boolean flag,.bytes data]

private theorem enterCall (k : Message) (ok : supported true args = true) :
    Prefix q.holds (.apply k.name [] args) (.apply k.name [] args) (replies (updated q args)) := by
  intro src d s x a b r h next
  refine prepared k ok r h (fun _ => rfl) ?_
  intro entered vs active keep valid
  refine message Scoped.Matching.full k active s.memory (fun _ _ => by rw [keep]) ?_
  intro p views t rt out mem flag
  rw [keep] at mem
  have same := Range.returned (valid p views).2 h.1 out
  have post : (updated q args).holds t.memory x := ⟨by rw [mem]; exact same,h.2,by
    rw [mem]; exact Range.returned_sources (valid p views).2 h.shared out,by
    intro initial
    change (q.pristine && (ranges q args).2.len.any (·.toNat == 0)) = true at initial
    obtain ⟨was,empty⟩ := Bool.and_eq_true _ _ |>.mp initial
    have zero : p.size.toNat = 0 := by
      cases len : (ranges q args).2.len with
      | none => rw [len] at empty; contradiction
      | some width => rw [(valid p views).2.2 width len]; simpa [len] using empty
    rw [mem]
    simp [State.writeReturn,zero,h.initial was]⟩
  rw [← mem]
  exact next rt ⟨post,_,_,rfl⟩

theorem discard (k : Message) (ok : supported true args = true) :
    Prefix q.holds (.apply k.name [] args) (.apply k.name [] args)
      (fun m x _ => (updated q args).holds m x) := by
  intro src d s x a b r h next
  exact enterCall (q := q) k ok r h (fun ready out => next ready out.1)

private def forget (q : Context) : List (Option Nat) → Context
  | [] => q
  | none::xs => forget q xs
  | some n::xs => (forget q xs).push n .unknown

private theorem extend {m x add ok data} (ns : List (Option Nat))
    (pre : q.holds m x)
    (hit : Decompiler.High.Track.Erase.install ns [.boolean ok,.bytes data] = some add) :
    (forget q ns).holds m (add++x) := by
  match ns with
  | [] => contradiction
  | [a] =>
    cases a <;> cases hit
    · exact pre
    · exact Context.add pre _ (i := .unknown) trivial
  | [a,b] =>
    cases a <;> cases b <;> cases hit
    · exact pre
    · exact Context.add pre _ (i := .unknown) trivial
    · exact Context.add pre _ (i := .unknown) trivial
    · exact Context.add (Context.add pre _ (i := .unknown) trivial) _ (i := .unknown) trivial
  | _::_::_::_ => simp [Decompiler.High.Track.Erase.install,guard] at hit; contradiction

private theorem bindReply {dead ns q'} (first : Prefix q.holds e f (replies q'))
    (tail : Tail dead (forget q' ns).holds u v) :
    Tail dead q.holds (.bind false ns e u) (.bind false ns f v) := by
  intro src d s x a b r pre same
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  refine first r pre ?_
  intro t vs rt result
  obtain ⟨kept,flag,data,rfl⟩ := result
  let vs := [Scalar.boolean flag,.bytes data]
  have one := Decompiler.High.Track.Erase.installed (d := d) (a := a) (x := x) rt ns u vs
  have two := Decompiler.High.Track.Erase.installed (d := d) (a := b) (x := x) rt ns v vs
  cases hit : Decompiler.High.Track.Erase.install ns vs with
  | none =>
    rw [hit] at one
    exact Run.stuck rt.live rt.live one
  | some add =>
    rw [hit] at one two
    change _ = some (machine t (add++x) (.pop add.length::a) (.eval u),[]) at one
    change _ = some (machine t (add++x) (.pop add.length::b) (.eval v),[]) at two
    exact Run.step one two (tail rt (extend ns kept hit) (fun h => by rw [same h]))

structure Binding (q : Context) (ns : List (Option Nat)) (e : EvmLang.High.Expr) where
  next : Context
  term : EvmLang.High.Expr
  valid : ∀ {dead u v}, Tail dead next.holds u v →
    Tail dead q.holds (.bind false ns e u) (.bind false ns term v)

private structure Call (q : Context) (e : EvmLang.High.Expr) where
  next : Context
  valid : Prefix q.holds e e (replies next)

private def call? (q : Context) : (e : EvmLang.High.Expr) → Option (Call q e)
  | .apply name [] args => do
    let k ← recognize name
    if ok : name = k.name ∧ supported true args then
      return ⟨updated q args,by rw [ok.1]; exact enterCall k ok.2⟩
    else none
  | _ => none

def binding? (dead : Bool) (q : Context) (ns : List (Option Nat)) : (e : EvmLang.High.Expr) → Option (Binding q ns e)
  | .meter fees e => do
    let c ← call? q e
    return ⟨forget c.next ns,.meter (q.adjustFees dead fees) e,
      fun tail => bindReply (Prefix.priced (fees := fees) dead c.valid) tail⟩
  | e => do
    let c ← call? q e
    return ⟨forget c.next ns,e,fun tail => bindReply c.valid tail⟩

def need (args : List EvmLang.High.Expr) := (ranges {} args).1.demand

theorem keep (post : Need) (k : Message) (ok : supported false args = true) :
    Keeps ((need args).union post).holds true (.apply k.name [] args) (.apply k.name [] args) post.holds := by
  intro src d s m x a b r h _ resume
  obtain ⟨checked,after⟩ := Need.both (a := need args) (b := post) h
  have noFacts : ({} : Context).holds s.memory x := by
    constructor <;> simp [represents,sourcesHold,Context.get,Info.matches,Info.word?]
  refine prepared k ok r noFacts (by simp) ?_
  intro entered vs active keep valid
  refine message Scoped.Matching.full k active m (fun p views => by rw [keep]; exact Range.read (valid p views).1 checked) ?_
  intro p _ t rt out wrote flag
  rw [keep] at wrote
  refine resume rfl rt ?_
  rw [wrote]
  unfold State.writeReturn
  dsimp only
  split
  · exact after
  · exact Need.write after _ _

end Decompiler.High.Track.Transfer
