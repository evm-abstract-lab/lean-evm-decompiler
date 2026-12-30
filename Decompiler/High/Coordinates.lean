import Batteries.Tactic.OpenPrivate
import EvmLang.Codec

/-!
The location plan contains independent byte counters for the file and
the reading. Emit both strings while traversing their common frame
stack. A reading cursor can temporarily point into a later substitution,
so only the formal cursor can be recovered from the accumulated text.
-/
namespace Decompiler.High.Coordinates
open EvmLang EvmLang.High
open private EvmLang.High.Plan EvmLang.High.Plan.pieces EvmLang.High.Plan.starts
  EvmLang.High.positions EvmLang.High.localName from EvmLang.Codec

private abbrev Position := Nat × Nat × List Nat × List Span

/-- Expose one step of the loop under the pinned definition. -/
private def tick (formal : Bool) (starts : Array Nat) (item : Piece)
    (s : Position) : Id (ForInStep Position) := do
  let mut resume := s.1
  let mut offset := s.2.1
  let mut stack := s.2.2.1
  let mut spans := s.2.2.2
  match item with
  | .focus =>
    if !formal then
      resume := offset
      offset := offset + "revert ".utf8ByteSize
  | .save i text =>
    if formal then offset := offset + text.utf8ByteSize
    else
      resume := offset
      offset := starts[i]?.getD offset
  | .restore text => offset := if formal then offset + text.utf8ByteSize else resume
  | .split text _ width => offset := offset + (if formal then text.utf8ByteSize else width)
  | .enter _ => stack := offset :: stack
  | .leave path =>
    if let first::rest := stack then
      spans := ⟨path,first,offset⟩ :: spans
      stack := rest
  | _ => offset := offset + (item.text formal).utf8ByteSize
  return .yield (resume,offset,stack,spans)

private def times (formal : Bool) (starts : Array Nat) (ps : List Piece) (s : Position) :=
  (forIn (m := Id) ps s (tick formal starts)).run

private theorem pinned (formal : Bool) (p : EvmLang.High.Plan) :
    EvmLang.High.positions formal p =
      (times formal (EvmLang.High.Plan.starts p) (EvmLang.High.Plan.pieces p) (0,0,[],[])).2.2.2.reverse := rfl

private inductive Frames where
  | empty
  | save (file display : Nat) (rest : Frames)

private def Frames.points (formal : Bool) : Frames → List Nat
  | .empty => []
  | .save a b xs => (if formal then a else b)::xs.points formal

private structure Cursor where
  file : String := ""
  display : String := ""
  resume : Nat := 0
  offset : Nat := 0
  stack : Frames := .empty
  full : List Span := []
  shown : List Span := []

private def side (formal : Bool) (s : Cursor) : Position :=
  if formal then (0,s.file.utf8ByteSize,s.stack.points true,s.full)
  else (s.resume,s.offset,s.stack.points false,s.shown)

@[inline] private def extend (s : Cursor) (text : String) : Cursor :=
  {s with file := s.file ++ text,display := s.display ++ text,offset := s.offset+text.utf8ByteSize}

@[inline] private def step (starts : Array Nat) (s : Cursor) : Piece → Cursor
  | .visible v | .binder v | .delimiter v => extend s v
  | .reference n => extend s (EvmLang.High.localName n)
  | .hidden v => {s with file := s.file ++ v}
  | .focus => {s with resume := s.offset,offset := s.offset + "revert ".utf8ByteSize}
  | .save i v => {s with file := s.file ++ v,resume := s.offset,offset := starts[i]?.getD s.offset}
  | .restore v => {s with file := s.file ++ v,offset := s.resume}
  | .split a b w => {s with file := s.file ++ a,display := s.display ++ b,offset := s.offset+w}
  | .skipBinders _ => s
  | .enter _ => {s with stack := .save s.file.utf8ByteSize s.offset s.stack}
  | .leave path =>
    match s.stack with
    | .empty => s
    | .save a b rest =>
      {s with
        stack := rest
        full := ⟨path,a,s.file.utf8ByteSize⟩::s.full
        shown := ⟨path,b,s.offset⟩::s.shown}

private theorem pieces (starts : Array Nat) (s : Cursor) (p : Piece) :
    (step starts s p).file = s.file ++ p.text true ∧
    (step starts s p).display = s.display ++ p.text false := by
  cases p <;> try rfl
  all_goals simp [step,extend,Piece.text]
  all_goals split <;> simp_all

private theorem tick_side (starts : Array Nat) (s : Cursor) (p : Piece) (f : Bool) :
    tick f starts p (side f s) = .yield (side f (step starts s p)) := by
  cases p <;> cases f <;> try rfl
  all_goals simp [tick,step,extend,Piece.text,side] <;> try rfl
  all_goals cases h : s.stack <;> simp [Frames.points] <;> first | rfl | rw [h]; rfl

private def run (starts : Array Nat) (ps : List Piece) (s : Cursor) :=
  ps.foldl (step starts) s

private theorem time_eq (f : Bool) (starts : Array Nat) (ps : List Piece) (s : Cursor) :
    times f starts ps (side f s) = side f (run starts ps s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons x xs ih =>
    unfold times
    rw [List.forIn_cons,tick_side]
    exact ih _

private theorem strings (starts : Array Nat) (ps : List Piece) (s : Cursor) :
    (run starts ps s).file = (ps.map (Piece.text true)).foldl (· ++ ·) s.file ∧
    (run starts ps s).display = (ps.map (Piece.text false)).foldl (· ++ ·) s.display := by
  induction ps generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (step starts s x)
    rw [(pieces starts s x).1] at a
    rw [(pieces starts s x).2] at b
    exact ⟨a,b⟩

def paired (p : EvmLang.High.Plan) : Located × Located :=
  let out := run (EvmLang.High.Plan.starts p) (EvmLang.High.Plan.pieces p) {}
  (⟨out.file,out.full.reverse⟩,⟨out.display,out.shown.reverse⟩)

theorem paired_eq (p : EvmLang.High.Plan) :
    let ps := EvmLang.High.Plan.pieces p
    paired p = (⟨String.join (ps.map (Piece.text true)),EvmLang.High.positions true p⟩,
      ⟨String.join (ps.map (Piece.text false)),EvmLang.High.positions false p⟩) := by
  dsimp only
  let ps := EvmLang.High.Plan.pieces p
  let starts := EvmLang.High.Plan.starts p
  have a : EvmLang.High.positions true p = (run starts ps {}).full.reverse := by
    rw [pinned]
    exact congrArg (fun (c : Position) => c.2.2.2.reverse) (time_eq true starts ps {})
  have b : EvmLang.High.positions false p = (run starts ps {}).shown.reverse := by
    rw [pinned]
    exact congrArg (fun (c : Position) => c.2.2.2.reverse) (time_eq false starts ps {})
  obtain ⟨u,v⟩ := strings starts ps {}
  rw [a,b,String.join_eq_foldl,String.join_eq_foldl]
  exact Prod.ext (congrArg (fun t => Located.mk t (run starts ps {}).full.reverse) u)
    (congrArg (fun t => Located.mk t (run starts ps {}).shown.reverse) v)

end Decompiler.High.Coordinates
