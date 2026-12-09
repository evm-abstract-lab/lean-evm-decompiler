import Decompiler.Memory.RangeFlow

namespace Decompiler.MemoryPresentation
open EvmSemantics MemoryRange MemoryRangeFlow

/-- A half-open byte interval. Endpoints are natural numbers: an EVM word
    computes the start address, but a memory window can extend past 2^256.
    This is a presentation demand, not another executable memory model. -/
structure ByteSpan where
  lo : Nat
  hi : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ByteSpan

def contains (s : ByteSpan) (byte : Nat) : Prop := s.lo ≤ byte ∧ byte < s.hi

def hull (a b : ByteSpan) : ByteSpan := ⟨min a.lo b.lo,max a.hi b.hi⟩

def overlaps (a b : ByteSpan) : Bool := a.lo < b.hi && b.lo < a.hi

/-- All addresses touched by a represented read lie inside this envelope.
    Empty windows contribute no bytes, even when their offset is unknown. -/
def ofWindow (w : Window) : List ByteSpan :=
  if w.size.hi == 0 then [] else [⟨w.start.lo,w.start.hi+w.size.hi⟩]

/-- Subtract only bytes definitely overwritten. Keeping both remaining
    fragments is essential: overwriting a fixed field must cut that field's
    older definition even when the consumer has an unknown return window. -/
def subtract (s cut : ByteSpan) : List ByteSpan :=
  if cut.hi ≤ cut.lo then [s] else
    (if s.lo < min s.hi cut.lo then [⟨s.lo,min s.hi cut.lo⟩] else []) ++
    (if max s.lo cut.hi < s.hi then [⟨max s.lo cut.hi,s.hi⟩] else [])

theorem hull_left {a b : ByteSpan} {byte : Nat} (h : a.contains byte) :
    (a.hull b).contains byte := by
  simp only [contains,hull] at *
  omega

theorem hull_right {a b : ByteSpan} {byte : Nat} (h : b.contains byte) :
    (a.hull b).contains byte := by
  simp only [contains,hull] at *
  omega

theorem subtract_keeps {s cut : ByteSpan} {byte : Nat}
    (inside : s.contains byte) (outside : ¬ cut.contains byte) :
    ∃ part ∈ s.subtract cut, part.contains byte := by
  unfold subtract
  split
  · exact ⟨s,by simp,inside⟩
  · simp only [List.mem_append]
    by_cases before : byte < cut.lo
    · have nonempty : s.lo < min s.hi cut.lo := by
        simp only [contains] at inside
        omega
      refine ⟨⟨s.lo,min s.hi cut.lo⟩,Or.inl ?_,?_⟩
      · simp [nonempty]
      · simp only [contains] at *
        omega
    · have after : cut.hi ≤ byte := by
        simp only [contains] at outside
        omega
      have nonempty : max s.lo cut.hi < s.hi := by
        simp only [contains] at inside
        omega
      refine ⟨⟨max s.lo cut.hi,s.hi⟩,Or.inr ?_,?_⟩
      · simp [nonempty]
      · simp only [contains] at *
        omega

theorem subtract_excludes {s cut part : ByteSpan} {byte : Nat}
    (nonempty : cut.lo < cut.hi) (member : part ∈ s.subtract cut)
    (inside : part.contains byte) : ¬ cut.contains byte := by
  simp only [subtract,show ¬ cut.hi ≤ cut.lo by omega,↓reduceIte,List.mem_append] at member
  rcases member with member | member <;> split at member
  · simp only [List.mem_singleton] at member
    subst part
    simp only [contains] at *
    omega
  · simp at member
  · simp only [List.mem_singleton] at member
    subst part
    simp only [contains] at *
    omega
  · simp at member

end ByteSpan

namespace ByteSpans

def covers (spans : List ByteSpan) (byte : Nat) : Prop :=
  ∃ part ∈ spans, part.contains byte

@[simp] theorem covers_cons (span : ByteSpan) (spans : List ByteSpan) (byte : Nat) :
    covers (span :: spans) byte ↔ span.contains byte ∨ covers spans byte := by
  simp only [covers,List.mem_cons,exists_eq_or_imp]

@[simp] theorem covers_nil (byte : Nat) : ¬ covers [] byte := by simp [covers]

theorem ofWindow_covers {w : Window} {start size byte : Nat}
    (startBound : w.start.contains start) (sizeBound : w.size.contains size)
    (lower : start ≤ byte) (upper : byte < start+size) :
    covers (ByteSpan.ofWindow w) byte := by
  have positive : w.size.hi ≠ 0 := by
    simp only [Range.contains] at startBound sizeBound
    omega
  unfold ByteSpan.ofWindow
  split
  · rename_i empty
    exact False.elim (positive (by simpa using empty))
  · refine ⟨⟨w.start.lo,w.start.hi+w.size.hi⟩,by simp,?_⟩
    simp only [ByteSpan.contains]
    simp only [Range.contains] at startBound sizeBound
    omega

/-- Insert into a sorted disjoint list, merging overlap and adjacency.
    Seeds and subtraction fragments are nonempty; accepting an empty input
    conservatively would also be safe, but filtering it saves work. -/
private def insertNonempty (next : ByteSpan) : List ByteSpan → List ByteSpan
  | [] => [next]
  | first :: rest =>
    if next.hi < first.lo then next :: first :: rest
    else if first.hi < next.lo then first :: insertNonempty next rest
    else insertNonempty (next.hull first) rest

private theorem insertNonempty_covers (spans : List ByteSpan) (next : ByteSpan) (byte : Nat)
    (h : next.contains byte ∨ covers spans byte) :
    covers (insertNonempty next spans) byte := by
  induction spans generalizing next with
  | nil => simpa [insertNonempty] using h
  | cons first rest ih =>
    simp only [covers_cons] at h
    simp only [insertNonempty]
    split
    · simpa only [covers_cons] using h
    · split
      · simp only [covers_cons]
        rcases h with hn | hf | hr
        · exact Or.inr (ih next (Or.inl hn))
        · exact Or.inl hf
        · exact Or.inr (ih next (Or.inr hr))
      · apply ih
        rcases h with hn | hf | hr
        · exact Or.inl (ByteSpan.hull_left hn)
        · exact Or.inl (ByteSpan.hull_right hf)
        · exact Or.inr hr

def insert (next : ByteSpan) (spans : List ByteSpan) : List ByteSpan :=
  if next.lo < next.hi then insertNonempty next spans else spans

theorem insert_covers (spans : List ByteSpan) (next : ByteSpan) (byte : Nat)
    (h : next.contains byte ∨ covers spans byte) : covers (insert next spans) byte := by
  unfold insert
  split
  · exact insertNonempty_covers spans next byte h
  · rcases h with h | h
    · simp only [ByteSpan.contains] at h
      omega
    · exact h

private theorem foldHull_covers (spans : List ByteSpan) (first : ByteSpan) (byte : Nat)
    (h : first.contains byte ∨ covers spans byte) :
    (spans.foldl ByteSpan.hull first).contains byte := by
  induction spans generalizing first with
  | nil => simpa using h
  | cons next rest ih =>
    simp only [List.foldl]
    apply ih
    simp only [covers_cons] at h
    rcases h with hf | hn | hr
    · exact Or.inl (ByteSpan.hull_left hf)
    · exact Or.inl (ByteSpan.hull_right hn)
    · exact Or.inr hr

/-- Bounding the number of fragments limits display cost. Widening to the
    hull only adds possible live bytes, including previously excluded holes.
    Every update joins the old demand first, so widening cannot silently
    remove an old requirement or cause an optimistic partial result. -/
def limit (spans : List ByteSpan) : List ByteSpan :=
  if spans.length ≤ 32 then spans else
    match spans with
    | [] => []
    | first :: rest => [rest.foldl ByteSpan.hull first]

theorem limit_covers (spans : List ByteSpan) (byte : Nat)
    (h : covers spans byte) : covers (limit spans) byte := by
  unfold limit
  split
  · exact h
  · cases spans with
    | nil => exact h
    | cons first rest =>
      simp only [covers_cons,covers_nil,or_false]
      exact foldHull_covers rest first byte (by simpa using h)

private theorem foldInsert_covers (a b : List ByteSpan) (byte : Nat)
    (h : covers a byte ∨ covers b byte) :
    covers (b.foldl (fun spans next => insert next spans) a) byte := by
  induction b generalizing a with
  | nil => simpa using h
  | cons next rest ih =>
    simp only [List.foldl]
    apply ih
    simp only [covers_cons] at h
    rcases h with ha | hn | hr
    · exact Or.inl (insert_covers a next byte (Or.inr ha))
    · exact Or.inl (insert_covers a next byte (Or.inl hn))
    · exact Or.inr hr

def join (a b : List ByteSpan) : List ByteSpan :=
  limit (b.foldl (fun spans next => insert next spans) a)

theorem join_covers (a b : List ByteSpan) (byte : Nat)
    (h : covers a byte ∨ covers b byte) : covers (join a b) byte :=
  limit_covers _ byte (foldInsert_covers a b byte h)

def subtract (spans : List ByteSpan) (cut : ByteSpan) : List ByteSpan :=
  spans.flatMap (·.subtract cut)

theorem subtract_keeps {spans : List ByteSpan} {cut : ByteSpan} {byte : Nat}
    (inside : covers spans byte) (outside : ¬ cut.contains byte) :
    covers (subtract spans cut) byte := by
  obtain ⟨span,member,inside⟩ := inside
  obtain ⟨part,partMember,inside⟩ := ByteSpan.subtract_keeps inside outside
  exact ⟨part,List.mem_flatMap.mpr ⟨span,member,partMember⟩,inside⟩

def observes (spans : List ByteSpan) (writes : List Window) : Bool :=
  writes.any fun w => (ByteSpan.ofWindow w).any fun write =>
    spans.any (·.overlaps write)

end ByteSpans

end Decompiler.MemoryPresentation
