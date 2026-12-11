import Decompiler.Memory.ByteRegionPatch

namespace Decompiler.MemoryBytes.BytePreservedRegions

/-- A complete parent survives an uncertain partial write by recording its
    exact functional patch. Prefer the ordinary writer's complete same-shaped
    result when one already exists. Single fixed words do not need a second
    historical view that could obscure a newer exact overwrite. -/
def candidate (afterWrite : Heap) (previous : Segment) : Bool :=
  (constant previous.size).all (32 < ·) &&
    !(afterWrite.segments.any fun current =>
      current.start == previous.start && current.size == previous.size)

def update (afterWrite : Heap) (previous : Segment) (point : Expr)
    (data : Value) : Option Segment :=
  if candidate afterWrite previous then ByteRegionPatch.update previous point data else none

/-- `afterWrite` already contains the exact new store and its independently
    checked fragments. This adapter restores complete larger parent regions
    that a conservative overlap erase had discarded. Unknown aliasing is
    represented by the patch itself, without an invented containment test.
    Keep the newest exact store first and bound all retained histories. -/
def write (before afterWrite : Heap) (point : Expr) (data : Value) : Heap :=
  ⟨(afterWrite.segments.take 1 ++
    before.segments.filterMap (update afterWrite · point data) ++
    afterWrite.segments.drop 1).take 48⟩

/-- A word sampled by a completed read, possibly updated by earlier local
    patches. Follow only the old-value spine; an unrelated write's captured
    payload cannot introduce a new observed word. -/
private def sampledWord : Value → Option Nat
  | .word (.ref (.word site)) => some site
  | .imageSlice (.imageWrite (.imageWrite .empty _ false old) _ false _) _ _ =>
    sampledWord old
  | _ => none

private def observedWindow (reads : List Nat) (kept : List Segment) (old : Segment) : Bool :=
  (old.start matches .lit _) && old.size == numeral 32 &&
    (sampledWord old.value).any reads.contains &&
    !(kept.any fun current => current.start == old.start && current.size == old.size)

private def updateObserved (reads : List Nat) (kept : List Segment) (old : Segment)
    (point : Expr) (data : Value) : Option Segment :=
  if observedWindow reads kept old then ByteRegionPatch.update old point data else none

/-- Try the newest observation first. Every accepted patch occupies one free
    slot and then blocks another entry for the same complete word window.
    The patch's own node limit also bounds a history of consecutive writes. -/
private def observedExtras (reads : List Nat) (point : Expr) (data : Value) (kept : List Segment) :
    List Segment → Nat → List Segment
  | [],_ | _,0 => []
  | old :: rest,slots+1 =>
    match updateObserved reads kept old point data with
    | none => observedExtras reads point data kept rest (slots+1)
    | some next => next :: observedExtras reads point data (next :: kept) rest slots

private def appendExtras (heap : Heap) : List Segment → Heap
  | [] => heap
  | head :: tail => ⟨heap.segments ++ head :: tail⟩

private theorem appendExtras_segments (heap : Heap) (extra : List Segment) :
    (appendExtras heap extra).segments = heap.segments ++ extra := by
  cases extra <;> simp [appendExtras]

/-- Word and byte stores may partially overwrite an earlier sampled word at
    a literal address. Preserve the previous writer's full ordered result.
    When space remains, record the exact bytes after this store, including
    its possible overlap with that word. The initial physical read stays live. -/
def writeObserved (reads : List Nat) (before afterWrite : Heap) (point : Expr) (data : Value) : Heap :=
  let base := write before afterWrite point data
  if reads.isEmpty then base else
    appendExtras base (observedExtras reads point data base.segments before.segments (48-base.segments.length))

theorem writeObserved_prefix (reads : List Nat) (before afterWrite : Heap) (point : Expr) (data : Value) :
    (write before afterWrite point data).segments <+: (writeObserved reads before afterWrite point data).segments := by
  unfold writeObserved
  split
  · exact ⟨[],by simp⟩
  · rw [appendExtras_segments]
    exact List.prefix_append _ _

private theorem observedExtras_length (reads : List Nat) (point : Expr) (data : Value)
    (kept rest : List Segment) (slots : Nat) :
    (observedExtras reads point data kept rest slots).length ≤ slots := by
  induction rest generalizing kept slots with
  | nil => simp [observedExtras]
  | cons old rest ih =>
    cases slots with
    | zero => simp [observedExtras]
    | succ n =>
      cases h : updateObserved reads kept old point data with
      | none => simpa [observedExtras,h] using ih kept (n+1)
      | some next => simpa [observedExtras,h] using Nat.succ_le_succ (ih (next :: kept) n)

theorem writeObserved_length (reads : List Nat) (before afterWrite : Heap) (point : Expr) (data : Value) :
    (writeObserved reads before afterWrite point data).segments.length ≤ 48 := by
  have limit : (write before afterWrite point data).segments.length ≤ 48 := by
    simp only [write,List.length_take]
    exact Nat.min_le_left _ _
  unfold writeObserved
  split
  · exact limit
  · rw [appendExtras_segments,List.length_append]
    have room := observedExtras_length reads point data (write before afterWrite point data).segments
      before.segments (48-(write before afterWrite point data).segments.length)
    omega

private theorem updateObserved_patch {reads : List Nat} {kept : List Segment} {old result : Segment}
    {point : Expr} {data : Value} (hit : updateObserved reads kept old point data = some result) :
    ByteRegionPatch.update old point data = some result := by
  unfold updateObserved at hit
  split at hit
  · exact hit
  · contradiction

private theorem observedExtras_mem (reads : List Nat) (point : Expr) (data : Value)
    (kept rest : List Segment) (slots : Nat) {result : Segment}
    (member : result ∈ observedExtras reads point data kept rest slots) :
    ∃ old ∈ rest, ByteRegionPatch.update old point data = some result := by
  induction rest generalizing kept slots with
  | nil => simp [observedExtras] at member
  | cons old rest ih =>
    cases slots with
    | zero => simp [observedExtras] at member
    | succ n =>
      cases h : updateObserved reads kept old point data with
      | none =>
        simp only [observedExtras,h] at member
        obtain ⟨previous,earlier,patch⟩ := ih kept (n+1) member
        exact ⟨previous,List.mem_cons_of_mem _ earlier,patch⟩
      | some next =>
        simp only [observedExtras,h,List.mem_cons] at member
        rcases member with rfl | later
        · exact ⟨old,List.mem_cons_self,updateObserved_patch h⟩
        · obtain ⟨previous,earlier,patch⟩ := ih (next :: kept) n later
          exact ⟨previous,List.mem_cons_of_mem _ earlier,patch⟩

theorem writeObserved_mem {reads : List Nat} {before afterWrite : Heap} {point : Expr}
    {data : Value} {result : Segment}
    (member : result ∈ (writeObserved reads before afterWrite point data).segments) :
    result ∈ (write before afterWrite point data).segments ∨
      ∃ previous ∈ before.segments, ByteRegionPatch.update previous point data = some result := by
  unfold writeObserved at member
  split at member
  · exact Or.inl member
  · rw [appendExtras_segments,List.mem_append] at member
    exact member.imp_right (observedExtras_mem reads point data _ _ _)

def updateReturned (afterWrite : Heap) (previous : Segment) (site : Nat)
    (point capacity : Expr) : Option Segment :=
  if candidate afterWrite previous then ByteRegionPatch.returned previous site point capacity else none

/-- Calls require the actual writeReturn prefix, including an empty result;
    output capacity is never treated as the number of overwritten bytes. -/
def returned (before afterWrite : Heap) (site : Nat) (point capacity : Expr) : Heap :=
  ⟨(afterWrite.segments.take 1 ++
    before.segments.filterMap (updateReturned afterWrite · site point capacity) ++
    afterWrite.segments.drop 1).take 48⟩

end Decompiler.MemoryBytes.BytePreservedRegions
