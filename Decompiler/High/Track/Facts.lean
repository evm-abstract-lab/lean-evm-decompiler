import Decompiler.High.Track.Steps
import Decompiler.High.Flow.ReadBytes
import Decompiler.High.Flow.WordPart
import Decompiler.High.Track.Window
import Std.Data.HashMap.Lemmas

/-!
Bounded exact words in the current image or an immutable byte snapshot.
An update must account for every cell whose 32-byte range may overlap
it, including both neighbours of an unaligned word. No memory convention
or value at an unwritten address is assumed.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

def limit := 1048576

abbrev Cells := List (Nat × UInt256)

def represents (m : ByteArray) (cells : Cells) : Prop :=
  ∀ p v, (p,v) ∈ cells → MachineState.readWord m p = v

def preserved (cells : Cells) (p width : Nat) : Cells :=
  cells.filter fun (a,_) => a+32 ≤ p || p+width ≤ a

theorem preserve {m cells} (h : represents m cells) (data : ByteArray) (p : Nat) :
    represents (MachineState.writeBytes m data p) (preserved cells p data.size) := by
  intro addr v mem
  obtain ⟨found,away⟩ := List.mem_filter.mp mem
  simp only [Bool.or_eq_true,decide_eq_true_eq] at away
  rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (by omega)]
  exact h addr v found

/-- Retain disjoint cells without encoding the new data. A cell covered
    completely by the new word will be installed by the caller. -/
def splice (cells : Cells) (dst width : Nat) (data : Unit → ByteArray) : Cells :=
  cells.filterMap fun (a,v) =>
    if a+32 ≤ dst || dst+width ≤ a then some (a,v)
    else if a == dst && width == 32 then none
    else some (a,patchWord a dst v (data ()))

theorem splice_ok {m cells} (h : represents m cells) (dst width : Nat)
    (data : Unit → ByteArray) (size : (data ()).size = width) :
    represents (MachineState.writeBytes m (data ()) dst) (splice cells dst width data) := by
  intro a v found
  obtain ⟨⟨p,w⟩,old,same⟩ := List.mem_filterMap.mp found
  dsimp only at same
  have hit := h _ _ old
  split at same
  · rename_i apart
    simp only [Bool.or_eq_true,decide_eq_true_eq] at apart
    cases same
    rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (by omega)]
    exact hit
  · split at same
    · contradiction
    · cases same
      rw [← hit,patchWord_eq]

/-- Keep independent words ahead of overlapping slices. An unaligned
    store can preserve useful fragments, but those fragments should
    not evict a completely unrelated word when the budget is full. -/
def record (cells : Cells) (p : Nat) (value : Option UInt256) : Cells :=
  match value with
  | none => preserved cells p 32
  | some w =>
    let (apart, touched) := cells.partition (fun (a,_) => a+32 ≤ p || p+32 ≤ a)
    (p,w) :: (apart ++ splice touched p 32 (fun _ => IR.be32 w)).take 7

theorem record_ok {m cells} (h : represents m cells) (p : Nat) (w : UInt256)
    (v : Option UInt256) (known : ∀ x, v = some x → w = x) :
    represents (MachineState.writeBytes m (IR.be32 w) p) (record cells p v) := by
  cases v with
  | none =>
    have rest := preserve h (IR.be32 w) p
    rw [Proof.Memory.be32_size] at rest
    exact rest
  | some x =>
    have same := known x rfl
    subst x
    intro addr y mem
    simp only [record,List.partition_eq_filter_filter] at mem
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq
      rw [MachineState.readWord,Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (by simp),
        Nat.sub_self,Bytes.wholeWord,Proof.Memory.decode_be32]
    · rcases List.mem_append.mp (List.mem_of_mem_take tail) with apart | patched
      · have kept := preserve h (IR.be32 w) p
        rw [Proof.Memory.be32_size] at kept
        exact kept addr y apart
      · exact splice_ok (fun a v hit => h a v (List.mem_filter.mp hit).1)
          p 32 (fun _ => IR.be32 w) (Proof.Memory.be32_size w) addr y patched

inductive Info where
  | unknown
  | word (n : UInt256)
  | unsigned
  /-- Inclusive endpoints of an unsigned word. An interval is useful
      even when the word cannot be substituted by a literal. -/
  | bounded (lo hi : Nat)
  | snapshot (cells : Cells)
  deriving Inhabited

def Info.matches : Info → Scalar → Prop
  | .unknown, _ => True
  | .word n, v => v = .uint n
  | .unsigned, v => ∃ w, v = .uint w
  | .bounded lo hi, v => ∃ w, v = .uint w ∧ lo ≤ w.toNat ∧ w.toNat ≤ hi
  | .snapshot cells, v => ∃ m, v = Bytes.snapshot m ∧ represents m cells

def Info.word? : Info → Option UInt256
  | .word n => some n
  | _ => none

theorem Info.known {a v n} (h : Info.matches a v) (found : Info.word? a = some n) :
    v = .uint n := by
  cases a <;> cases found; exact h

def Info.interval? : Info → Option (Nat × Nat)
  | .word v => some (v.toNat,v.toNat)
  | .bounded lo hi => some (lo,hi)
  | _ => none

theorem Info.interval {i : Info} {v : Scalar} {lo hi : Nat} (h : i.matches v)
    (ok : i.interval? = some (lo,hi)) :
    ∃ w, v = .uint w ∧ lo ≤ w.toNat ∧ w.toNat ≤ hi := by
  cases i <;> cases ok
  · exact ⟨_,h,Nat.le_refl _,Nat.le_refl _⟩
  · exact h

def Info.isUnsigned : Info → Bool
  | .word _ | .unsigned | .bounded .. => true
  | _ => false

theorem Info.uint {i : Info} {v : Scalar} (ok : i.isUnsigned = true) (h : i.matches v) :
    ∃ w, v = .uint w := by
  cases i <;> try contradiction
  · exact ⟨_,h⟩
  · exact h
  · obtain ⟨w,eq,_⟩ := h; exact ⟨w,eq⟩

def Info.cells? : Info → Option Cells
  | .snapshot cells => some cells
  | _ => none

theorem Info.content {a v cells} (h : Info.matches a v) (found : Info.cells? a = some cells) :
    ∃ m, v = Bytes.snapshot m ∧ represents m cells := by
  cases a <;> cases found; exact h

/-- A word may be unknown but equal to a live *unsigned* local.
    A numeric interpretation of a signed value would not suffice. -/
abbrev Sources := List (Operand × Nat)

def sourcesHold (m : ByteArray) (x : Locals) (sources : Sources) : Prop :=
  ∀ a n, (a,n) ∈ sources → ∃ p, a.resolve x = some p ∧ x.lookup n = some (.uint (MachineState.readWord m p))

def Sources.without (ls : Sources) (n : Nat) : Sources :=
  ls.filter fun (a,k) => k != n && decide (a ≠ .var n)

theorem Sources.unshadowed {a : Operand} {n : Nat} (ne : a ≠ .var n) (v : Scalar) (env : Locals) :
    a.resolve ((n,v)::env) = a.resolve env := by
  cases a with
  | const => rfl
  | var j =>
    have diff : j ≠ n := fun eq => ne (eq ▸ rfl)
    simp [Operand.resolve,List.lookup,beq_eq_false_iff_ne.mpr diff]

theorem Sources.dropName {m x ls n v} (pre : sourcesHold m ((n,v)::x) ls) :
    sourcesHold m x (ls.without n) := by
  intro addr k mem
  obtain ⟨seen,kept⟩ := List.mem_filter.mp mem
  have both : k ≠ n ∧ addr ≠ .var n := by simpa using kept
  obtain ⟨p,pos,word⟩ := pre addr k seen
  exact ⟨p,(unshadowed both.2 v x).symm.trans pos,by
    simpa [List.lookup,beq_eq_false_iff_ne.mpr both.1] using word⟩

structure Context where
  buffer : Cells := []
  defs : Std.HashMap Nat Info := {}
  sources : Sources := []
  pristine : Bool := false

def Context.get (q : Context) (n : Nat) := q.defs[n]?.getD Info.unknown

structure Context.holds (q : Context) (m : ByteArray) (x : Locals) : Prop where
  contents : represents m q.buffer
  definitions : (∀ n v, x.lookup n = some v → (q.get n).matches v) ∧
    ∀ n w, (q.get n).word? = some w → x.lookup n = some (.uint w)
  shared : sourcesHold m x q.sources
  initial : q.pristine = true → m = .empty

theorem Context.empty (m : ByteArray) : Context.holds {} m [] :=
  ⟨by simp [represents],⟨by simp [List.lookup],by simp [get,Info.word?]⟩,by simp [sourcesHold],by simp⟩

def Context.push (q : Context) (n : Nat) (v : Info) : Context :=
  let names := match v with
    | .unknown => if q.defs.contains n then q.defs.erase n else q.defs
    | _ => q.defs.insert n v
  {q with defs := names,sources := q.sources.without n}

private theorem Context.get_push (q : Context) (n k : Nat) (v : Info) :
    (q.push n v).get k = if k = n then v else q.get k := by
  cases v <;> simp only [get,push]
  · split
    · by_cases eq : k = n
      · subst k; simp
      · simp [Std.HashMap.getElem?_erase,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq)]
    · rename_i miss
      have absent : q.defs[n]? = none := Std.HashMap.getElem?_eq_none
        (fun h => miss (Std.HashMap.mem_iff_contains.mp h))
      split <;> simp_all
  all_goals
    by_cases eq : k = n
    · subst k; simp
    · simp [Std.HashMap.getElem?_insert,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq)]

theorem Context.add {q : Context} {m env v i} (h : q.holds m env) (n : Nat) (ok : Info.matches i v) :
    (q.push n i).holds m ((n,v)::env) := by
  refine ⟨h.1,?_,?_,h.initial⟩
  · constructor
    · intro k w found
      rw [get_push]
      by_cases eq : k = n
      · subst k; simp [List.lookup] at found; cases found; simpa
      · rw [if_neg eq]
        exact h.2.1 k w (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using found)
    · intro k w hit
      rw [get_push] at hit
      by_cases eq : k = n
      · subst k; rw [if_pos rfl] at hit
        simp [List.lookup,Info.known ok hit]
      · rw [if_neg eq] at hit
        simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using h.2.2 k w hit
  · intro p k present
    obtain ⟨old,other⟩ := List.mem_filter.mp present
    have both : k ≠ n ∧ p ≠ .var n := by simpa using other
    obtain ⟨a,atPos,word⟩ := h.shared p k old
    exact ⟨a,(Sources.unshadowed both.2 v env).trans atPos,by
      simpa [List.lookup,beq_eq_false_iff_ne.mpr both.1] using word⟩

private def immediate (q : Context) : Operand → Operand
  | .const n => .const n
  | .var n =>
    match (q.get n).word? with
    | none => .var n
    | some w => if w.toNat < 65536 then .const w.toNat else .var n

private theorem Context.resolve {q : Context} {m x} (h : q.holds m x) (a : Operand) :
    (immediate q a).resolve x = a.resolve x := by
  cases a with
  | const => rfl
  | var n =>
    rw [immediate]
    cases found : (q.get n).word? with
    | none => rfl
    | some w =>
      dsimp only
      split
      · rw [Operand.resolve,Operand.resolve,h.2.2 n w found]; rfl
      · rfl

/-- Pricing still observes the current high-water mark. Only operands
    known to name these exact quantities are replaced. -/
def Context.adjust (q : Context) (dead : Bool) (f : Fee) : Fee :=
  if dead then f else
    match f with
    | .memory base p n rate => .memory base (immediate q p) (immediate q n) rate
    | .ranges base a b n rate => .ranges base (immediate q a) (immediate q b) (immediate q n) rate
    | _ => f

private theorem Context.price {q : Context} {m x} (h : q.holds m x) (dead : Bool)
    (f : Fee) (s : State) : charge x s (q.adjust dead f) = charge x s f := by
  cases dead
  · cases f <;> try rfl
    all_goals
      simp only [adjust,Bool.false_eq_true,if_false,charge,Fee.quote,Context.resolve h]
      split <;> rfl
  · rfl

private def fixedMemoryOperands : Fee → Bool
  | .memory _ (.const _) (.const _) _ | .ranges _ (.const _) (.const _) (.const _) _ => true
  | .memory .. | .ranges .. => false
  | _ => true

/-- Reuse the fee list when no operand can change. The scan stops at
    the first variable memory operand and needs no definition lookups. -/
def Context.adjustFees (q : Context) (dead : Bool) (fees : List Fee) : List Fee :=
  if dead || q.defs.isEmpty || fees.all fixedMemoryOperands then fees
  else fees.map (q.adjust false)

theorem Context.adjustFees_eq (q : Context) (dead : Bool) (fees : List Fee) :
    q.adjustFees dead fees = fees.map (q.adjust dead) := by
  cases dead
  · simp only [adjustFees,Bool.false_or]
    split
    · rename_i keep
      refine (List.map_id fees).symm.trans (List.map_congr_left ?_)
      intro f hf
      simp only [Bool.or_eq_true] at keep
      rcases keep with empty | fixed
      · have same (o : Operand) : immediate q o = o := by
          cases o with
          | const => rfl
          | var n =>
            simp [immediate,get,Std.HashMap.getElem?_eq_none
              (Std.HashMap.not_mem_of_isEmpty (a := n) empty),Info.word?]
        cases f <;> simp [adjust,same]
      · have ok := List.all_eq_true.mp fixed f hf
        cases f with
        | memory _ p n _ => cases p <;> cases n <;> first | rfl | contradiction
        | ranges _ a b n _ => cases a <;> cases b <;> cases n <;> first | rfl | contradiction
        | _ => rfl
    · rfl
  · exact (List.map_id fees).symm

theorem Prefix.priced {q : Context} {u v fees} {Q : Post} (dead : Bool)
    (part : Prefix q.holds u v Q) :
    Prefix q.holds (.meter fees u) (.meter (q.adjustFees dead fees) v) Q := by
  intro src d s x a b r pre after
  rw [Context.adjustFees_eq]
  exact metered (fees := fees) _ (Context.price pre dead) r (fun step eq => part step (eq.symm ▸ pre) after)

theorem Tail.priced {q : Context} {dead u v fees}
    (body : Tail dead q.holds u v) :
    Tail dead q.holds (.meter fees u) (.meter (q.adjustFees dead fees) v) := by
  intro src d s x a b r pre endAt
  rw [Context.adjustFees_eq]
  exact metered (fees := fees) _ (Context.price pre dead) r (fun step eq => body step (eq.symm ▸ pre) endAt)

structure Fact (q : Context) (e : Expr) where
  info : Info
  sound : ∀ {m env v}, q.holds m env → fetch m env e = some v → info.matches v

namespace Fact
variable {q : Context} {e : Expr}

def unknown (q : Context) (e : Expr) : Fact q e := ⟨.unknown,fun _ _ => trivial⟩

def atom (q : Context) : (e : Expr) → Fact q e
  | .literal (.uint n) => ⟨.word n,by
    intro m env v _ h
    exact (Option.some.inj h).symm⟩
  | .var n => ⟨q.get n,fun h hit => h.2.1 n _ hit⟩
  | .buffer => ⟨.snapshot q.buffer,by
    intro m env v h hit
    exact ⟨m,(Option.some.inj hit).symm,h.1⟩⟩
  | other => unknown q other

def post (q : Context) (i : Info) : Post := fun m env vs =>
  q.holds m env ∧ ∃ v, vs = [v] ∧ i.matches v

theorem bind {i : Info} {n m x vs} (h : post q i m x vs) :
    ∃ v, vs = [v] ∧ (q.push n i).holds m ((n,v)::x) := by
  obtain ⟨old,v,eq,matchVal⟩ := h
  exact ⟨v,eq,Context.add old n matchVal⟩

end Fact
end Decompiler.High.Track
