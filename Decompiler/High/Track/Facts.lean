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
  | snapshot (cells : Cells)
  deriving Inhabited

def Info.matches : Info → Scalar → Prop
  | .unknown, _ => True
  | .word n, v => v = .uint n
  | .snapshot cells, v => ∃ m, v = Bytes.snapshot m ∧ represents m cells

def Info.word? : Info → Option UInt256
  | .word n => some n
  | _ => none

theorem Info.known {a v n} (h : Info.matches a v) (found : Info.word? a = some n) :
    v = .uint n := by
  cases a <;> cases found; exact h

def Info.cells? : Info → Option Cells
  | .snapshot cells => some cells
  | _ => none

theorem Info.content {a v cells} (h : Info.matches a v) (found : Info.cells? a = some cells) :
    ∃ m, v = Bytes.snapshot m ∧ represents m cells := by
  cases a <;> cases found; exact h

structure Context where
  buffer : Cells := []
  defs : Std.HashMap Nat Info := {}

def Context.get (q : Context) (n : Nat) := q.defs[n]?.getD Info.unknown

def Context.holds (q : Context) : Pre := fun m x =>
  represents m q.buffer ∧ (∀ n v, x.lookup n = some v → (q.get n).matches v) ∧
    ∀ n w, (q.get n).word? = some w → x.lookup n = some (.uint w)

theorem Context.empty (m : ByteArray) : Context.holds {} m [] :=
  ⟨by simp [represents],by simp [List.lookup],by simp [get,Info.word?]⟩

def Context.push (q : Context) (n : Nat) (v : Info) : Context :=
  match v with
  | .unknown => if q.defs.contains n then {q with defs := q.defs.erase n} else q
  | _ => {q with defs := q.defs.insert n v}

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
  refine ⟨?_,?_⟩
  · have same : (q.push n i).buffer = q.buffer := by cases i <;> simp only [push]; split <;> rfl
    rw [same]; exact h.1
  constructor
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

theorem Prefix.priced {q : Context} {u v fees} {Q : Post} (dead : Bool)
    (safe : List.all fees ordinary = true) (part : Prefix q.holds u v Q) :
    Prefix q.holds (.meter fees u) (.meter (fees.map (q.adjust dead)) v) Q := by
  intro src d s x a b r pre after
  exact metered _ (Context.price pre dead) r safe (fun step eq => part step (eq.symm ▸ pre) after)

theorem Tail.priced {q : Context} {dead u v fees}
    (safe : List.all fees ordinary = true) (body : Tail dead q.holds u v) :
    Tail dead q.holds (.meter fees u) (.meter (fees.map (q.adjust dead)) v) := by
  intro src d s x a b r pre endAt
  exact metered _ (Context.price pre dead) r safe (fun step eq => body step (eq.symm ▸ pre) endAt)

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

def post (g : Fact q e) : Post := fun m env vs =>
  q.holds m env ∧ ∃ v, vs = [v] ∧ g.info.matches v

theorem bind (g : Fact q e) {n m x vs} (h : g.post m x vs) :
    ∃ v, vs = [v] ∧ (q.push n g.info).holds m ((n,v)::x) := by
  obtain ⟨old,v,eq,matchVal⟩ := h
  exact ⟨v,eq,Context.add old n matchVal⟩

end Fact
end Decompiler.High.Track
