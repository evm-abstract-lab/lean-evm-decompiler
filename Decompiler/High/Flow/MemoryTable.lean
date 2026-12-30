import Decompiler.High.Flow.Packed
import Decompiler.High.Flow.Location
import Decompiler.High.Flow.Candidates

/-!
Recover labels selected from a sequence of word stores. A load has to
resolve at every possible displacement, including those not observed by
the scanner. Addresses use modular word arithmetic, but separation is
checked on the actual, non-wrapping byte ranges by Immutable.forward?.
-/
namespace Decompiler.High.Flow.MemoryTable
open EvmSemantics EVM EvmLang.High
open Immutable (Image Holds)

/-- Keep the actual operand equation in scope. Walking past a write here
    is only for arithmetic. The subsequent read uses the entire image. -/
private structure Equation (i : Image) (p : Arg) where
  op : IR.Binary
  a : Arg
  b : Arg
  holds : ∀ {src orig env mem v}, Holds src orig env i mem → p.word env = some v →
    ∃ x y, a.word env = some x ∧ b.word env = some y ∧ op.apply x y = v

private def Equation.lift {i p} (e : Equation i p) (j : Image)
    (prev : ∀ {src orig env mem}, Holds src orig env j mem → ∃ old, Holds src orig env i old) :
    Equation j p :=
  ⟨e.op,e.a,e.b,by
    intro src orig env mem v h read
    obtain ⟨_,before⟩ := prev h
    exact e.holds before read⟩

private def equation? (p : Arg) : (i : Image) → Option (Equation i p)
  | .arithmetic prev op a b out => do
    if same : p = out then
      return ⟨op,a,b,by
        subst out
        intro src orig env mem v h read
        cases h with
        | arithmetic _ left right val =>
          exact ⟨_,_,left,right,Option.some.inj (val.symm.trans read)⟩⟩
    return (← equation? p prev).lift _ (by intro src orig env mem h; cases h; exact ⟨_,by assumption⟩)
  | .read prev .. | .copy prev .. | .store prev .. => do
    return (← equation? p prev).lift _ (by intro src orig env mem h; cases h; exact ⟨_,by assumption⟩)
  | _ => none

private structure Values (i : Image) (p : Arg) where
  words : List UInt256
  covers : ∀ {src orig env mem v}, Holds src orig env i mem → p.word env = some v → v ∈ words

private theorem round (x : UInt256) : UInt256.ofNat x.toNat = x := by
  unfold UInt256.ofNat UInt256.toNat
  simp

private def range? {i p} (lo hi : Nat)
    (bound : ∀ {src orig env mem v}, Holds src orig env i mem → Arg.word env p = some v →
      lo ≤ v.toNat ∧ v.toNat < hi) : Option (Values i p) := do
  guard (lo < hi && hi - lo ≤ 32)
  return ⟨(List.range' lo (hi-lo)).map UInt256.ofNat,by
    intro src orig env mem v h read
    obtain ⟨a,b⟩ := bound h read
    refine List.mem_map.mpr ⟨v.toNat,List.mem_range'.mpr ⟨v.toNat-lo,by omega,?_⟩,round v⟩
    rw [Nat.one_mul,Nat.add_sub_of_le a]⟩

private def small? {i p} (e : Equation i p) : Option (Values i p) := do
  match op : e.op with
  | .and =>
    let hi := min (Bounds.interval e.a).2 (Bounds.interval e.b).2
    return ← range? 0 hi (by
      intro src orig env mem v h read
      obtain ⟨x,y,ax,by',rfl⟩ := e.holds h read
      rw [op]
      refine ⟨Nat.zero_le _,?_⟩
      change (x.toNat &&& y.toNat)%UInt256.size < hi
      apply Nat.lt_min.mpr
      exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le ..) Nat.and_le_left) (Bounds.within ax).2,
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le ..) Nat.and_le_right) (Bounds.within by').2⟩)
  | .mod =>
    let hi := (Bounds.interval e.b).2-1
    if pos : 0 < hi then
      return ← range? 0 hi (by
        intro src orig env mem v h read
        obtain ⟨x,y,_,by',rfl⟩ := e.holds h read
        rw [op]
        refine ⟨Nat.zero_le _,?_⟩
        change (x.mod y).toNat < hi
        rw [UInt256.mod]
        split
        · exact pos
        · rename_i nz
          exact Nat.lt_of_lt_of_le (Nat.mod_lt x.toNat (Nat.pos_of_ne_zero nz))
            (Nat.le_sub_one_of_lt (Bounds.within by').2))
    none
  | _ => none

/-- Split on operand values only inside the proof. Evaluating the actual
    binary operation on each pair includes wraparound and zero divisors. -/
private def values? (i : Image) (p : Arg) : Nat → Option (Values i p)
  | 0 => none
  | fuel+1 => do
    let bounds := Bounds.interval p
    if let some result := range? (i := i) (p := p) bounds.1 bounds.2 (fun _ a => Bounds.within a) then
      return result
    let eq ← equation? p i
    if let some result := small? eq then return result
    guard (eq.op == .mul || eq.op == .shl || eq.op == .add || eq.op == .sub)
    let left ← values? i eq.a fuel
    let right ← values? i eq.b fuel
    guard (left.words.length * right.words.length ≤ 32)
    return ⟨left.words.flatMap fun x => right.words.map (eq.op.apply x),by
      intro src orig env mem v h read
      obtain ⟨x,y,ax,by',rfl⟩ := eq.holds h read
      exact List.mem_flatMap.mpr ⟨x,left.covers h ax,List.mem_map.mpr ⟨y,right.covers h by',rfl⟩⟩⟩

private structure Offsets (i : Image) (p : Arg) where
  root : Arg
  deltas : List UInt256
  covers : ∀ {src orig env mem v}, Holds src orig env i mem → p.word env = some v →
    ∃ x d, root.word env = some x ∧ d ∈ deltas ∧ x.add d = v

private def offsets? (i : Image) (p : Arg) : Option (Offsets i p) := do
  if let some result := values? i p 5 then
    return ⟨.literal 0,result.words,by
      intro src orig env mem v h read
      refine ⟨0,v,rfl,result.covers h read,?_⟩
      rw [Reading.WordLayout.add_comm,MemoryPresentation.ErrorFrame.add_zero]⟩
  let eq ← equation? p i
  if add : eq.op = .add then
    if let some left := values? i eq.a 4 then
      return ⟨eq.b,left.words,by
        intro src orig env mem v h read
        obtain ⟨x,y,ax,by',rfl⟩ := eq.holds h read
        refine ⟨y,x,by',left.covers h ax,?_⟩
        rw [add,Reading.WordLayout.add_comm]; rfl⟩
    let right ← values? i eq.b 4
    return ⟨eq.a,right.words,by
      intro src orig env mem v h read
      obtain ⟨x,y,ax,by',rfl⟩ := eq.holds h read
      refine ⟨x,y,ax,right.covers h by',?_⟩
      rw [add]; rfl⟩
  none

/-- A fixed entry must come from a validated label. Each possible value
    of a previously joined label is checked against the physical image. -/
private structure Labels (src : ByteArray) (v : Arg) where
  pcs : List Nat
  valid : ∀ n ∈ pcs, Decode.isValidJumpDest src n = true
  contains : ∀ {env w}, v.word env = some w → w.toNat ∈ pcs

private def labels? {src} (g : SourceInfo src) : (v : Arg) → Option (Labels src v)
  | .literal x =>
    if ok : g.targets.accepts x.toNat then
      some ⟨[x.toNat],by intro n mem; cases List.mem_singleton.mp mem; exact g.target ok,
        by intro env w read; cases read; exact List.mem_singleton_self _⟩
    else none
  | .choices _ ns => do
    guard (!ns.isEmpty && ns.length ≤ 32)
    if ok : ∀ n ∈ ns, g.targets.accepts n = true then
      return ⟨ns,fun n mem => g.target (ok n mem),fun h => (Arg.choices_word.mp h).2⟩
    else none
  | _ => none

private structure Entries (src : ByteArray) (i : Image) (p root : Arg) (ds : List UInt256) where
  pcs : List Nat
  valid : ∀ n ∈ pcs, Decode.isValidJumpDest src n = true
  read : ∀ {orig env mem x d}, Holds src orig env i mem → root.word env = some x → d ∈ ds →
    p.word env = some (x.add d) → (MachineState.readWord mem (x.add d).toNat).toNat ∈ pcs

/-- Under the selected displacement the address equation may be added to
    the image, with no change to its memory. In particular the older
    displacement calculations remain available to the alias proof. -/
private def entry? {src} (g : SourceInfo src) (i : Image) (p root : Arg) (d : UInt256) :
    Option (Entries src i p root [d]) := do
  match base : root with
  | .literal x =>
    let known ← Immutable.forward? (.literal (x.add d)) i
    let labels ← labels? g known.value
    return ⟨labels.pcs,labels.valid,by
      intro orig env mem y delta h first memD _
      subst root
      cases first
      cases List.mem_singleton.mp memD
      exact labels.contains (known.read h rfl)⟩
  | _ =>
    let known ← Immutable.forward? p (.arithmetic i .add root (.literal d) p)
    let labels ← labels? g known.value
    return ⟨labels.pcs,labels.valid,by
      intro orig env mem x delta h first memD pos
      cases List.mem_singleton.mp memD
      exact labels.contains (known.read (.arithmetic h first rfl pos) pos)⟩

private def entries? {src} (g : SourceInfo src) (i : Image) (p root : Arg) :
    (ds : List UInt256) → Option (Entries src i p root ds)
  | [] => some ⟨[],by simp,by simp⟩
  | d::ds => do
    let a ← entry? g i p root d
    let b ← entries? g i p root ds
    return ⟨a.pcs ++ b.pcs,by
      intro n mem
      exact (List.mem_append.mp mem).elim (a.valid n) (b.valid n),by
      intro orig env mem x delta h base memD pos
      apply List.mem_append.mpr
      rcases List.mem_cons.mp memD with eq | mem
      · exact .inl (a.read h base (List.mem_singleton.mpr eq) pos)
      · exact .inr (b.read h base mem pos)⟩

structure Selection (src : ByteArray) (i : Image) (p : Arg) where
  pcs : List Nat
  valid : ∀ n ∈ pcs, Decode.isValidJumpDest src n = true
  complete : ∀ {orig env mem off}, Holds src orig env i mem → p.word env = some off →
    (MachineState.readWord mem off.toNat).toNat ∈ pcs

def select? {src} (g : SourceInfo src) (i : Image) (p : Arg) : Option (Selection src i p) := do
  if let some known := Immutable.forward? p i then
    let labels ← labels? g known.value
    return ⟨labels.pcs,labels.valid,fun h pos => labels.contains (known.read h pos)⟩
  let offsets ← offsets? i p
  let entries ← entries? g i p offsets.root offsets.deltas
  let pcs := entries.pcs.eraseDups
  guard (!pcs.isEmpty && pcs.length ≤ 32)
  return ⟨pcs,fun n h => entries.valid n (List.mem_eraseDups.mp h),by
    intro orig env mem off h pos
    obtain ⟨x,d,read,sel,rfl⟩ := offsets.covers h pos
    exact List.mem_eraseDups.mpr (entries.read h read sel pos)⟩

/-- Preserve the original dynamic MLOAD, including its memory expansion
    and possible OOG. Only the abstract result of this particular read
    gains the finite membership fact. -/
def load {src pc i p port} (selection : Selection src i p)
    (site : Dispatcher.Valid src pc .MLOAD none) (rest : List Arg)
    (room : rest.length+1 ≤ 1024) (id : Nat) (fresh : Fresh id rest) (safe : floor port ≤ id)
    (tail : Region src (pc+1) (.choices id selection.pcs::rest) port) :
    Packed.Committed src pc (p::rest) port i where
  body := .bind false [some id] (.meter [.memory 3 (Bytes.operand p) (.const 32) 0]
    (Bytes.unpackWord (Bytes.slice .buffer p (.literal 32)))) tail.body
  closes := by
    intro d s env ks vs r vals orig image sc inside
    have fits : vs.length+Operation.MLOAD.pushArity ≤ 1024+Operation.MLOAD.popArity := by
      rw [argLength vals]; exact Nat.add_le_add_right room 1
    rw [arguments_cons] at vals
    cases pos : p.word env <;> simp [pos] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i off remaining
    subst vs
    have source := (instruction r site fits).trans (Bytes.sourceLoad s pc off remaining)
    refine Bytes.bindRead tail fresh safe r site (fun _ _ => rfl) kept
      (Bytes.quoteRead s 3 0 pos (show Arg.word env (.literal 32) = some 32 from rfl))
      source (Bytes.load_eval (Bytes.paidReady r _ _) pos) ?_ sc inside
    exact Arg.choices_word.mpr ⟨by simp [List.lookup],selection.complete image pos⟩

/-- An index followed by a direct jump, possibly through a low mask.
    No value information is inferred from the mask in this scan. -/
private def endpoint (src : ByteArray) (pc : Nat) : Bool := Id.run do
  let some op := src[pc+1]? | return false
  if op == 0x56 then return true
  let width := pushWidth op
  return width > 0 && src[pc+2+width]? == some 0x16 && src[pc+3+width]? == some 0x56

private structure Prefix where
  sites : List Nat := []
  count : Nat := 0
  via : Option (Nat × Nat) := none

/-- Record suffixes sharing the same read. A later initialization may
    supersede an earlier one. The shorter window starts with arbitrary
    memory and still has to prove the selected word in its entirety. -/
private def record (src : ByteArray) (load : Nat) (path : Prefix)
    (out : Std.HashMap Nat TableWindow) : Std.HashMap Nat TableWindow := Id.run do
  let mut sites := [load]
  let mut stores := 0
  let mut reads := 0
  let mut result := out
  for pc in path.sites.take 34 do
    sites := pc::sites
    if src[pc]? == some 0x52 then
      stores := stores+1
      if stores > 32 then break
      let via := path.via.filter fun (jump,_) => pc < jump
      result := result.insert pc ⟨sites,stores,load,via⟩
    else
      reads := reads+1
      if reads > 2 then break
  return result

/-- A stack rearrangement can expose a saved continuation. This only
    proposes the next physical label. Packed.compileAt? must still find
    that exact literal on top of the stack at the indicated JUMP. -/
private def adjacent {src} (g : SourceInfo src) (previous jump : Nat) : Bool :=
  let b := src[previous]?.getD 0
  (b == 0x50 || (0x80 ≤ b && b ≤ 0x9f)) && previous+1 == jump &&
    src[jump]? == some 0x56 && g.targets.accepts (jump+1)

private theorem adjacent_site {src} (g : SourceInfo src) {previous jump}
    (hit : adjacent g previous jump = true) :
    previous+1 = jump ∧ src[jump]? = some 0x56 ∧
      Decode.isValidJumpDest src (jump+1) = true := by
  simp only [adjacent,Bool.and_eq_true,beq_iff_eq] at hit
  exact ⟨hit.1.1.2,hit.1.2,g.target hit.2⟩

/-- Schedule at most one forward jump. Neither policy crosses a conditional
    successor, a call, a copy or a partial write. -/
private def scan {src} (graph : SourceInfo src) (lost : Nat) (returns : Bool) :
    Std.HashMap Nat TableWindow := Id.run do
  if lost == 0 || !(src[lost-1]? == some 0x51 || src[lost-1]? == some 0x16) then return {}
  let mut pc := 0
  let mut path : Prefix := {}
  let mut entries : Std.HashMap Nat Prefix := {}
  let mut result := {}
  let mut prior := 0
  for _ in [:src.size] do
    let some byte := src[pc]? | break
    if path.count ≥ 256 then path := {}
    if byte == 0x52 || byte == 0x51 then
      if byte == 0x51 && endpoint src pc then result := record src pc path result
      path := {path with sites := pc::path.sites}
    else if byte == 0x56 then
      if !path.sites.isEmpty && path.via.isNone then
        if let some (.Push _,some (dest,_)) := Fetch.decode src prior then
          if dest.toNat > pc && graph.targets.accepts dest.toNat then
            entries := entries.insert dest.toNat {path with via := some (pc,dest.toNat)}
        else if returns && adjacent graph prior pc then
          entries := entries.insert (pc+1) {path with via := some (pc,pc+1)}
      path := {}
    else if byte == 0x5b then
      path := entries.getD pc {}
    else if !(1 ≤ byte && byte ≤ 0x1d || 0x5f ≤ byte && byte ≤ 0x9f ||
        byte == 0x50 || byte == 0x54 || byte == 0x55 || byte == 0x5c || byte == 0x5d ||
        byte == 0x30 || 0x32 ≤ byte && byte ≤ 0x36 || byte == 0x38 || byte == 0x3a ||
        byte == 0x3d || 0x41 ≤ byte && byte ≤ 0x48 || byte == 0x4a) then
      path := {}
    path := {path with count := path.count+1}
    prior := pc
    pc := pc + 1 + pushWidth byte
  return result

def windows {src} (graph : SourceInfo src) (lost : Nat) := scan graph lost false

def returning {src} (graph : SourceInfo src) (lost : Nat) := scan graph lost true

end Decompiler.High.Flow.MemoryTable
