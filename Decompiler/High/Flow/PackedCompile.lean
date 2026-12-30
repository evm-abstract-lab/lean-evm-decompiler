import Decompiler.High.Flow.CheckedDecode
import Decompiler.High.Flow.PackedRead
import Decompiler.High.Flow.MemoryTable
import Decompiler.High.Flow.Overwrite
import Decompiler.High.Flow.PackedEffects
import Decompiler.High.Flow.ImmutableCompile
import Decompiler.High.Flow.Algebra
import Decompiler.High.Flow.StorageKeys
import Decompiler.Memory.ObjectFrames

/-!
Stage proposed memory windows, storage keys and repeated loads.
Every intervening operation must have an explicit lifting rule. An
unexpected writer or failed check leaves the ordinary path available.
-/
namespace Decompiler.High.Flow.Packed
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (Suffix Image wire scalar store)
open DecompilerBase.Formal (Row Imm)
open Dispatcher (Valid)

/-- A mask removed by a range proof still supplies source evidence
    about the particular binding at its own price checkpoint. This note
    cannot establish a range or influence the computed program. -/
def elidedMask (row : Row) (slots : List Arg) : Option (Nat × Nat) := do
  guard (row.opcode == 0x16)
  let (id,mask) ← match slots with
    | .literal k::.bounded n ..::_ | .bounded n ..::.literal k::_ => some (n,k)
    | _ => none
  let w := mask.toNat.log2+1
  guard (w < 256 && w%8 == 0 && mask.toNat == 2^w-1)
  return (id,w)

inductive Site where
  | charge (writer : Bool) (row : Row) (mask : Option (Nat × Nat))
  | value (row : Row)
  | intermediate (row : Row)
  | sample (row : Row)
  | update (row : Row)

structure Plan (src : ByteArray) (pc : UInt256) (slots : List Arg) (image : Image) (port : Option Port) where
  next : UInt256
  args : List Arg
  fresh : Nat
  count : Nat
  work : Nat
  sites : List Site
  lift : Region src next args port → Suffix src pc slots image (.resume port)

private def before {src pc slots i pc' slots' i' port} (site : Site) (work : Nat)
    (t : Plan src pc' slots' i' port)
    (wrap : Suffix src pc' slots' i' (.resume port) → Suffix src pc slots i (.resume port)) :
    Plan src pc slots i port :=
  ⟨t.next,t.args,t.fresh,t.count+1,t.work+work,site::t.sites,fun tail => wrap (t.lift tail)⟩

private def digest? (src : ByteArray) (i : Image) (p n : UInt256) :
    Option ((cut : Shorter i) × Immutable.Digest src cut.image p n) := do
  if let some value := storageDigest? src i p n then return ⟨⟨i,fun h => h⟩,value⟩
  let cut ← shorter? i
  return ⟨cut,← storageDigest? src cut.image p n⟩

/-- One checked jump into a short arithmetic helper. Both the transfer
    and the first JUMPDEST stay in the fee and source sequences. -/
private structure Edge (src : ByteArray) where
  site : Nat
  addr : UInt256
  legal : Decode.isValidJumpDest src addr.toNat = true

private def compileAt? {src : ByteArray} (table : Option (SourceInfo src))
    (edge : Option (Edge src)) (port : Option Port) (rowAt : ByteArray → UInt256 → Operation → Row)
    (stepCost : Nat → Nat → Nat) (fs : List Field) (writers : List Nat)
    (pc : UInt256) (slots : List Arg) (fresh : Nat) (i : Image) :
    Nat → Option (Plan src pc slots i port)
  | 0 => none
  | fuel+1 => do
    if !fs.isEmpty && writers.isEmpty then
      let commit ← commit? (src := src) (pc := pc) (slots := slots) i fs
      return ⟨pc,slots,fresh,0,0,[],commit⟩
    let ⟨(op,imm),rd⟩ ← fetch? src pc.toNat
    if cap : slots.length+op.pushArity ≤ 1024+op.popArity then
      if let some ⟨site⟩ := checkedSite? src pc (op := op) (imm := imm) rd then
        let row := rowAt src pc op
        let work := stepCost pc.toNat slots.length
        let next := fun stack id => compileAt? (src := src) table edge port rowAt stepCost fs writers (pc+1) stack id i fuel
        let go : (o : Operation) → (arg : Imm) → Valid src pc o arg →
            slots.length+o.pushArity ≤ 1024+o.popArity → Option (Plan src pc slots i port) := fun
        | .Push p,arg,checked,room => do
          let ⟨(v,w),rule⟩ ← pushInput? p arg
          let t ← compileAt? table edge port rowAt stepCost fs writers (pc+UInt256.ofNat w) (.literal v::slots) fresh i fuel
          return before (.charge false row none) work t fun tail =>
            wire checked room (fun _ _ => rfl) (fun s env vs _ vals h => by
              refine ⟨v::vs,?_,paidPush p arg v w rule s pc vs h⟩
              rw [arguments_cons,vals]; rfl) tail
        | .Dup d,none,checked,room => do
          match found : slots[d.idx.val]? with
          | none => none
          | some x =>
            let t ← next (x::slots) fresh
            return before (.charge false row none) work t (wire checked room (fun _ _ => rfl) (dupStep d x found))
        | .Swap d,none,checked,room => do
          match found : slots.exchange 0 (d.idx.val+1) with
          | none => none
          | some after =>
            let t ← next after fresh
            return before (.charge false row none) work t (wire checked room (fun _ _ => rfl) (swapStep d found))
        | .StackMemFlow .POP,none,checked,room => do
          match hs : slots with
          | _::rest =>
            let t ← next rest fresh
            return before (.charge false row none) work t (by subst slots; exact wire checked room (fun _ _ => rfl) popStep)
          | _ => none
        | .StackMemFlow .JUMP,none,checked,room => do
          let some hop := edge | none
          guard (pc.toNat == hop.site)
          match hs : slots with
          | .literal addr::rest =>
            if exactAddr : addr = hop.addr then
              let t ← compileAt? table edge port rowAt stepCost fs writers addr rest fresh i fuel
              return before (.charge false row none) work t (by
                subst slots
                exact wire checked room (fun _ _ => rfl) (jumpStep (addr := addr) (exactAddr ▸ hop.legal)))
            else none
          | _ => none
        | .StackMemFlow .JUMPDEST,none,checked,room => do
          let some hop := edge | none
          guard (pc == hop.addr)
          let t ← next slots fresh
          return before (.charge false row none) work t
            (wire checked room (fun _ _ => rfl) (fun _ _ vs _ vals _ => ⟨vs,vals,rfl⟩))
        | .StackMemFlow .MLOAD,none,checked,room => do
          guard (writers.head? == some pc.toNat)
          match hs : slots with
          | p::rest =>
            if writers.tail.isEmpty then
              if let some g := table then
                let selected ← MemoryTable.select? g i p
                if ok : Fresh fresh rest ∧ floor port ≤ fresh ∧ rest.length+1 ≤ 1024 then
                  let commit ← commitThen? (src := src) (pc := pc) (slots := p::rest) i fs
                  let stack := Arg.choices fresh selected.pcs::rest
                  -- The committed image precedes the real load. Its row is
                  -- attached by the caller, outside the group of stores.
                  return ⟨pc+1,stack,fresh+1,1,work+selected.pcs.length,[],by
                    subst slots
                    exact fun tail => commit (MemoryTable.load selected checked rest
                      ok.2.2 fresh ok.1 ok.2.1 tail)⟩
                else return ← none
              let known ← Immutable.forward? p i
              let stack := known.value::rest
              let finish : ∀ {q}, Region src (pc+1) stack q → Suffix src (pc+1) stack i (.resume q) ←
                match fs with
                | [] => Algebra.finish? i
                | [_] => some (commitRaw i)
                | _ => commit? i fs
              let lift : Region src (pc+1) stack port → Suffix src pc slots i (.resume port) := by
                intro tail
                subst slots
                exact Immutable.forwardLoad p rest checked room known (finish tail)
              return ⟨pc+1,stack,fresh,1,work,[.charge false row none],lift⟩
            if ok : Fresh fresh slots ∧ Fresh fresh i.live ∧ floor port ≤ fresh then
              let t ← compileAt? table edge port rowAt stepCost fs writers.tail (pc+1)
                (.local fresh::rest) (fresh+1) (.read i p (.local fresh)) fuel
              return before (.value row) work t (by
                subst slots
                exact fun tail => Immutable.loadIn p rest checked room fresh ok.1 ok.2.1 ok.2.2 tail)
            else none
          | _ => none
        | .StackMemFlow .MSTORE,none,checked,room => do
          guard (writers.head? == some pc.toNat)
          match hs : slots with
          | p::v::rest =>
            let t ← compileAt? table edge port rowAt stepCost fs writers.tail (pc+1) rest fresh (.store i p v) fuel
            return before (.charge true row none) work t (by subst slots; exact store p v rest checked room)
          | _ => none
        | .Keccak .KECCAK256,none,checked,room => do
          guard (writers.head? == some pc.toNat)
          match hs : slots with
          | .literal off::.literal len::rest =>
            let ⟨cut,display⟩ ← digest? src i off len
            if ok : Fresh fresh rest ∧ Fresh fresh cut.image.live ∧ floor port ≤ fresh then
              let emit : Suffix src (pc+1) (.local fresh::rest) cut.image (.resume port) →
                  Suffix src pc slots i (.resume port) := by
                intro tail
                subst slots
                exact cut.restore (Immutable.hashWith off len rest checked room fresh ok.1 ok.2.1 ok.2.2 display tail)
              if !writers.tail.isEmpty then
                let t ← compileAt? table edge port rowAt stepCost fs writers.tail (pc+1)
                  (.local fresh::rest) (fresh+1) cut.image fuel
                return before (.intermediate row) work t emit
              let commit ← commit? (src := src) (pc := pc+1) (slots := .local fresh::rest) cut.image fs
              return ⟨pc+1,.local fresh::rest,fresh+1,1,work,[.value row],fun tail => emit (commit tail)⟩
            else none
          | _ => none
        | operation,none,checked,room => do
          if let some a := Read.ofOp operation then
            if fs.isEmpty && writers.isEmpty && !addressRead a then return ← none
            if eq : a.op = operation then
              if free : Fresh fresh slots ∧ Fresh fresh i.live ∧ floor port ≤ fresh then
                let t ← compileAt? table edge port rowAt stepCost fs writers (pc+1) (readArg a fresh::slots)
                  (fresh+1) i fuel
                return before (.sample row) work t
                  (sample a (eq ▸ checked) slots (by rw [eq]; exact room) fresh free.1 free.2.1 free.2.2)
          if !writers.isEmpty then
            if let some a := Effect.ofOp operation then
              guard (a != .calldataload || table.isSome)
              if eligible : independent a = true ∧ a.op = operation then
                let args := slots.take a.op.popArity
                let rest := slots.drop a.op.popArity
                have split : args++rest = slots := List.take_append_drop ..
                if ok : args.length = a.op.popArity ∧ Fresh fresh rest ∧
                    Fresh fresh i.live ∧ floor port ≤ fresh then
                  let label := match a.shape with
                    | .word => Site.sample row
                    | .unit => Site.update row
                  let after := match a.shape with | .word => fresh+1 | .unit => fresh
                  let t ← next (a.shape.slots fresh rest) after
                  have fits : (args++rest).length+a.op.pushArity ≤ 1024+a.op.popArity := by
                    rw [split,eligible.2]; exact room
                  return before label work t fun tail =>
                    split ▸ effect a eligible.1 (eligible.2 ▸ checked) args rest ok.1 fits fresh
                      ok.2.1 ok.2.2.1 ok.2.2.2 tail
                else none
          if let some op := binary? operation then
            match hs : slots with
            | a::b::rest =>
              -- A scalar prefix must not hide a quotient that has a
              -- dedicated shift spelling and a checked upper bound.
              if fs.isEmpty && op == .div && a.binding.isSome then
                if let .literal divisor := b then
                  if divisor.toNat ≥ 256 && divisor.toNat == 2^divisor.toNat.log2 then return ← none
              if eq : (binaryRule op).op = operation then
                if let some hit := Algebra.reuse? i op a b then
                  let stack := hit.val::rest
                  let t ← if fs.isEmpty && writers.isEmpty && (constants [a,b]).isNone then next stack fresh <|> do
                    let finish ← Algebra.finish? (src := src) (pc := pc+1) (slots := stack) i
                    pure (⟨pc+1,stack,fresh,0,0,[],finish⟩ : Plan src (pc+1) stack i port)
                  else next stack fresh
                  return before (.charge false row (elidedMask row slots)) work t (by
                    subst slots; subst operation
                    exact Immutable.reuseBinary op checked a b rest room hit.val
                      (fun h x y => hit.property h x y))
                if free : Fresh fresh slots ∧ Fresh fresh i.live ∧ floor port ≤ fresh then
                  let t ← compileAt? table edge port rowAt stepCost fs writers (pc+1) (.local fresh::rest) (fresh+1)
                    (.arithmetic i op a b (.local fresh)) fuel
                  return before (.value row) work t (by
                    subst slots; subst operation
                    exact fun tail => Immutable.remember op checked a b rest room fresh free.1 free.2.1 free.2.2 tail)
            | _ => pure ()
            return ← none
          let o ← operator? operation
          if eq : o.op = operation then
            let args := slots.take o.op.popArity
            let rest := slots.drop o.op.popArity
            have split : args++rest = slots := List.take_append_drop ..
            have fits : (args++rest).length+o.op.pushArity ≤ 1024+o.op.popArity := by rw [split,eq]; exact room
            if arity : args.length = o.op.popArity then
              match fixed : constants args with
              | some xs =>
                let t ← next (.literal (o.value xs)::rest) fresh
                return before (.charge false row none) work t fun tail => split ▸
                  wire (slots := args++rest) (op := o.op) (eq ▸ checked) fits o.quiet (fun s env vs _ vals paid => by
                    have inputs := constants_read fixed env
                    rw [arguments_append,inputs] at vals
                    cases kept : arguments env rest <;> simp [kept] at vals
                    subst vs
                    refine ⟨_,?_,o.source s pc xs _ ((argLength inputs).trans arity) _ paid⟩
                    rw [arguments_cons,kept]; rfl) tail
              | none =>
                if free : Fresh fresh rest ∧ Fresh fresh i.live ∧ floor port ≤ fresh then
                  let t ← next (.local fresh::rest) (fresh+1)
                  return before (.value row) work t fun tail =>
                    split ▸ scalar o (eq ▸ checked) args rest arity fits fresh free.1 free.2.1 free.2.2 tail
                else none
            else none
          else none
        | _,_,_,_ => none
        go op imm site cap
      else none
    else none
termination_by fuel => fuel
decreasing_by all_goals omega

private def identityOperand : Arg → Bool
  | .literal n => n == 0 || n == 1 || n.toNat == UInt256.size - 1
  | _ => false

/-- Only a scheduling hint. Avoid trying an entire typed prefix when a
    second expression cannot possibly consume the current result. Skip
    PUSH data, and stop immediately at any control or effect boundary. -/
private def candidate (src : ByteArray) (pc : Nat) (op : Operation) (slots : List Arg) : Bool := Id.run do
  let some f := binary? op | return false
  let a::b::_ := slots | return false
  if let (.literal _, .literal _) := (a,b) then return false
  if a == b || identityOperand a || identityOperand b then return true
  if let .literal n := a then
    if (f == .shl || f == .shr) && n.toNat ≥ 256 then return true
  let some first := src[pc]? | return false
  let mut next := pc+1
  for _ in [:15] do
    let some byte := src[next]? | return false
    if byte == first || (first == 1 && byte == 3) || (first == 3 && byte == 1) ||
        (first == 0x1b && byte == 0x16) then return true
    unless (0x5f ≤ byte && byte ≤ 0x9f) || byte == 0x50 || (1 ≤ byte && byte ≤ 0x1e) do return false
    next := next + 1 + pushWidth byte
  return false

private def shuffle (op : UInt8) : Bool :=
  op == 0x50 || (0x5f ≤ op && op ≤ 0x9f)

private def reserved (pc : Nat) (p : Port) :=
  p.pc.toNat == pc || p.exit.any (·.pc.toNat == pc) || p.index.contains pc

/-- An optional control-flow recovery pass. Begin at a stored label,
    account for each effect through the selected load, and keep the
    actual source MLOAD outside the ordered buffer commit. -/
def table? {src} (g : SourceInfo src) (barriers : List Port) (stepCost : Nat → Nat → Nat)
    (pc : UInt256) (slots : List Arg) (fresh budget : Nat) (port : Option Port) :
    Option (Plan src pc slots .initial port × Row) := do
  let hint ← g.tableWindows[pc.toNat]?
  match slots with
  | _::.literal v::_ => guard (g.targets.accepts v.toNat)
  | _::.choices _ labels::_ => guard (!labels.isEmpty && labels.all g.targets.accepts)
  | _ => return ← none
  let edge ← match hint.via with
    | none => pure none
    | some (jump,dest) => do
      guard (!port.any (reserved dest) && !barriers.any (reserved dest))
      let addr := UInt256.ofNat dest
      if ok : g.targets.accepts addr.toNat then pure (some (Edge.mk jump addr (g.target ok)))
      else none
  let fields := List.replicate hint.stores (Field.uint 256)
  let plan ← compileAt? (some g) edge port sourceRow stepCost fields hint.sites
    pc slots fresh .initial (min budget 256)
  guard (plan.next.toNat == hint.load+1 && plan.sites.length+1 == plan.count)
  return (plan,sourceRow src (.ofNat hint.load) .MLOAD)

/-- A sum and its inverse often straddle a statically called decoder.
    Bound the total search by the same prefix length as the scalar walk.
    Respect enclosing loop boundaries, return joins and menu entries.
    The hint only schedules the existing equation check. -/
private def crossing? {src} (g : SourceInfo src) (port : Option Port) (barriers : List Port)
    (start : Nat) (op : Operation) (slots : List Arg) : Option (Edge src) := do
  guard ((op == .ADD || op == .SUB) && g.continuations.isEmpty)
  let a::b::_ := slots | none
  guard (a.binding.isSome && b.binding.isSome)
  let mut pc := start+1
  let mut prev := start
  for i in [:13] do
    let byte ← src[pc]?
    if byte == 0x56 then
      let width := pc-prev-1
      guard (width > 0 && width ≤ 3)
      let mut off := 0
      for j in [prev+1:pc] do off := off*256 + (← src[j]?).toNat
      guard (off > pc && src[off]? == some 0x5b)
      guard (!port.any (reserved off) && !barriers.any (reserved off))
      let mut dest := off+1
      for _ in [:13-i] do
        let next ← src[dest]?
        if (op == .ADD && next == 3) || (op == .SUB && next == 1) then
          let addr := UInt256.ofNat off
          if ok : g.targets.accepts addr.toNat then return ⟨pc,addr,g.target ok⟩
          else return ← none
        guard (shuffle next)
        dest := dest + 1 + pushWidth next
      return ← none
    guard (shuffle byte)
    prev := pc
    pc := pc + 1 + pushWidth byte
  none

/-- Empty field and writer lists select a bounded scalar-only prefix.
    Stop at the last actual reuse. The optional edge must be a forward
    jump to a non-reserved entry with a matching inverse operation. -/
def simplify? {src} (g : SourceInfo src) (barriers : List Port)
    (rowAt : ByteArray → UInt256 → Operation → Row) (stepCost : Nat → Nat → Nat)
    (pc : UInt256) (op : Operation) (slots : List Arg) (fresh budget : Nat) (port : Option Port) :
    Option (Plan src pc slots .initial port) := do
  let edge ← if candidate src pc.toNat op slots then some none
    else (crossing? g port barriers pc.toNat op slots).map some
  compileAt? none edge port rowAt stepCost [] [] pc slots fresh .initial (min budget 16)

/-- The same SSA analysis used for HIR proposes outgoing call frames.
    Parent edges only order candidates. No path completeness, byte
    disjointness, or absence of aliasing is inferred from these hints. -/
def callFrames (img : Graph.Image) (parents : Std.HashMap Nat (List Nat))
    (errors : Std.HashMap Nat MemoryPresentation.ErrorFrame.Frame)
    (packed : MemoryPresentation.PackedHash.Plan) : Std.HashMap Nat MemoryObjects.WordFrame := Id.run do
  let proposals := MemoryObjects.framePlan img parents (MemoryObjects.uniqueParents parents) {}
  let reserved := errors.fold (init := ({} : Std.HashSet Nat)) fun used _ frame =>
    frame.sourceWrites.foldl (fun acc w => acc.insert w.pc) used
  let mut frames := {}
  for (_,f) in proposals.frames.toList do
    let first::args := f.fields | continue
    if f.terminal || f.selector.isNone || first.width != 4 || args.any (·.width != 32) then continue
    if f.fields.any (fun w => reserved.contains w.site || packed.sites.contains w.site) then continue
    frames := frames.insert first.site f
  return frames

/-- Hints are sparse. Skip indexing an empty map, which also avoids
    evaluating the platform word size in closed kernel replays. -/
@[inline] def lookup {α : Type} (hints : Std.HashMap Nat α) (pc : Nat) : Option α :=
  if hints.isEmpty then none else hints[pc]?

theorem lookup_eq {α : Type} (hints : Std.HashMap Nat α) (pc : Nat) :
    lookup hints pc = hints[pc]? := by
  unfold lookup
  split
  · rename_i empty
    exact (Std.HashMap.getElem?_eq_none (Std.HashMap.not_mem_of_isEmpty empty)).symm
  · rfl

@[inline] private def missing {α : Type} (hints : Std.HashMap Nat α) (pc : Nat) : Bool :=
  hints.isEmpty || !hints.contains pc

theorem missing_eq {α : Type} (hints : Std.HashMap Nat α) (pc : Nat) :
    missing hints pc = !hints.contains pc := by
  unfold missing
  by_cases empty : hints.isEmpty
  · have absent := Std.HashMap.not_mem_of_isEmpty (a := pc) empty
    have no : hints.contains pc = false := by simpa using absent
    simp [no]
  · simp [empty]

/-- The low byte test rejects obvious mismatches before constructing a
    checked plan. Further writes and reads can be crossed only when the
    final load has an independent proof for its complete address. Do not
    consume the beginning of another structured memory operation. -/
private def reloadAt {src : ByteArray} (g : SourceInfo src) (start : Nat) (p : Arg) (write : Bool) :
    Option (List Nat × Nat) := do
  let mut pc := start+1
  let mut low := none
  let mut sites := [start]
  let mut stores := write.toNat
  for _ in [:20] do
    let op ← src[pc]?
    if op == 0x51 then
      guard (missing g.errors pc)
      let different := match p,low with
        | .literal addr,some b => addr.toNat % 256 != b
        | _,_ => false
      if !different then return ((pc::sites).reverse,stores)
      -- Reads before the first write still see the original image.
      -- Avoid copying the pending store list into an intermediate read.
      guard (stores == 0 && sites.length < 3)
      sites := pc::sites
    else if op == 0x52 then
      guard (stores < 3 && sites.length < 5)
      guard (missing g.frames pc && missing g.keys pc && missing g.packed.sites pc)
      stores := stores+1
      sites := pc::sites
    else
      guard ((0x5f ≤ op && op ≤ 0x9f) || op == 0x50 || (1 ≤ op && op ≤ 0x1e) ||
        op == 0x54 || op == 0x55 || op == 0x5c || op == 0x5d ||
        op == 0x30 || (0x32 ≤ op && op ≤ 0x34) || op == 0x36 || op == 0x38 || op == 0x3a ||
        op == 0x3d || (0x41 ≤ op && op ≤ 0x48) || op == 0x4a)
    let n := pushWidth op
    low := none
    if 0 < n then low := some (← src[pc+n]?).toNat
    else if op == 0x5f then low := some 0
    pc := pc+1+n
  none

/-- Reuse a read or pending store at a proven equal address. The first
    read keeps its original value and charge. An image with multiple
    writes commits the complete ordered list before resuming. -/
def reload? {src : ByteArray} (graph : SourceInfo src) (rowAt : ByteArray → UInt256 → Operation → Row)
    (stepCost : Nat → Nat → Nat) (pc : UInt256) (slots : List Arg) (fresh budget : Nat)
    (port : Option Port) (write : Bool) : Option (Plan src pc slots .initial port) := do
  let p::_ := slots | none
  let (sites,stores) ← reloadAt graph pc.toNat p write
  guard (stores == 0 || !Immutable.terminalAhead src pc.toNat (min budget 48))
  let fields := List.replicate stores (Field.uint 256)
  compileAt? none none port rowAt stepCost fields sites pc slots fresh .initial (min budget 21)

/-- Look for the next complete mapping write in the same straight-line
    prefix. This scan is only a hint. The checked walk must reach its
    two actual stores and account for every intermediate operation. -/
private def following (src : ByteArray) (keys : StorageKeys.Schedule) (start : Nat) :
    Option (List Nat) := do
  let mut pc := start
  for _ in [:32] do
    let byte ← src[pc]?
    if byte == 0x52 then
      let hint ← keys[pc]?
      let second ← hint.secondStore
      return [pc,second,hint.digest]
    guard ((0x5f ≤ byte && byte ≤ 0x9f) || byte == 0x50 ||
      byte == 0x54 || byte == 0x55 || byte == 0x5c || byte == 0x5d ||
      (1 ≤ byte && byte ≤ 0x1e) || (0x30 ≤ byte && byte ≤ 0x4a))
    pc := pc + 1 + pushWidth byte
  none

/-- Stage logical field writes and metadata writes separately. Their
    intervening reload samples the first committed image. The second
    commit likewise precedes the actual length read and the hash.
    A call frame likewise leaves its reload and call in the continuation. -/
def recognize (src : ByteArray) (proposals : MemoryPresentation.PackedHash.Plan)
    (frames : Std.HashMap Nat MemoryObjects.WordFrame) (keys : StorageKeys.Schedule)
    (rowAt : ByteArray → UInt256 → Operation → Row) (stepCost : Nat → Nat → Nat)
    (pc : UInt256) (slots : List Arg) (fresh budget : Nat) (port : Option Port) :
    Option (Plan src pc slots .initial port) := do
  if let some frame := lookup frames pc.toNat then
    let fs := Field.fixed 4 :: frame.fields.tail.map (fun _ => Field.uint 256)
    let writers := frame.fields.map (·.site)
    guard (writers.head? == some pc.toNat)
    return ← compileAt? none none port rowAt stepCost fs writers pc slots fresh .initial (min budget 512 + 1)
  if let some hint := lookup keys pc.toNat then
    let stores := pc.toNat :: hint.secondStore.toList
    let fields := stores.map fun _ => Field.uint 256
    if let some next := following src keys (hint.digest+1) then
      if let some plan := compileAt? none none port rowAt stepCost [.uint 256,.uint 256]
          (stores ++ hint.digest::next) pc slots fresh .initial (min budget 128) then return plan
    if let some plan := compileAt? none none port rowAt stepCost fields (stores ++ [hint.digest])
        pc slots fresh .initial (min budget 96) then return plan
  guard (!proposals.sites.isEmpty)
  let (packet,role) ← proposals.atSite pc.toNat
  let (fs,writers) ← match role with
    | .field => some (layout packet,packet.fields.map (·.site))
    | .header => some ([Field.uint 256,Field.uint 256],[packet.headerStore,packet.cursorStore])
    | _ => none
  guard (writers.head? == some pc.toNat && writers.length ≥ 2)
  compileAt? none none port rowAt stepCost fs writers pc slots fresh .initial (min budget 512 + 1)

end Decompiler.High.Flow.Packed
