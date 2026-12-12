import Decompiler.High.Flow.PackedRead
import Decompiler.Memory.ObjectFrames

/-!
Only the pairs of writes proposed by a packed frame are staged.
A non-scalar between writes, an unexpected writer or any failed check
rejects this optimization; the ordinary per-instruction path remains.
-/
namespace Decompiler.High.Flow.Packed
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (Suffix Image wire scalar store)
open DecompilerBase.Formal (Row Imm)
open Dispatcher (Valid)

inductive Site where
  | charge (writer : Bool) (row : Row)
  | value (row : Row)
  | sample (row : Row)

structure Plan (src : ByteArray) (pc : UInt256) (slots : List Arg) (image : Image) where
  next : UInt256
  args : List Arg
  fresh : Nat
  count : Nat
  work : Nat
  sites : List Site
  lift : ∀ {port}, Region src next args port → Suffix src pc slots image (.resume port)

private def before {src pc slots i pc' slots' i'} (site : Site) (work : Nat)
    (t : Plan src pc' slots' i')
    (wrap : ∀ {b}, Suffix src pc' slots' i' b → Suffix src pc slots i b) :
    Plan src pc slots i :=
  ⟨t.next,t.args,t.fresh,t.count+1,t.work+work,site::t.sites,fun tail => wrap (t.lift tail)⟩

private def compileAt? {src : ByteArray} (rowAt : ByteArray → UInt256 → Operation → Row)
    (stepCost : Nat → Nat) (fs : List Field) (writers : List Nat)
    (pc : UInt256) (slots : List Arg) (fresh : Nat) (i : Image) :
    Nat → Option (Plan src pc slots i)
  | 0 => none
  | fuel+1 => do
    if writers.isEmpty then
      let commit ← commit? (src := src) (pc := pc) (slots := slots) i fs
      return ⟨pc,slots,fresh,0,0,[],commit⟩
    let (op,imm) ← DecompilerBase.Formal.decode src pc.toNat
    if cap : slots.length+op.pushArity ≤ 1024+op.popArity then
      if site : Valid src pc op imm then
        let row := rowAt src pc op
        let work := stepCost slots.length
        let next := fun stack id => compileAt? (src := src) rowAt stepCost fs writers (pc+1) stack id i fuel
        let go : (o : Operation) → (arg : Imm) → Valid src pc o arg →
            slots.length+o.pushArity ≤ 1024+o.popArity → Option (Plan src pc slots i) := fun
        | .Push p,arg,checked,room => do
          let ⟨(v,w),rule⟩ ← pushInput? p arg
          let t ← compileAt? rowAt stepCost fs writers (pc+UInt256.ofNat w) (.literal v::slots) fresh i fuel
          return before (.charge false row) work t fun tail =>
            wire checked room (fun _ _ => rfl) (fun s env vs _ vals h => by
              refine ⟨v::vs,?_,paidPush p arg v w rule s pc vs h⟩
              rw [arguments_cons,vals]; rfl) tail
        | .Dup d,none,checked,room => do
          match found : slots[d.idx.val]? with
          | none => none
          | some x =>
            let t ← next (x::slots) fresh
            return before (.charge false row) work t (wire checked room (fun _ _ => rfl) (dupStep d x found))
        | .Swap d,none,checked,room => do
          match found : slots.exchange 0 (d.idx.val+1) with
          | none => none
          | some after =>
            let t ← next after fresh
            return before (.charge false row) work t (wire checked room (fun _ _ => rfl) (swapStep d found))
        | .StackMemFlow .POP,none,checked,room => do
          match hs : slots with
          | _::rest =>
            let t ← next rest fresh
            return before (.charge false row) work t (by subst slots; exact wire checked room (fun _ _ => rfl) popStep)
          | _ => none
        | .StackMemFlow .MSTORE,none,checked,room => do
          guard (writers.head? == some pc.toNat)
          match hs : slots with
          | p::v::rest =>
            let t ← compileAt? rowAt stepCost fs writers.tail (pc+1) rest fresh (.store i p v) fuel
            return before (.charge true row) work t (by subst slots; exact store p v rest checked room)
          | _ => none
        | operation,none,checked,room => do
          if let some a := Read.ofOp operation then
            if eq : a.op = operation then
              if free : Fresh fresh slots ∧ Fresh fresh i.live then
                let t ← next (.local fresh::slots) (fresh+1)
                return before (.sample row) work t
                  (sample a (eq ▸ checked) slots (by rw [eq]; exact room) fresh free.1 free.2)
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
                return before (.charge false row) work t fun tail => split ▸
                  wire (slots := args++rest) (op := o.op) (eq ▸ checked) fits o.quiet (fun s env vs _ vals paid => by
                    have inputs := constants_read fixed env
                    rw [arguments_append,inputs] at vals
                    cases kept : arguments env rest <;> simp [kept] at vals
                    subst vs
                    refine ⟨_,?_,o.source s pc xs _ ((argLength inputs).trans arity) _ paid⟩
                    rw [arguments_cons,kept]; rfl) tail
              | none =>
                if free : Fresh fresh rest ∧ Fresh fresh i.live then
                  let t ← next (.local fresh::rest) (fresh+1)
                  return before (.value row) work t fun tail =>
                    split ▸ scalar o (eq ▸ checked) args rest arity fits fresh free.1 free.2 tail
                else none
            else none
          else none
        | _,_,_,_ => none
        go op imm site cap
      else none
    else none
termination_by fuel => fuel
decreasing_by all_goals omega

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

/-- Stage logical field writes and metadata writes separately. Their
    intervening reload samples the first committed image. The second
    commit likewise precedes the actual length read and the hash.
    A call frame likewise leaves its reload and call in the continuation. -/
def recognize (src : ByteArray) (proposals : MemoryPresentation.PackedHash.Plan)
    (frames : Std.HashMap Nat MemoryObjects.WordFrame)
    (rowAt : ByteArray → UInt256 → Operation → Row) (stepCost : Nat → Nat)
    (pc : UInt256) (slots : List Arg) (fresh budget : Nat) :
    Option (Plan src pc slots .initial) := do
  if let some frame := frames[pc.toNat]? then
    let fs := Field.fixed 4 :: frame.fields.tail.map (fun _ => Field.uint 256)
    let writers := frame.fields.map (·.site)
    guard (writers.head? == some pc.toNat)
    return ← compileAt? rowAt stepCost fs writers pc slots fresh .initial (min budget 512 + 1)
  let (packet,role) ← proposals.atSite pc.toNat
  let (fs,writers) ← match role with
    | .field => some (layout packet,packet.fields.map (·.site))
    | .header => some ([Field.uint 256,Field.uint 256],[packet.headerStore,packet.cursorStore])
    | _ => none
  guard (writers.head? == some pc.toNat && writers.length ≥ 2)
  compileAt? rowAt stepCost fs writers pc slots fresh .initial (min budget 512 + 1)

end Decompiler.High.Flow.Packed
