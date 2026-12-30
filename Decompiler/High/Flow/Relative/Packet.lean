import Decompiler.High.Flow.Relative.Select
import Decompiler.High.Flow.Engine

/-!
Stage only the writes between a possible increment and a masked load.
Wiring, the three ordered full-word writes, the load and the mask keep
their physical rows. Dispatch still checks every legal candidate and
retains a bad-target branch for all nonlabels.
-/
namespace Decompiler.High.Flow.Relative.Packet
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)
open Immutable (wire Image Suffix)
open DecompilerBase.Formal (Imm Row)
open private spend visitCost from Decompiler.High.Flow.Engine

structure Prefix (src : ByteArray) (pc : UInt256) (args : List Arg) (i : Image)
    (port : Option Port) where
  code : Suffix src pc args i (.resume port)
  ops : List Packed.Site
  tail : Sites

private def before {src pc slots i pc' slots' i' port} (site : Packed.Site)
    (t : Prefix src pc' slots' i' port)
    (wrap : Suffix src pc' slots' i' (.resume port) → Suffix src pc slots i (.resume port)) :
    Prefix src pc slots i port :=
  ⟨wrap t.code,site::t.ops,t.tail⟩

private abbrev Next (src : ByteArray) (port : Option Port) :=
  (pc : UInt256) → (args : List Arg) → (i : Image) → Nat → Attempt (Prefix src pc args i port)

private def miss {α : Type} (pc : UInt256) : Attempt α :=
  throw {pc:=pc.toNat,reason:="unproved masked load"}

private def finish {src pc slots i port} (g : SourceInfo src)
    (site : Valid src pc .MLOAD none) (n budget : Nat) (safe : floor port ≤ n) :
    Attempt (Prefix src pc slots i port) := do
  match st : slots with
  | [] => miss pc
  | p::rest => do
    let some m := Digits.mask? src pc | miss pc
    let some hint := Digits.select? p i | miss pc
    let some commit := Packed.commitThen? (src:=src) (pc:=pc) (slots:=p::rest)
        i [.uint 256,.uint 256,.uint 256] | miss pc
    if ok : rest.length + 2 ≤ 1024 ∧ Fresh n rest ∧ Fresh (n+1) rest ∧
        src[(m.addr+1).toNat]? = some 0x56 ∧ 3 ≤ budget then
      spend pc (visitCost src (pc+1).toNat (rest.length+1) + visitCost src m.addr.toNat (rest.length+2))
      let tail ← compileAt {g with allowIndirect:=true} {} port [] (m.addr+1)
        (.choices (n+1) hint.values::rest) (n+2) (budget-3)
      let code := Digits.readMasked site m hint rest n ok.1 ok.2.1 ok.2.2.1 safe tail.region
      let band := Sites.calculate (sourceRow src m.addr .AND) tail.sites
      let mask := Sites.wire true (sourceRow src (pc+1) (.Push m.step.op)) band
      return ⟨st ▸ commit code,[],.calculate (sourceRow src pc .MLOAD) mask⟩
    else miss pc

private def add {src pc args i port} (site : Valid src pc .ADD none)
    (cap : args.length+1 ≤ 1024+2) (n : Nat) (safe : floor port ≤ n)
    (next : Next src port) : Attempt (Prefix src pc args i port) := do
  match stack : args with
  | a::b::rest =>
    if let some known := Algebra.reuse? i .add a b then
      let t ← next (pc+1) (known.val::rest) i n
      return before (.charge false (sourceRow src pc .ADD) none) t (by
        subst args
        exact Immutable.reuseBinary .add site a b rest cap known.val (fun h x y => known.property h x y))
    if ok : Fresh n rest ∧ Fresh n i.live then
      let t ← next (pc+1) (.local n::rest) i (n+1)
      return before (.value (sourceRow src pc .ADD)) t (by
        subst args
        exact Immutable.scalar (binaryRule .add) site [a,b] rest rfl cap n ok.1 ok.2 safe)
    else miss pc
  | _ => miss pc

private def step {src pc args port} (g : SourceInfo src) (i : Image) (n budget : Nat)
    (safe : floor port ≤ n) (next : Next src port) :
    (op : Operation) → (imm : Imm) → Valid src pc op imm →
    args.length+op.pushArity ≤ 1024+op.popArity → Attempt (Prefix src pc args i port)
  | .Push p,arg,site,cap => do
    let some ⟨(v,w),rule⟩ := pushInput? p arg | miss pc
    let t ← next (pc+UInt256.ofNat w) (.literal v::args) i n
    return before (.charge false (sourceRow src pc (.Push p)) none) t <|
      wire site cap (fun _ _ => rfl) (fun s env vs _ vals h => by
        refine ⟨v::vs,?_,paidPush p arg v w rule s pc vs h⟩
        rw [arguments_cons,vals]; rfl)
  | .Dup d,none,site,cap => do
    match found : args[d.idx.val]? with
    | some x =>
      let t ← next (pc+1) (x::args) i n
      return before (.charge false (sourceRow src pc (.Dup d)) none) t
        (wire site cap (fun _ _ => rfl) (dupStep d x found))
    | none => miss pc
  | .Swap d,none,site,cap => do
    match found : args.exchange 0 (d.idx.val+1) with
    | some stack =>
      let t ← next (pc+1) stack i n
      return before (.charge false (sourceRow src pc (.Swap d)) none) t
        (wire site cap (fun _ _ => rfl) (swapStep d found))
    | none => miss pc
  | .StackMemFlow .POP,none,site,cap => do
    match stack : args with
    | _::rest =>
      let t ← next (pc+1) rest i n
      return before (.charge false (sourceRow src pc .POP) none) t (by
        subst args; exact wire site cap (fun _ _ => rfl) popStep)
    | _ => miss pc
  | .StackMemFlow .JUMPDEST,none,site,cap => do
    let t ← next (pc+1) args i n
    return before (.charge false (sourceRow src pc .JUMPDEST) none) t <|
      wire site cap (fun _ _ => rfl) (fun _ _ vs _ vals _ => ⟨vs,vals,rfl⟩)
  | .StackMemFlow .JUMP,none,site,cap => do
    match stack : args with
    | .literal addr::rest =>
      if valid : g.targets.accepts addr.toNat then
        let t ← next addr rest i n
        return before (.charge false (sourceRow src pc .JUMP) none) t (by
          subst args; exact wire site cap (fun _ _ => rfl) (jumpStep (g.target valid)))
      else miss pc
    | _ => miss pc
  | .StackMemFlow .MSTORE,none,site,cap => do
    match stack : args with
    | p::v::rest =>
      let t ← next (pc+1) rest (.store i p v) n
      return before (.charge true (sourceRow src pc .MSTORE) none) t (by
        subst args; exact Immutable.store p v rest site cap)
    | _ => miss pc
  | .StackMemFlow .MLOAD,none,site,_ => finish g site n budget safe
  | .StopArith .ADD,none,site,cap => add site cap n safe next
  | _,_,_,_ => miss pc

def walk {src port} (g : SourceInfo src) (pc : UInt256) (args : List Arg)
    (i : Image) (n budget : Nat) : Nat → Attempt (Prefix src pc args i port)
  | 0 => miss pc
  | fuel+1 => do
    spend pc (visitCost src pc.toNat args.length)
    let some ⟨(op,imm),site⟩ := fetchSite? src pc | miss pc
    if ok : args.length+op.pushArity ≤ 1024+op.popArity ∧ floor port ≤ n ∧ 0 < budget then
      step g i n budget ok.2.1 (fun q stack facts id => walk g q stack facts id (budget-1) fuel)
        op imm site ok.1
    else miss pc

end Decompiler.High.Flow.Relative.Packet
