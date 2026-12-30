import Decompiler.High.Flow.Relative.Refine
import Decompiler.High.Flow.Relative.Packet

namespace Decompiler.High.Flow.Relative
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (wire)
open Dispatcher (Valid)
open DecompilerBase.Formal (Imm Row)
open private spend from Decompiler.High.Flow.Engine

structure Part (src : ByteArray) (pc : UInt256) (args : List Arg) (facts : Facts) (port : Option Port := none) where
  code : Code src pc args facts port
  sites : Sites

private abbrev Next (src : ByteArray) (port : Option Port) :=
  (pc : UInt256) → (args : List Arg) → (facts : Facts) → Nat → Nat → Attempt (Part src pc args facts port)

private def charge {src pc args facts port} (row : Row) (tail : Part src pc args facts port) :=
  Sites.wire (meterInOperand tail.code.body) row tail.sites

private def reject {α : Type} (pc : UInt256) (reason : String) : Attempt α :=
  throw {pc := pc.toNat,reason}

private def ordinary {src port} (g : SourceInfo src) : Next src port := fun pc args facts n budget => do
  let part ← compileAt g {} port [] pc args n budget
  return ⟨finish facts part.region,part.sites⟩

/-- At a split the ordinary closed suffix is preferable whenever it
    needs no further memory equations. Speculative work is not refunded. -/
private def arm {src port} (g : SourceInfo src) (next : Next src port) : Next src port :=
  fun pc args facts n budget => do
    match ← tried (ordinary g pc args facts n budget) with
    | .ok part => return part
    | .error failure =>
      if failure.lost.isSome then return ← next pc args facts n budget
      throw failure

private def transfer {src pc args port} (g : SourceInfo src) (i : Facts)
    (site : Valid src pc .JUMPI none) (cap : args.length ≤ 1024+2)
    (n budget : Nat) (next : Next src port) : Attempt (Part src pc args i port) := do
  match stack : args with
  | .literal addr::c::rest =>
    if legal : g.targets.accepts addr.toNat then
      let hint := guarded? i c
      let taken := hint.getD (unchanged i c)
      let yes ← (if hint.isSome then next else arm g next) addr rest taken.facts n budget
      let no ← arm g next (pc+1) rest i n (budget-yes.sites.weight)
      let code := branch (c := c) site (by rw [stack] at cap; exact cap) (g.target legal) taken yes.code no.code
      return ⟨stack ▸ code,.branch (sourceRow src pc .JUMPI) yes.sites no.sites⟩
    else reject pc "invalid address guard"
  | _ => reject pc "unknown address guard"

private def readWord {src pc args port} (g : SourceInfo src) (i : Facts)
    (site : Valid src pc .MLOAD none) (cap : args.length+1 ≤ 1024+1)
    (n budget : Nat) (safe : floor port ≤ n) (next : Next src port) : Attempt (Part src pc args i port) := do
  let row := sourceRow src pc .MLOAD
  match stack : args with
  | p::rest =>
    if let some hit := Immutable.forward? p i.image then
      let leaf := match hit.value with
        | .literal label => g.targets.accepts label.toNat
        | _ => false
      let t ← (if leaf then arm g next else next) (pc+1) (hit.value::rest) i n budget
      let code := Immutable.forwardLoad p rest site (by rw [stack] at cap;exact cap) hit t.code
      return ⟨stack ▸ code,{charge row t with grouped := t.sites.grouped}⟩
    if free : Fresh n (p::rest) ∧ Fresh n i.image.live then
      let t ← next (pc+1) (.local n::rest) (.word i p (.local n)) (n+1) budget
      let code := Immutable.loadIn (b := .resume port) p rest site (by rw [stack] at cap;exact cap)
        n free.1 free.2 safe t.code
      return ⟨stack ▸ code,.calculate row t.sites⟩
    else reject pc "address binding conflict"
  | _ => reject pc "missing read address"

private def scalar {src pc args port} (i : Facts) (o : Operator)
    (site : Valid src pc o.op none)
    (cap : args.length+o.op.pushArity ≤ 1024+o.op.popArity)
    (n budget : Nat) (safe : floor port ≤ n) (next : Next src port) : Attempt (Part src pc args i port) := do
  let input := args.take o.op.popArity
  let rest := args.drop o.op.popArity
  have split : input++rest = args := List.take_append_drop ..
  have room : (input++rest).length+o.op.pushArity ≤ 1024+o.op.popArity := split ▸ cap
  let row := sourceRow src pc o.op
  if arity : input.length = o.op.popArity then
    match fixed : constants input with
    | some xs =>
      let t ← next (pc+1) (.literal (o.value xs)::rest) i n budget
      return ⟨split ▸ wire site room o.quiet (fun s env vs _ vals paid => by
        have inputs := constants_read fixed env
        rw [arguments_append,inputs] at vals
        cases kept : arguments env rest <;> simp [kept] at vals
        subst vs
        refine ⟨_,?_,o.source s pc xs _ ((argLength inputs).trans arity) _ paid⟩
        rw [arguments_cons,kept];rfl) t.code,charge row t⟩
    | none =>
      if free : Fresh n args ∧ Fresh n i.image.live then
        if let some op := binary? o.op then
          if hit : (binaryRule op).op = o.op then
            match st : args with
            | a::b::tail =>
              let v := output op a b n
              let t ← next (pc+1) (v::tail) (.binary i op a b v) (n+1) budget
              return ⟨st ▸ binary op (hit ▸ site) a b tail (by rw [hit,← st];exact cap) n
                (st ▸ free.1) free.2 safe t.code,.calculate row t.sites⟩
            | _ => pure ()
        if hit : o.op = .ISZERO then
          match st : args with
          | a::tail =>
            let t ← next (pc+1) (.local n::tail) (.binary i .eq a (.literal 0) (.local n)) (n+1) budget
            return ⟨st ▸ zero a tail (hit ▸ site) (by rw [← hit,← st];exact cap) n
              (st ▸ free.1) free.2 safe t.code,.calculate row t.sites⟩
          | _ => pure ()
        let t ← next (pc+1) (.local n::rest) i (n+1) budget
        if tailFree : Fresh n rest then
          return ⟨split ▸ Immutable.scalar o site input rest arity room n tailFree free.2
            safe t.code,.calculate row t.sites⟩
      reject pc "scalar binding conflict"
  else reject pc "missing scalar operands"

private def operation {src pc args port} (i : Facts) (n budget : Nat) (safe : floor port ≤ n) (next : Next src port)
    (op : Operation) (site : Valid src pc op none)
    (cap : args.length+op.pushArity ≤ 1024+op.popArity) : Attempt (Part src pc args i port) := do
  let row := sourceRow src pc op
  if let some r := Read.ofOp op then
    if ok : r.op = op ∧ Fresh n args ∧ Fresh n i.image.live then
      let t ← next (pc+1) (Packed.readArg r n::args) i (n+1) budget
      return ⟨Packed.sample r (ok.1 ▸ site) args (by rw [ok.1];exact cap) n ok.2.1 ok.2.2
        safe t.code,.bind row t.sites⟩
  if let some o := operator? op then
    if ok : o.op = op then return ← scalar i o (ok ▸ site) (ok ▸ cap) n budget safe next
  if let some a := Effect.ofOp op then
    if ok : Packed.independent a = true ∧ a.op = op then
      let xs := args.take a.op.popArity
      let rest := args.drop a.op.popArity
      have split : xs++rest = args := List.take_append_drop ..
      if free : xs.length = a.op.popArity ∧ Fresh n rest ∧ Fresh n i.image.live then
        let t ← next (pc+1) (a.shape.slots n rest) i (n+1) budget
        return ⟨split ▸ Packed.effect a ok.1 (ok.2 ▸ site) xs rest free.1
          (by rw [split,ok.2];exact cap) n free.2.1 free.2.2 safe t.code,.effect a.shape row t.sites⟩
  reject pc "end of address window"

private def build {src pc args port} (stage : Bool) (g : SourceInfo src) (i : Facts) (n budget : Nat) (safe : floor port ≤ n) (next : Next src port) :
    (op : Operation) → (imm : Imm) → Valid src pc op imm →
    args.length+op.pushArity ≤ 1024+op.popArity → Attempt (Part src pc args i port)
  | .Push p,arg,site,cap => do
    let some ⟨(v,w),rule⟩ := pushInput? p arg | reject pc "invalid address PUSH"
    let t ← next (pc+UInt256.ofNat w) (.literal v::args) i n budget
    let code := wire site cap (fun _ _ => rfl) (fun s env vs _ vals h => by
      refine ⟨v::vs,?_,paidPush p arg v w rule s pc vs h⟩
      rw [arguments_cons,vals]; rfl) t.code
    return ⟨code,charge (sourceRow src pc (.Push p)) t⟩
  | .Dup d,none,site,cap => do
    match found : args[d.idx.val]? with
    | some x =>
      let t ← next (pc+1) (x::args) i n budget
      return ⟨wire site cap (fun _ _ => rfl) (dupStep d x found) t.code,charge (sourceRow src pc (.Dup d)) t⟩
    | none => reject pc "missing DUP argument"
  | .Swap d,none,site,cap => do
    match found : args.exchange 0 (d.idx.val+1) with
    | some stack =>
      let t ← next (pc+1) stack i n budget
      return ⟨wire site cap (fun _ _ => rfl) (swapStep d found) t.code,charge (sourceRow src pc (.Swap d)) t⟩
    | none => reject pc "missing SWAP argument"
  | .StackMemFlow .POP,none,site,cap => do
    match stack : args with
    | _::rest =>
      let t ← next (pc+1) rest i n budget
      return ⟨by subst args; exact wire site cap (fun _ _ => rfl) popStep t.code,charge (sourceRow src pc .POP) t⟩
    | _ => reject pc "missing POP argument"
  | .StackMemFlow .JUMPDEST,none,site,cap => do
    let t ← next (pc+1) args i n budget
    return ⟨wire site cap (fun _ _ => rfl) (fun _ _ vs _ vals _ => ⟨vs,vals,rfl⟩) t.code,
      charge (sourceRow src pc .JUMPDEST) t⟩
  | .StackMemFlow .JUMP,none,site,cap => do
    match stack : args with
    | .literal addr::rest =>
      if valid : g.targets.accepts addr.toNat then
        let t ← next addr rest i n budget
        return ⟨by subst args; exact wire site cap (fun _ _ => rfl) (jumpStep (g.target valid)) t.code,
          charge (sourceRow src pc .JUMP) t⟩
      else ordinary g pc args i n budget
    | _ => reject pc "missing address target"
  | .StackMemFlow .JUMPI,none,site,cap => transfer g i site cap n budget next
  | .StackMemFlow .MSTORE,none,site,cap => do
    match stack : args with
    | p::v::rest =>
      if stage && (p matches .literal _) && (i matches .binary _ .add ..) then
        let packet ← Packet.walk (port:=port) g pc args i.image n (budget+1) (min 64 (budget+1))
        let tail := packet.tail
        return ⟨packet.code,{tail with tree := .packed packet.ops tail.tree, count := packet.ops.length + tail.count}⟩
      let t ← next (pc+1) rest (update i p v) n budget
      return ⟨stack ▸ store p v rest site (by rw [stack] at cap;exact cap) t.code,
        .buffer (sourceRow src pc .MSTORE) t.sites⟩
    | _ => reject pc "missing store operands"
  | .StackMemFlow .MLOAD,none,site,cap => readWord g i site cap n budget safe next
  | op,none,site,cap => operation i n budget safe next op site cap
  | _,_,_,_ => reject pc "invalid immediate"

private def walk {src port} (stage : Bool) (g : SourceInfo src) (pc : UInt256) (args : List Arg) (i : Facts)
    (n budget : Nat) : Nat → Attempt (Part src pc args i port)
  | 0 => reject pc "address window exhausted"
  | fuel+1 => do
    spend pc (1 + args.length / 16 + i.image.live.length)
    let some ⟨(op,imm),site⟩ := fetchSite? src pc | reject pc "invalid address site"
    if ok : args.length+op.pushArity ≤ 1024+op.popArity ∧ 0 < budget ∧ floor port ≤ n then
      build stage g i n (budget-1) ok.2.2 (fun addr stack facts fresh left =>
        walk stage g addr stack facts fresh left fuel) op imm site ok.1
    else reject pc "address window limit"

def compile {src port} (g : SourceInfo src) (pc : UInt256) (args : List Arg) (n budget : Nat) :
    Attempt (Block src pc args port) := do
  let t ← walk (port:=none) false g pc args .empty n budget (min 256 budget)
  return ⟨forget t.code,t.sites⟩

def inMenu {src port} (g : SourceInfo src) (pc : UInt256) (args : List Arg) (n budget : Nat) :
    Attempt (Block src pc args port) := do
  let t ← walk (port:=port) true g pc args .empty n budget (min 256 budget)
  return ⟨Packed.resume t.code,t.sites⟩

end Decompiler.High.Flow.Relative
