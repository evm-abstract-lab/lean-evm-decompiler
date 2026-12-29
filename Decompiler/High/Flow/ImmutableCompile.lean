import Decompiler.High.Flow.Location
import Decompiler.High.Flow.CheckedDecode
import Decompiler.High.Flow.ErrorWindow
import Decompiler.High.Flow.Algebra
import Decompiler.High.Flow.Branch
import Decompiler.High.Flow.Candidates

namespace Decompiler.High.Flow.Immutable
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Row Imm)
open Dispatcher (Valid)

/-- Each physical instruction keeps a row. A shared immutable binding
    introduces an extra AST node but no new source PC. -/
inductive Site where
  | charge (operand delayed : Bool) (row : Row)
  | value (row : Row)
  | image
  | derived
  | terminal (row : Row)

structure Plan (src : ByteArray) (pc : UInt256) (slots : List Arg) (i : Image) where
  suffix : Suffix src pc slots i
  sites : List Site
  count : Nat
  work : Nat

private def charged {src pc slots i pc' slots' i'} (row : Row) (cost : Nat) (delayed : Bool)
    (tail : Plan src pc' slots' i') (a : Suffix src pc slots i) : Plan src pc slots i :=
  ⟨a,.charge (meterInOperand tail.suffix.body) delayed row::tail.sites,tail.count+1,cost+tail.work⟩

private def named {src pc slots i pc' slots' i'} (row : Row) (cost : Nat)
    (tail : Plan src pc' slots' i') (a : Suffix src pc slots i) : Plan src pc slots i :=
  ⟨a,.value row::tail.sites,tail.count+1,cost+tail.work⟩

private def pending : Image → Bool
  | .initial | .saved _ | .read .. => false
  | .store .. | .copy .. | .arithmetic .. => true

private structure ErrorHint (src : ByteArray) extends MemoryPresentation.ErrorFrame.Frame where
  graph : SourceInfo src

private structure OffsetPlan (src : ByteArray) (pc : UInt256) (slots : List Arg) (i : Image)
    (name : Nat) (a b : Arg) where
  suffix : PendingSum src pc slots i name a b
  sites : List Site
  count : Nat
  work : Nat

private def routed {src pc slots i pc' slots' name a b} (row : Row) (cost : Nat)
    (tail : OffsetPlan src pc' slots' i name a b) (block : PendingSum src pc slots i name a b) :
    OffsetPlan src pc slots i name a b :=
  ⟨block,.charge (meterInOperand tail.suffix.body) false row::tail.sites,tail.count+1,cost+tail.work⟩

/-- Recognize a pointer sum used once as the left input to a later
    subtraction. Wire steps do not inspect the sum. A cursor reload
    uses a literal address and cannot consume the virtual stack name. -/
private def offset? {src : ByteArray} (frame : ErrorHint src)
    (rowAt : ByteArray → UInt256 → Operation → Row) (stepCost : Nat → Nat → Nat)
    (i : Image) (n : Nat) (a b : Arg)
    (resume : (pc : UInt256) → (args : List Arg) → Nat → Option (Plan src pc args i))
    (pc : UInt256) (slots : List Arg) : Nat → Option (OffsetPlan src pc slots i (n+1) a b)
  | 0 => none
  | fuel+1 => do
    let ⟨(op,imm),rd⟩ ← fetch? src pc.toNat
    if cap : slots.length+op.pushArity ≤ 1024+op.popArity then
      if let some ⟨site⟩ := checkedSite? src pc (op := op) (imm := imm) rd then
        let row := rowAt src pc op
        let work := stepCost pc.toNat slots.length
        let next := fun dest stack => offset? frame rowAt stepCost i n a b resume dest stack fuel
        let go : (o : Operation) → (arg : Imm) → Valid src pc o arg →
            slots.length+o.pushArity ≤ 1024+o.popArity → Option (OffsetPlan src pc slots i (n+1) a b) := fun
        | .Push p,arg,checked,room => do
          let ⟨(v,w),rule⟩ ← pushInput? p arg
          let t ← next (pc+UInt256.ofNat w) (.literal v::slots)
          return routed row work t (PendingSum.wire checked room (fun _ _ => rfl) (fun s env vs _ vals h => by
            refine ⟨v::vs,?_,paidPush p arg v w rule s pc vs h⟩
            rw [arguments_cons,vals]; rfl) t.suffix)
        | .Dup d,none,checked,room => do
          match found : slots[d.idx.val]? with
          | none => none
          | some x =>
            let t ← next (pc+1) (x::slots)
            return routed row work t (PendingSum.wire checked room (fun _ _ => rfl) (dupStep d x found) t.suffix)
        | .Swap d,none,checked,room => do
          match found : slots.exchange 0 (d.idx.val+1) with
          | none => none
          | some after =>
            let t ← next (pc+1) after
            return routed row work t (PendingSum.wire checked room (fun _ _ => rfl) (swapStep d found) t.suffix)
        | .StackMemFlow .POP,none,checked,room => do
          match hs : slots with
          | _::rest =>
            let t ← next (pc+1) rest
            return routed row work t (by subst slots; exact PendingSum.wire checked room (fun _ _ => rfl) popStep t.suffix)
          | _ => none
        | .StackMemFlow .JUMP,none,checked,room => do
          match hs : slots with
          | .literal addr::rest =>
            if valid : frame.graph.targets.accepts addr.toNat then
              let t ← next addr rest
              return routed row work t (by
                subst slots
                exact PendingSum.wire checked room (fun _ _ => rfl) (jumpStep (frame.graph.target valid)) t.suffix)
            else none
          | _ => none
        | .StackMemFlow .JUMPDEST,none,checked,room => do
          let t ← next (pc+1) slots
          return routed row work t (PendingSum.wire checked room (fun _ _ => rfl) (fun _ _ vs _ vals _ => ⟨vs,vals,rfl⟩) t.suffix)
        | .StackMemFlow .MLOAD,none,checked,room => do
          guard (frame.reloadPC == pc.toNat)
          match hs : slots with
          | .literal slot::rest =>
            if ok : Fresh n (a::b::rest) ∧ Fresh n i.live then
              let view ← Errors.projection? src frame.toFrame i
              let t ← next (pc+1) (.local n::rest)
              let read := PendingSum.load slot checked (by subst slots; exact room)
                n ok.1 (by omega) ok.2 view t.suffix
              return ⟨hs ▸ read,.value row::t.sites,t.count+1,work+t.work⟩
            else none
          | _ => none
        | .StopArith .SUB,none,checked,room => do
          match hs : slots with
          | .local id::q::rest =>
            if ok : id = n+1 ∧ Fresh (n+1) (q::rest) ∧ Fresh (n+1) i.live then
              let width := UInt256.ofNat frame.encoding.width
              if frame.encoding.body == .words then
                if use : a = .literal width ∧ Fresh (n+2) rest ∧ Fresh (n+2) i.live then
                  let t ← resume (pc+1) (.local (n+2)::rest) (n+3)
                  let part : PendingSum src pc slots i (n+1) a b := by
                    subst slots
                    rw [ok.1] at room ⊢
                    rw [use.1]
                    exact PendingSum.consumeWidth width q checked (Reading.WordLayout.add_sub_assoc width)
                      room ok.2.1 ok.2.2 use.2.1 use.2.2 t.suffix
                  return ⟨part,.value row::.derived::t.sites,t.count+1,work+t.work⟩
              let t ← resume (pc+1) (.local (n+1)::rest) (n+2)
              let part : PendingSum src pc slots i (n+1) a b := by
                subst slots
                rw [ok.1] at room ⊢
                exact PendingSum.consume q checked room ok.2.1 ok.2.2 t.suffix
              return ⟨part,.value row::t.sites,t.count+1,work+t.work⟩
            else none
          | _ => none
        | _,_,_,_ => none
        go op imm site cap
      else none
    else none
termination_by fuel => fuel
decreasing_by all_goals omega

/-- STOP has no payload. The virtual writes no longer need a byte
    image in the output, but every preceding memory expansion remains
    in the ordered fee list. Keep the terminal zero checkpoint. -/
private def stop {src pc i} (slots : List Arg) (site : Valid src pc .STOP none)
    (cap : slots.length + Operation.STOP.pushArity ≤ 1024 + Operation.STOP.popArity) :
    Suffix src pc slots i where
  body := .meter [.fixed 0] (.apply "stop" [] [])
  closes := by
    intro port d s env ks vs mem r vals _ sc _
    let lo := raw {s with memory := mem} pc vs
    let low := {lo with halt := HaltKind.Success, hReturn := ByteArray.empty}
    let high := {s with halt := HaltKind.Success, hReturn := ByteArray.empty}
    let done := Expr.apply "stop" [] []
    have ready : Ready src {s with memory := mem} := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
    have run : Osaka.next lo = low := (instruction ready site (argLength vals ▸ cap)).trans rfl
    have step := lowStep ready run
    rw [instructionEvents ready site] at step
    have price := feeStep (d := d) (env := env) (ks := ks) r 0 done
    simp only [Nat.zero_le,ite_true,deduct,Nat.sub_zero,observeLive r] at price
    have enter : d.step (machine s env ks (.eval done)) =
        some (machine s env ks (.args (.prim "stop" []) [] []),[]) := liveStep r rfl
    have finish : d.step (machine s env ks (.args (.prim "stop" []) [] [])) =
        some (machine high env ks (.values []),observeExit high) :=
      nativeStep (d := d) (env := env) (ks := ks) (name := "stop") (args := [])
        (hi := high) (vals := []) (es := observeExit high) r
        (by intro _ _ _ _ _; rfl) rfl r.top
    have terminal : high.isDone = true := by
      simp [high,State.isDone,State.isHalted,State.isRunning,r.top]
    exact Open.join (show Segment reference _ (observeExit high) low from ⟨0,Steps.one step⟩)
      (scopes price (scopes (afterFee r) (scopes enter ⟨0,Steps.one finish⟩)))
      (Open.done terminal terminal)

/-- Only the stand-alone entry walk may cross an ordinary jump. A
    hinted error frame already has a checked destination index. For
    literal entry targets check the original code, including PUSH data. -/
private def jumpTarget? {src} (hint : Option (ErrorHint src)) (entry : Bool)
    (addr : UInt256) : Option (PLift (Decode.isValidJumpDest src addr.toNat = true)) :=
  match hint with
  | some frame =>
    if valid : frame.graph.targets.accepts addr.toNat then some ⟨frame.graph.target valid⟩ else none
  | none =>
    if ok : entry = true ∧ Decode.isValidJumpDest src addr.toNat = true then some ⟨ok.2⟩ else none

private def compileAt? {src : ByteArray} (entry : Bool) (error : Option (ErrorHint src))
    (rowAt : ByteArray → UInt256 → Operation → Row)
    (stepCost : Nat → Nat → Nat) (pc : UInt256) (slots : List Arg) (fresh : Nat) (i : Image) :
    Nat → Option (Plan src pc slots i)
  | 0 => none
  | fuel+1 => do
    let ⟨(op,imm),rd⟩ ← fetch? src pc.toNat
    if cap : slots.length+op.pushArity ≤ 1024+op.popArity then
      if let some ⟨site⟩ := checkedSite? src pc (op := op) (imm := imm) rd then
        let row := rowAt src pc op
        let work := stepCost pc.toNat slots.length
        let next := fun stack id image => compileAt? (src := src) entry error rowAt stepCost (pc+1) stack id image fuel
        let go : (o : Operation) → (arg : Imm) → Valid src pc o arg →
            slots.length+o.pushArity ≤ 1024+o.popArity → Option (Plan src pc slots i) := fun
        | .Push p,arg,checked,room => do
          let ⟨(v,w),rule⟩ ← pushInput? p arg
          let t ← compileAt? entry error rowAt stepCost (pc+UInt256.ofNat w) (.literal v::slots) fresh i fuel
          return charged row work false t (wire checked room (fun _ _ => rfl) (fun s env vs _ vals h => by
            refine ⟨v::vs,?_,paidPush p arg v w rule s pc vs h⟩
            rw [arguments_cons,vals]; rfl) t.suffix)
        | .Dup d,none,checked,room => do
          match found : slots[d.idx.val]? with
          | none => none
          | some x =>
            let t ← next (x::slots) fresh i
            return charged row work false t (wire checked room (fun _ _ => rfl) (dupStep d x found) t.suffix)
        | .Swap d,none,checked,room => do
          match found : slots.exchange 0 (d.idx.val+1) with
          | none => none
          | some after =>
            let t ← next after fresh i
            return charged row work false t (wire checked room (fun _ _ => rfl) (swapStep d found) t.suffix)
        | .StackMemFlow .POP,none,checked,room => do
          match hs : slots with
          | _::rest =>
            let t ← next rest fresh i
            return charged row work false t (by subst slots; exact wire checked room (fun _ _ => rfl) popStep t.suffix)
          | _ => none
        | .StackMemFlow .JUMP,none,checked,room => do
          match hs : slots with
          | .literal addr::rest =>
            let ⟨valid⟩ ← jumpTarget? error entry addr
            let t ← compileAt? entry error rowAt stepCost addr rest fresh i fuel
            return charged row work false t (by
              subst slots
              exact wire checked room (fun _ _ => rfl) (jumpStep valid) t.suffix)
          | _ => none
        | .StackMemFlow .JUMPI,none,checked,room => do
          guard entry
          match hs : slots with
          | .literal addr::.literal cond::rest =>
            if ok : cond.toNat = 0 ∨ Decode.isValidJumpDest src addr.toNat = true then
              let dest := if cond.toNat = 0 then pc+1 else addr
              let t ← compileAt? entry error rowAt stepCost dest rest fresh i fuel
              return charged row work false t (by
                subst slots
                exact wire checked room (fun _ _ => rfl) (knownIfStep ok) t.suffix)
            else none
          | _ => none
        | .StackMemFlow .JUMPDEST,none,checked,room => do
          let t ← next slots fresh i
          return charged row work false t (wire checked room (fun _ _ => rfl) (fun _ _ vs _ vals _ => ⟨vs,vals,rfl⟩) t.suffix)
        | .StackMemFlow .MSTORE,none,checked,room => do
          match hs : slots with
          | p::v::rest =>
            let t ← next rest fresh (.store i p v)
            return charged row work true t (by subst slots; exact store p v rest checked room t.suffix)
          | _ => none
        | .Env .CODECOPY,none,checked,room => do
          match hs : slots with
          | p::off::len::rest =>
            let t ← next rest fresh (.copy i p off len)
            return charged row work true t (by subst slots; exact codeCopy p off len rest checked room t.suffix)
          | _ => none
        | .StackMemFlow .MLOAD,none,checked,room => do
          match hs : slots with
          | p::rest =>
            if let some frame := error then
              if ok : Fresh fresh slots ∧ Fresh fresh i.live then
                let view ← if frame.firstPC == pc.toNat then some (Projection.raw src i)
                  else if frame.reloadPC == pc.toNat then Errors.projection? src frame.toFrame i else none
                let t ← next (.local fresh::rest) (fresh+1) (.read i p (.local fresh))
                return named row work t (by subst slots; exact load p rest checked room fresh ok.1 ok.2 t.suffix view)
              else return ← none
            if let some old := forward? p i then
              let t ← next (old.value::rest) fresh i
              return charged row work false t (by subst slots; exact forwardLoad p rest checked room old t.suffix)
            if let some view := Errors.stored? src i then
              if ok : Fresh fresh slots ∧ Fresh fresh i.live then
                let t ← next (.local fresh::rest) (fresh+1) (.read i p (.local fresh))
                return named row work t (by subst slots; exact load p rest checked room fresh ok.1 ok.2 t.suffix view)
            if pending i then
              if ok : Fresh fresh slots ∧ Fresh (fresh+1) slots then
                let t ← next (.local (fresh+1)::rest) (fresh+2) (.read (.saved fresh) p (.local (fresh+1)))
                let read : Suffix src pc slots (.saved fresh) := by
                  subst slots
                  exact load p rest checked room (fresh+1) ok.2 (by simp [Fresh,Image.live,Arg.binding]) t.suffix
                return ⟨save fresh ok.1 read,.image::.value row::t.sites,t.count+1,work+t.work⟩
              else none
            else
              if ok : Fresh fresh slots ∧ Fresh fresh i.live then
                let t ← next (.local fresh::rest) (fresh+1) (.read i p (.local fresh))
                return named row work t (by subst slots; exact load p rest checked room fresh ok.1 ok.2 t.suffix)
              else none
          | _ => none
        | .Keccak .KECCAK256,none,checked,room => do
          match hs : slots with
          | .literal p::.literal n::rest =>
            if ok : Fresh fresh rest ∧ Fresh fresh i.live then
              let t ← next (.local fresh::rest) (fresh+1) i
              let a ← hash? p n rest checked (by subst slots; exact room) fresh ok.1 ok.2 t.suffix
              return named row work t (by subst slots; exact a)
            else none
          | _ => none
        | .StopArith .STOP,none,checked,room => do
          guard entry
          return ⟨stop slots checked room,[.terminal row],1,work⟩
        | .System .RETURN,none,checked,room => do
          match hs : slots with
          | p::n::rest =>
            return ⟨by subst slots; exact window .returned p n rest checked room,[.terminal row],1,work⟩
          | _ => none
        | .System .REVERT,none,checked,room => do
          match hs : slots with
          | p::n::rest =>
            if let some frame := error then
              guard (frame.halt == pc.toNat)
              let view ← Errors.projection? src frame.toFrame i
              return ⟨by subst slots; exact window .reverted p n rest checked room view,[.terminal row],1,work⟩
            if let some view := Errors.stored? src i then
              return ⟨by subst slots; exact window .reverted p n rest checked room view,[.terminal row],1,work⟩
            return ⟨by subst slots; exact window .reverted p n rest checked room,[.terminal row],1,work⟩
          | _ => none
        | operation,none,checked,room => do
          -- A local cursor can feed consecutive address computations
          -- even with no second MLOAD. Retain those equations only for
          -- a prospective error frame and check its exact bytes later.
          if add : operation = .ADD then
            if error.isNone && Errors.startsMessage i && (constants (slots.take 2)).isNone then
              match hs : slots with
              | a::b::rest =>
                if safe : Fresh fresh slots ∧ Fresh fresh i.live then
                  let t ← next (.local fresh::rest) (fresh+1) (.arithmetic i .add a b (.local fresh))
                  return named row work t (by
                    subst slots
                    subst operation
                    exact remember .add checked a b rest room fresh safe.1 safe.2 (Nat.zero_le _) t.suffix)
              | _ => pure ()
          -- A constant selector or message word can be assembled by SHL
          -- or NOT. Fold it with the ordinary checked operator before
          -- asking the affine cursor equations about dynamic addresses.
          if let some frame := error.filter (fun _ =>
              (constants (slots.take operation.popArity)).isNone) then
            let some op := binary? operation | return ← none
            match hs : slots with
            | a::b::rest =>
              if add : operation = .ADD then
                -- Extra ABI helper calls often add zero at a store or
                -- compute each field from the previous cursor. Suppress
                -- only checked aliases and combine the proved offsets.
                let addSite : Valid src pc .ADD none := add ▸ checked
                if a == .literal 0 || b == .literal 0 then
                  if let some hit := Algebra.reuse? i .add a b then
                    let t ← next (hit.val::rest) fresh i
                    return charged row work false t (by
                      subst slots; subst operation
                      exact reuseBinary .add checked a b rest room hit.val
                        (fun h x y => hit.property h x y) t.suffix)
                let words := frame.encoding.body == .words
                let use := if words then
                    (Errors.address? src i a b frame.encoding.width).getD (.direct src i .add a b)
                  else Inputs.direct src i .add a b
                let ending := if words then use.left == .literal (UInt256.ofNat frame.encoding.width)
                  else pc.toNat < frame.reloadPC && frame.reloadPC < pc.toNat+32
                if ending then
                  if free : Fresh (fresh+1) rest then
                    let resume := fun dest stack id =>
                      compileAt? (src := src) entry error rowAt stepCost dest stack id i fuel
                    if let some t := offset? frame rowAt stepCost i fresh use.left use.right resume
                        (pc+1) (.local (fresh+1)::rest) (min fuel 32) then
                      if t.count ≤ fuel then
                        let body : Suffix src pc slots i := by
                          subst slots; subst operation
                          exact PendingSum.start checked room free use t.suffix
                        return ⟨body,.charge (meterInOperand t.suffix.body) false row::t.sites,
                          t.count+1,work+t.work⟩
                if free : Fresh fresh slots ∧ Fresh fresh i.live then
                  let t ← next (.local fresh::rest) (fresh+1) (.arithmetic i .add a b (.local fresh))
                  return named row work t (by
                    subst slots; subst operation
                    exact remember .add addSite a b rest room fresh free.1 free.2 (Nat.zero_le _) t.suffix use)
                else return ← none
              if eq : (binaryRule op).op = operation then
                if op == .sub then
                  if let some k := Errors.constant? src i op a b then
                    let t ← next (.literal k.val::rest) fresh i
                    return charged row work false t (by
                      subst slots; subst operation
                      exact constantBinary op checked a b rest room k.val k.property t.suffix)
                if free : Fresh fresh slots ∧ Fresh fresh i.live then
                  let t ← next (.local fresh::rest) (fresh+1) (.arithmetic i op a b (.local fresh))
                  return named row work t (by
                    subst slots; subst operation
                    exact remember op checked a b rest room fresh free.1 free.2 (Nat.zero_le _) t.suffix)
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
                let t ← next (.literal (o.value xs)::rest) fresh i
                let a := wire (slots := args++rest) (op := o.op) (eq ▸ checked) fits o.quiet (fun s env vs _ vals paid => by
                  have inputs := constants_read fixed env
                  rw [arguments_append,inputs] at vals
                  cases kept : arguments env rest <;> simp [kept] at vals
                  subst vs
                  refine ⟨_,?_,o.source s pc xs _ ((argLength inputs).trans arity) _ paid⟩
                  rw [arguments_cons,kept]; rfl) t.suffix
                return charged row work false t (split ▸ a)
              | none =>
                if free : Fresh fresh rest ∧ Fresh fresh i.live then
                  let t ← next (.local fresh::rest) (fresh+1) i
                  return named row work t (split ▸ scalar o (eq ▸ checked) args rest arity fits fresh free.1 free.2 (Nat.zero_le _) t.suffix)
                else none
            else none
          else none
        | _,_,_,_ => none
        go op imm site cap
      else none
    else none
termination_by fuel => fuel
decreasing_by all_goals omega

/-- Recover a closed path from the empty entry stack. There is no
    enclosing continuation whose label could be consumed. A fall-through
    JUMPDEST is rechecked and charged by the same terminal walk. -/
def closedPath? (src : ByteArray) : Option (Plan src 0 [] .initial) :=
  compileAt? false none sourceRow (fun _ height => 1 + height / 16) 0 [] 0 .initial 48

/-- A closed path that has already been evaluated by the dispatcher
    can still expose its physical charges. Check every source site and
    forward each memory load only on this exact path. -/
def transferPath? (src : ByteArray) (steps : Nat) : Option (Plan src 0 [] .initial) :=
  compileAt? true none sourceRow (fun _ height => 1 + height / 16) 0 [] 0 .initial (min steps 128)

/-- Cheap lookahead, not a certificate. Never speculate across control
    flow. The checked walk independently decodes every selected site. -/
def terminalAhead (src : ByteArray) (start : Nat) (budget : Nat) : Bool := Id.run do
  let mut pc := start
  for _ in [:budget] do
    let some b := src[pc]? | return false
    if b == 0xf3 || b == 0xfd then return true
    unless (0x5f ≤ b && b ≤ 0x9f) || b == 0x50 || b == 0x51 || b == 0x52 ||
        b == 0x39 || b == 0x20 || (1 ≤ b && b ≤ 0x1e) do return false
    pc := pc + 1 + pushWidth b
  return false

def recognize (src : ByteArray) (rowAt : ByteArray → UInt256 → Operation → Row) (stepCost : Nat → Nat → Nat)
    (pc : UInt256) (slots : List Arg) (fresh budget : Nat) : Option (Plan src pc slots .initial) := do
  let fuel := min budget 48
  guard (terminalAhead src pc.toNat fuel)
  compileAt? false none rowAt stepCost pc slots fresh .initial fuel

/-- The HIR frame identifies the first cursor read. The checked walk
    still validates the bytecode, input aliases, ordered fees and both
    windows. Any mismatch leaves ordinary recovery available. -/
def errorFrame? {src : ByteArray} (graph : SourceInfo src) (frame : MemoryPresentation.ErrorFrame.Frame)
    (rowAt : ByteArray → UInt256 → Operation → Row) (stepCost : Nat → Nat → Nat)
    (pc : UInt256) (slots : List Arg) (fresh budget : Nat) : Option (Plan src pc slots .initial) := do
  let fuel := min budget 192
  guard (frame.firstPC == pc.toNat)
  compileAt? false (some ⟨frame,graph⟩) rowAt stepCost pc slots fresh .initial fuel

end Decompiler.High.Flow.Immutable
