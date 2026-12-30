import Decompiler.High

/-!
Check a supplied short document with branches in the Lean kernel.
Native region discovery consults hash tables whose bucket indices
depend on the platform word size. This optional replay constructs a
candidate from checked local edges. An optional list of loop headers
and exits proposes interfaces. The proof uses the same instruction
lemmas, structured optimizer and publication checks.
Neither the producer nor the CLI relies on this extra proof search.
-/

namespace Decompiler.High.Flow.Explicit
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Imm)
open Dispatcher (Valid)
open private Decompiler.High.Layouts.aborts from Decompiler.High.Layouts
open private Decompiler.High.Flow.scalar? Decompiler.High.Flow.primitive? Decompiler.High.Flow.intrins?
  Decompiler.High.Flow.atPort Decompiler.High.Flow.capture Decompiler.High.Flow.boundedStep
  Decompiler.High.Flow.write? Decompiler.High.Flow.spend Decompiler.High.Flow.reject
  from Decompiler.High.Flow.Engine
open private Decompiler.High.Flow.Predicate.Comparison Decompiler.High.Flow.Predicate.Comparison.eq
  Decompiler.High.Flow.Predicate.Comparison.lt Decompiler.High.Flow.Predicate.Comparison.gt
  Decompiler.High.Flow.Predicate.Comparison.op
  Decompiler.High.Flow.Predicate.Suffix Decompiler.High.Flow.Predicate.Suffix.branch
  Decompiler.High.Flow.Predicate.Suffix.invert Decompiler.High.Flow.Predicate.Suffix.keeps
  Decompiler.High.Flow.Predicate.Difference
  Decompiler.High.Flow.Predicate.Difference.xor Decompiler.High.Flow.Predicate.Difference.sub
  Decompiler.High.Flow.Predicate.Difference.op Decompiler.High.Flow.Predicate.different
  Decompiler.High.Flow.Predicate.binary Decompiler.High.Flow.Predicate.zero from Decompiler.High.Flow.Predicate

/-- Recognize a literal jump following the predicate at `pc`. Consult
    the reference decoder, so a 0x5b inside PUSH data is never a label. -/
private def edge? (src : ByteArray) (pc : UInt256) : Option (ZeroBranch.Site src pc) := do
  let ⟨(.Push op,some (addr,width)),site⟩ ← fetchSite? src (pc+1) | none
  if ok : op.width.val ≠ 0 ∧
      Valid src (pc+1+UInt256.ofNat (width+1)) .JUMPI none ∧
      Decode.isValidJumpDest src addr.toNat = true then
    return ⟨op,addr,width,ok.1,site,ok.2.1,ok.2.2⟩
  else none

private def suffix? (src : ByteArray) (pc : UInt256) :
    Option (Decompiler.High.Flow.Predicate.Suffix src pc) := do
  if inverse : Valid src (pc+1) .ISZERO none then
    return Decompiler.High.Flow.Predicate.Suffix.invert inverse
      (Decompiler.High.Flow.Predicate.Suffix.branch (← edge? src (pc+1)))
  else return Decompiler.High.Flow.Predicate.Suffix.branch (← edge? src pc)

private def difference? : Operation → Option Decompiler.High.Flow.Predicate.Difference
  | .XOR => some Decompiler.High.Flow.Predicate.Difference.xor
  | .SUB => some Decompiler.High.Flow.Predicate.Difference.sub
  | _ => none

private def predicate? (src : ByteArray) (pc : UInt256) (op : Operation) (slots : List Arg) :
    Option (Decision src pc slots) := do
  if op == .JUMPI then
    match h : slots with
    | .literal addr::c::rest =>
      if ok : Valid src pc .JUMPI none ∧ rest.length ≤ 1024 ∧
          Decode.isValidJumpDest src addr.toNat = true then
        return h ▸ Predicate.word ok.1 (by simp; exact ok.2.1) ok.2.2
      else none
    | _ => none
  if op == .ISZERO then
    let tail ← suffix? src pc
    match h : slots with
    | a::rest =>
      if ok : Valid src pc .ISZERO none ∧
          rest.length + 2 + (Decompiler.High.Flow.Predicate.Suffix.keeps tail).toNat ≤ 1024 then
        return h ▸ Decompiler.High.Flow.Predicate.zero tail a rest ok.1 ok.2
      else none
    | _ => none
  -- A directly consumed difference is a test for inequality. Retain
  -- the reference decoder for both the immediate and its destination.
  if let some kind := difference? op then
    match h : slots with
    | a::b::rest =>
      guard (a != b && (a.binding.isSome || b.binding.isSome))
      let jump ← edge? src pc
      if ok : Valid src pc (Decompiler.High.Flow.Predicate.Difference.op kind) none ∧
          rest.length+2 ≤ 1024 then
        return h ▸ Decompiler.High.Flow.Predicate.different jump kind a b rest ok.1 ok.2
      else none
    | _ => none
  let cmp ← match op with
    | .EQ => some Decompiler.High.Flow.Predicate.Comparison.eq
    | .LT => some Decompiler.High.Flow.Predicate.Comparison.lt
    | .GT => some Decompiler.High.Flow.Predicate.Comparison.gt
    | _ => none
  let tail ← suffix? src pc
  match h : slots with
  | a::b::rest =>
    if ok : Valid src pc (Decompiler.High.Flow.Predicate.Comparison.op cmp) none ∧
        rest.length + 2 + (Decompiler.High.Flow.Predicate.Suffix.keeps tail).toNat ≤ 1024 then
      return h ▸ Decompiler.High.Flow.Predicate.binary tail cmp a b rest ok.1 ok.2
    else none
  | _ => none

/-- Either terminal orientation is checked by the ordinary decision
    lemmas. Use the same classification as the ABI reader to choose a
    spelling. Both branches must have a complete region proof. -/
private def fork {src pc slots} (test : Decision src pc slots)
    (yes : Block src test.addr test.yesArgs) (no : Block src (test.jumpPC+1) test.noArgs) :
    Block src pc slots :=
  let jump := sourceRow src test.jumpPC .JUMPI
  let y := Decompiler.High.Layouts.aborts yes.region.body
  let n := Decompiler.High.Layouts.aborts no.region.body
  if y && !n then
    ⟨test.guardIf false yes.region no.region,
      .shared (.branch jump yes.sites .returnedWords test.leading) no.sites⟩
  else if n && !y then
    ⟨test.guardIf true yes.region no.region,
      .shared (.branch jump .returnedWords no.sites test.leading) yes.sites⟩
  else ⟨test.split yes.region no.region,.branch jump yes.sites no.sites test.leading⟩

/-- Search only along the immediate stack permutation on each arm.
    This computation proposes a join. It is never evidence that either
    arm actually reaches it. The region builders check both paths. -/
private def swaps (src : ByteArray) (atPC : Nat) (width : Nat) : Nat → Nat × Nat
  | 0 => (atPC,width)
  | fuel+1 =>
    let n := (src[atPC]?.getD 0).toNat
    if 0x90 ≤ n && n ≤ 0x9f then swaps src (atPC+1) (max width (n-0x90+2)) fuel
    else (atPC,width)

private def merge? {src pc slots} (d : Decision src pc slots) : Option (Nat × Nat) := do
  let (p,a) := swaps src (d.jumpPC.toNat+1) 0 16
  let some ⟨(.Push _,some (addr,w)),_⟩ := fetch? src p | none
  guard (src[p+1+w]? == some 0x56)
  let (q,b) := swaps src (d.addr.toNat+1) 0 16
  guard (q == addr.toNat && max a b > 0 && src[q]? == some 0x5b)
  return (q,max a b)

private abbrev Again (src : ByteArray) :=
  (port : Option Port) → (pc : UInt256) → (slots : List Arg) → Nat → Attempt (Block src pc slots port)

private def joined {src pc slots} (test : Decision src pc slots) (fresh target width : Nat)
    (again : Again src) : Attempt (Block src pc slots) := do
  let kept := test.yesArgs.length - width
  let saved := Decompiler.High.Flow.capture (BranchFacts.merge test.yesArgs test.noArgs) kept fresh
  if below : saved.limit ≤ fresh then
    -- The two arms can disagree on all permuted operands. No literal
    -- label or numerical bound is needed to pass those words.
    let plan := Loops.layoutAt (IR.Targets.compile src) (UInt256.ofNat target)
      (List.replicate width (.local 0)) fresh saved
    let h := plan.1
    let p := plan.2
    let entry : Port := {h with exit := none, routes := [], index := {}}
    let n := fresh+p.names.length
    let yes ← again (some entry) test.addr test.yesArgs n
    let no ← again (some entry) (test.jumpPC+1) test.noArgs n
    let resume := Loops.slotNames p.names h.fixed ++ h.saved.args
    let tail ← again none h.pc resume n
    let first := test.split yes.region no.region
    let step := Sites.branch (sourceRow src test.jumpPC .JUMPI) yes.sites no.sites test.leading
    return ⟨Loops.join p (Nat.zero_le _) below first tail.region,.shared step tail.sites⟩
  else Decompiler.High.Flow.reject pc "unavailable saved suffix"

private def arrived (src : ByteArray) (pc : UInt256) (slots : List Arg) :
    (port : Option Port) → Attempt (Option (Block src pc slots port))
  | none => pure none
  | some h => Decompiler.High.Flow.atPort src pc slots h

/-- A single changing word above the saved stack suffix. Both layouts
    use an unrestricted word. Asking the target index to classify the
    initial literal would force a platform-dependent hash computation.
    Every arriving vector still has to match the actual port. -/
private def iterate {src pc slots} (site : Valid src pc .JUMPDEST none)
    (target fresh : Nat) (again : Again src) : Attempt (Block src pc slots) := do
  let saved := Decompiler.High.Flow.capture slots (slots.length - 1) fresh
  let init := slots.take 1
  let targets := IR.Targets.compile src
  let chosen := Loops.layoutAt targets (.ofNat target) [.local 0] fresh saved
  let out := chosen.1
  let after : Port := {out with exit := none, routes := [], index := {}}
  let start := fresh + chosen.2.names.length
  let entry := Loops.layoutAt targets pc [.local 0] start saved
  let h := entry.1
  let p := entry.2
  if ok : slots = init ++ saved.args ∧ Loops.fitsLayout h.fixed init = true ∧
      h.fixed.length + saved.args.length ≤ 1024 ∧
      floor (some (h.inLoop (some after))) ≤ start ∧ saved.limit ≤ fresh then
    let args := Loops.slotNames p.names h.fixed ++ saved.args
    let inner ← again (some (h.inLoop (some after))) (pc+1) args (start+2*p.names.length)
    unless inner.sites.returns && inner.sites.breaks do
      Decompiler.High.Flow.reject pc "no returning loop edge"
    let body := Loops.wrap p site ok.2.2.1 ok.2.2.2.1 init ok.2.1 inner.region
    let resume := Loops.slotNames chosen.2.names out.fixed ++ saved.args
    let tail ← again none out.pc resume start
    let done := Loops.join chosen.2 (Nat.zero_le _) ok.2.2.2.2 body tail.region
    let step := Sites.loop p.names.isEmpty (sourceRow src pc .JUMPDEST) inner.sites
    return ⟨by rw [ok.1]; exact done, .shared step tail.sites⟩
  else Decompiler.High.Flow.reject pc "invalid loop interface"

private def splitAt {src pc slots} (test : Decision src pc slots) (fresh : Nat)
    (again : Again src) : (port : Option Port) → Attempt (Block src pc slots port)
  | some h => do
    unless h.exit.isSome do Decompiler.High.Flow.reject pc "nested decision before a join"
    let yes ← again (some h) test.addr test.yesArgs fresh
    let no ← again (some h) (test.jumpPC+1) test.noArgs fresh
    let row := sourceRow src test.jumpPC .JUMPI
    return ⟨test.split yes.region no.region,.branch row yes.sites no.sites test.leading⟩
  | none => do
    if let some (target,width) := merge? test then
      if let .ok out ← tried (joined test fresh target width again) then return out
    let yes ← again none test.addr test.yesArgs fresh
    let no ← again none (test.jumpPC+1) test.noArgs fresh
    return fork test yes no

/-- Per-path fuel bounds descent. The shared work counter also limits
    revisits to a common suffix reached from several forward branches.
    Use structural recursion on the predecessor so closed inputs can
    reduce in the kernel without unfolding a well-founded fixpoint.
    Unsupported shapes and exhausted budgets yield no certificate. -/
def buildUsing (headers : List (Nat × Nat)) (port : Option Port) (src : ByteArray) (pc : UInt256) (slots : List Arg) (fresh : Nat) :
    Nat → Attempt (Block src pc slots port)
  | 0 => throw {pc := pc.toNat,reason := "no remaining steps"}
  | fuel+1 => do
    Decompiler.High.Flow.spend pc 1
    if let some result ← arrived src pc slots port then return result
    let some ⟨(op,imm),rd⟩ := fetch? src pc.toNat | Decompiler.High.Flow.reject pc "end"
    let some ⟨checked⟩ := checkedSite? src pc (op := op) (imm := imm) rd | Decompiler.High.Flow.reject pc "fetch"
    if cap : slots.length+op.pushArity ≤ 1024+op.popArity ∧ floor port ≤ fresh then
      let row := sourceRow src pc op
      if let some test := predicate? src pc op slots then
        unless test.jumpPC.toNat < test.addr.toNat do
          Decompiler.High.Flow.reject pc "backedge"
        if (difference? op).isSome then
          -- This decision also consumes the target PUSH and JUMPI.
          let more+2 := fuel | Decompiler.High.Flow.reject pc "no remaining steps"
          Decompiler.High.Flow.spend pc 2
          return ← splitAt test fresh (fun h p xs n => buildUsing headers h src p xs n more) port
        return ← splitAt test fresh (fun h p xs n => buildUsing headers h src p xs n fuel) port
      -- A forward check can encounter the same ABI head, field, or
      -- indexed element as the ordinary producer. Charge the work of
      -- every fused instruction. The lift proves its actual byte offset.
      if loadCandidate op then
        if let some plan := Calldata.recognize src pc op slots fresh then
          for _ in plan.arithmetic do Decompiler.High.Flow.spend pc 1
          let t ← buildUsing headers port src (plan.atLoad+1) (.local fresh::plan.rest) (fresh+1) fuel
          let sites := Sites.bind (sourceRow src plan.atLoad .CALLDATALOAD) t.sites
          return ⟨plan.lift cap.2 t.region,plan.arithmetic.foldr (Sites.wire true) sites⟩
      let next := fun a n => buildUsing headers port src (pc+1) a n fuel
      have safe := cap.2
      let run : (o : Operation) → (arg : Imm) → Valid src pc o arg →
          slots.length+o.pushArity ≤ 1024+o.popArity → Attempt (Block src pc slots port) := fun
        | .StopArith .STOP,none,site,space =>
          pure ⟨halt .stop slots site space,.terminal row⟩
        | .System .INVALID,none,site,space => pure ⟨halt .invalid slots site space,.terminal row⟩
        | .Push p,arg,site,space => do
          let some ⟨(v,w),rule⟩ := pushInput? p arg | Decompiler.High.Flow.reject pc "push"
          let t ← buildUsing headers port src (pc+UInt256.ofNat w) (.literal v::slots) fresh fuel
          return ⟨push p arg site space v w rule t.region,.wire (meterInOperand t.region.body) row t.sites⟩
        | .StackMemFlow .JUMP,none,site,space => do
          match hs : slots with
          | .literal addr::rest =>
            if valid : Decode.isValidJumpDest src addr.toNat = true then
              let t ← if addr.toNat > pc.toNat then
                  buildUsing headers port src addr rest fresh fuel
                else do
                  -- Close only an actual, checked backedge. Never
                  -- recursively expand the header a second time.
                  Decompiler.High.Flow.spend pc 1
                  unless port.any (fun h => h.exit.isSome && h.pc == addr) do
                    Decompiler.High.Flow.reject pc "backedge"
                  let some edge ← arrived src addr rest port
                    | Decompiler.High.Flow.reject pc "loop operands"
                  pure edge
              return ⟨by subst slots; exact jump site space valid t.region,
                .wire (meterInOperand t.region.body) row t.sites⟩
            else Decompiler.High.Flow.reject pc "invalid jump"
          | _ => Decompiler.High.Flow.reject pc "dynamic jump"
        | .StackMemFlow .JUMPDEST,none,site,space => do
          if absent : port = none then
            if let some target := headers.lookup pc.toNat then
              let block ← iterate (slots := slots) site target fresh
                (fun h p xs n => buildUsing headers h src p xs n fuel)
              return absent.symm ▸ block
          let t ← next slots fresh
          return ⟨destination site space t.region,.wire (meterInOperand t.region.body) row t.sites⟩
        | .StackMemFlow .POP,none,site,space => do
          match hs : slots with
          | [] => Decompiler.High.Flow.reject pc "depth"
          | _::rest =>
            let t ← next rest fresh
            return ⟨by subst slots; exact pop site space t.region,.wire (meterInOperand t.region.body) row t.sites⟩
        | .Dup d,none,site,space => do
          match found : slots[d.idx.val]? with
          | none => Decompiler.High.Flow.reject pc "depth"
          | some a =>
            let t ← next (a::slots) fresh
            return ⟨dup d a found site space t.region,.wire (meterInOperand t.region.body) row t.sites⟩
        | .Swap d,none,site,space => do
          match found : slots.exchange 0 (d.idx.val+1) with
          | none => Decompiler.High.Flow.reject pc "depth"
          | some xs =>
            let t ← next xs fresh
            return ⟨swap d found site space t.region,.wire (meterInOperand t.region.body) row t.sites⟩
        | .System .RETURN,none,site,space => do
          match h : slots with
          | p::n::rest =>
            if zero : n = .literal 0 then
              return ⟨by subst slots; subst n; exact emptyWindow .returned p rest site space,.terminal row⟩
            return ⟨by subst slots; exact window .returned p n rest site space,.terminal row⟩
          | _ => Decompiler.High.Flow.reject pc "return"
        | .System .REVERT,none,site,space => do
          match h : slots with
          | p::n::rest =>
            if zero : n = .literal 0 then
              return ⟨by subst slots; subst n; exact emptyWindow .reverted p rest site space,.terminal row⟩
            return ⟨by subst slots; exact window .reverted p n rest site space,.terminal row⟩
          | _ => Decompiler.High.Flow.reject pc "revert"
        | .StackMemFlow .MLOAD,none,site,_ => do
          match hs : slots with
          | atPos::rest =>
            if good : rest.length+1 ≤ 1024 ∧ Fresh fresh rest then
              let t ← next (.local fresh::rest) (fresh+1)
              return ⟨by subst slots; exact Bytes.readWord atPos rest site good.1 fresh good.2 safe t.region,
                .calculate row t.sites⟩
            else Decompiler.High.Flow.reject pc "load binding"
          | [] => Decompiler.High.Flow.reject pc "load depth"
        | .StackMemFlow .MSTORE,none,site,_ => Decompiler.High.Flow.write? false site fresh (fuel+1) next
        | o,none,site,space => do
          -- A transfer may be part of the failure arm of a guard.
          -- Reuse the full two-range MCOPY proof and the distinct
          -- source rules for other copies, including zero-length ones.
          if o ∈ [Operation.MCOPY,.CALLDATACOPY,.CODECOPY,.RETURNDATACOPY,.EXTCODECOPY] then
            if slots.length < o.popArity then Decompiler.High.Flow.reject pc "copy depth"
            let tail ← next (slots.drop o.popArity) fresh
            let some region := Transfers.compile? o site space tail.region
              | Decompiler.High.Flow.reject pc "copy"
            return ⟨region,.buffer row tail.sites⟩
          -- A guard may restrict the operand to the mask's range. A
          -- redundant mask still has its own checkpoint and source row.
          if mask : o = .AND then
            if let some step := Bounds.mask? slots (mask ▸ site) fresh safe then
              return ← Decompiler.High.Flow.boundedStep row fresh next step
          -- A difference followed by ISZERO forms an equality. The
          -- second operation consumes its own work, fuel and price.
          if (difference? o).isSome then
            if let some bit := Predicate.bitPlan? slots site fresh safe then
              let more+1 := fuel | Decompiler.High.Flow.reject pc "no remaining steps"
              Decompiler.High.Flow.spend pc 1
              let t ← buildUsing headers port src (pc+1+1) bit.args (fresh+1) more
              return ⟨bit.lift t.region,.decoded [row] (sourceRow src (pc+1) .ISZERO) t.sites⟩
          if let some f := operator? o then
            if eq : f.op = o then
              return ← Decompiler.High.Flow.scalar? f (eq ▸ site) fresh safe (eq ▸ space) next
          let some ⟨_,rule⟩ := Decompiler.High.Flow.intrins? o | Decompiler.High.Flow.reject pc "native"
          if eq : rule.op = o then
            Decompiler.High.Flow.primitive? rule (eq ▸ site) fresh safe (eq ▸ space) next
          else Decompiler.High.Flow.reject pc "mismatch"
        | _,_,_,_ => Decompiler.High.Flow.reject pc "unsupported"
      run op imm checked cap.1
    else Decompiler.High.Flow.reject pc "capacity"
termination_by structural fuel => fuel

/-- Preserve the forward-only search when the caller has no loop hints. -/
def build := buildUsing []

end Decompiler.High.Flow.Explicit

namespace Decompiler.High.KernelReplay
open DecompilerBase.Structured EvmLang EvmLang.High
open private Decompiler.High.structured from Decompiler.High

private def evidence? (headers : List (Nat × Nat)) (src : ByteArray) : Option Evidence := do
  -- At most one visit per byte on a path. Allow a constant amount of
  -- duplication across paths without building an unbounded decision tree.
  let .ok block _ := Flow.Explicit.buildUsing headers none src 0 [] 0 (src.size + 1) (4 * src.size + 1)
    | none
  return (Decompiler.High.structured block).evidence

/-- Hints are untrusted byte offsets. They can only change the search.
    A successful result still has a proof from the actual source. -/
def guided (headers : List (Nat × Nat)) (p : Reading.Profile) : Producer := fun src =>
  match evidence? headers src with
  | some e => .ok (Entry.attach p e)
  | none => .error ⟨none,none,"unsupported explicit branch"⟩

/-- Match the full canonical publication, including every resource
    annotation and the exact byte spelling of the supplied document. -/
def checkUsing (headers : List (Nat × Nat)) (p : Reading.Profile) (src : ByteArray) (text : String) : Bool :=
  match Publication.text true (guided headers p) src with
  | .ok s => decide (s = text)
  | .error _ => false

theorem guided_sound {headers p src text} (hit : checkUsing headers p src text = true) : FinalTextCorrect src text := by
  unfold checkUsing at hit
  rw [Publication.text_eq] at hit
  cases h : Publication.output (guided headers p) src with
  | error err => simp [h,Except.map] at hit
  | ok out =>
    have eq : out.text = text := by simpa [h,Except.map] using hit
    rw [← eq]
    exact (actual_output_sound (guided headers p) (Publication.output (guided headers p))
      (Publication.output_eq (guided headers p)) h).1

private def producer := guided []

def check := checkUsing []

theorem sound {p src text} (hit : check p src text = true) : FinalTextCorrect src text :=
  guided_sound hit

end Decompiler.High.KernelReplay
