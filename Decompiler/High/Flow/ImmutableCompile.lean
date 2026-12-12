import Decompiler.High.Flow.Immutable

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
  | .store .. | .copy .. => true

private def compileAt? {src : ByteArray} (rowAt : ByteArray → UInt256 → Operation → Row)
    (stepCost : Nat → Nat) (pc : UInt256) (slots : List Arg) (fresh : Nat) (i : Image) :
    Nat → Option (Plan src pc slots i)
  | 0 => none
  | fuel+1 => do
    let (op,imm) ← DecompilerBase.Formal.decode src pc.toNat
    if cap : slots.length+op.pushArity ≤ 1024+op.popArity then
      if site : Valid src pc op imm then
        let row := rowAt src pc op
        let work := stepCost slots.length
        let next := fun stack id image => compileAt? (src := src) rowAt stepCost (pc+1) stack id image fuel
        let go : (o : Operation) → (arg : Imm) → Valid src pc o arg →
            slots.length+o.pushArity ≤ 1024+o.popArity → Option (Plan src pc slots i) := fun
        | .Push p,arg,checked,room => do
          let ⟨(v,w),rule⟩ ← pushInput? p arg
          let t ← compileAt? rowAt stepCost (pc+UInt256.ofNat w) (.literal v::slots) fresh i fuel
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
            if let some old := forward? p i then
              let t ← next (old.value::rest) fresh i
              return charged row work false t (by subst slots; exact forwardLoad p rest checked room old t.suffix)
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
        | .System .RETURN,none,checked,room => do
          match hs : slots with
          | p::n::rest =>
            return ⟨by subst slots; exact window .returned p n rest checked room,[.terminal row],1,work⟩
          | _ => none
        | .System .REVERT,none,checked,room => do
          match hs : slots with
          | p::n::rest =>
            return ⟨by subst slots; exact window .reverted p n rest checked room,[.terminal row],1,work⟩
          | _ => none
        | operation,none,checked,room => do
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
                  return named row work t (split ▸ scalar o (eq ▸ checked) args rest arity fits fresh free.1 free.2 t.suffix)
                else none
            else none
          else none
        | _,_,_,_ => none
        go op imm site cap
      else none
    else none
termination_by fuel => fuel
decreasing_by all_goals omega

/-- Cheap lookahead, not a certificate. Never speculate across control
    flow. The checked walk independently decodes every selected site. -/
private def candidate (src : ByteArray) (start : Nat) (budget : Nat) : Bool := Id.run do
  let mut pc := start
  for _ in [:budget] do
    let some b := src[pc]? | return false
    if b == 0xf3 || b == 0xfd then return true
    unless (0x5f ≤ b && b ≤ 0x9f) || b == 0x50 || b == 0x51 || b == 0x52 ||
        b == 0x39 || b == 0x20 || (1 ≤ b && b ≤ 0x1e) do return false
    pc := pc + 1 + pushWidth b
  return false

def recognize (src : ByteArray) (rowAt : ByteArray → UInt256 → Operation → Row) (stepCost : Nat → Nat)
    (pc : UInt256) (slots : List Arg) (fresh budget : Nat) : Option (Plan src pc slots .initial) := do
  let fuel := min budget 48
  guard (candidate src pc.toNat fuel)
  compileAt? rowAt stepCost pc slots fresh .initial fuel

end Decompiler.High.Flow.Immutable
