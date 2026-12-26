import Decompiler.High.Flow.Stack
import Decompiler.Graph

/-!
Keep one name for a wide operand used repeatedly in arithmetic. The
scanner is only a size estimate. Its result cannot supply a value to the
compiler: the binding uses the actual checked immediate on the stack.
-/
namespace Decompiler.High.Flow.WordNames
open EvmSemantics EvmLang EvmLang.High DecompilerBase.Structured

/-- Count uses of the same producer, not equal hexadecimal spellings.
    DUP and SWAP retain the original name in the physical SSA. -/
def analyze (img : Graph.Image) : Std.HashSet Nat := Id.run do
  let mut selected : Std.HashSet Nat := {}
  for block in img.blocks do
    if block.lines.size < 6 then continue
    if !block.lines.any (fun line => 0x70 ≤ line.instruction.opcode && line.instruction.opcode ≤ 0x7f) then
      continue
    let mut uses : Std.HashMap Nat Nat := {}
    for line in block.lines do
      let op := line.instruction.opcode
      if 0x70 ≤ op && op ≤ 0x7f then uses := uses.insert line.pc 0
      if !(1 ≤ op && op ≤ 9) then continue
      for arg in line.inputs do
        let .word pc := arg | continue
        let some count := uses[pc]? | continue
        if count == 2 then selected := selected.insert pc
        if count ≤ 2 then uses := uses.insert pc (count+1)
  return selected

/-- Introduce a local after the actual PUSH has paid. Its value is
    identical to the immediate even if the preceding environment contains
    an unrelated name. The entire remaining stack must stay in scope. -/
def name {src pc port} (v : UInt256) (rest : List Arg) (n : Nat)
    (fresh : Fresh n rest) (safe : floor port ≤ n)
    (tail : Region src pc (.local n::rest) port) : Region src pc (.literal v::rest) port where
  body := .bind false [some n] (.literal (.uint v)) tail.body
  closes := by
    intro d s env ks vs r vals sc inside
    rw [arguments_cons] at vals
    cases remaining : arguments env rest with
    | none => simp [Arg.word,remaining] at vals
    | some ws =>
      have eq : v::ws = vs := by simpa [Arg.word,remaining] using vals
      subst vs
      let k := Kont.bind [some n] tail.body
      have first : d.step (machine s env ks (.eval (.bind false [some n] (.literal (.uint v)) tail.body))) =
          some (machine s env (k::ks) (.eval (.literal (.uint v))),[]) := liveStep r rfl
      have read := arg_eval (d := d) (ks := k::ks) r
        (show Arg.word env (.literal v) = some v from rfl)
      have bind : d.step (machine s env (k::ks) (.values [.uint v])) =
          some (machine s ((n,.uint v)::env) (.pop 1::ks) (.eval tail.body),[]) := liveStep r rfl
      have live := (r.raw pc (v::ws)).live
      exact Open.before live first (Open.before live read (Open.before live bind
        (tail.closes d s _ _ _ r (pushLocal fresh remaining) sc (sc.push _ inside safe))))

end Decompiler.High.Flow.WordNames
