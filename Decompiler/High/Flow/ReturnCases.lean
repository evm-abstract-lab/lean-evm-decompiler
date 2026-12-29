import Decompiler.High.Flow.Indirect

/-!
Several caller layouts can enter the same physical return instruction.
They may disagree about which of the saved words are return labels.
The common expression tests a union of labels. For each layout every
possible value must have a checked successor with the exact emitted body.
The last comparison is redundant once membership has been established.
Unknown and invalid words still use the ordinary indirect transfer rules.
-/
namespace Decompiler.High.Flow.ReturnCases
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

structure Arm (src : ByteArray) (rest : List Arg) (port : Port) (allowed : List Nat) where
  addr : UInt256
  tag : UInt256
  text : Expr
  valid : Decode.isValidJumpDest src addr.toNat = true
  checked : addr.toNat ∈ allowed → Closes src addr rest (some port) text

private def choose {src rest h labels} (a : Arg) :
    List (Arm src rest h labels) → Expr
  | [] => .apply "evm.bad_jump" [] []
  | arm::tail =>
    let taken := meterFirst (.fixed 8) arm.text
    if tail.isEmpty then taken
    else .branch (IndexCases.test a.expr arm.addr) taken (choose a tail)

private theorem select {src rest h labels d s env ks cut a v x} (r : Ready src s)
    (live : State.isDone x = false) (read : Arg.word env a = some v)
    (arms : List (Arm src rest h labels))
    (mem : v ∈ arms.map Arm.addr)
    (hit : ∀ arm ∈ arms, v = arm.addr →
      Open d cut x (machine s env ks (.eval (meterFirst (.fixed 8) arm.text)))) :
    Open d cut x (machine s env ks (.eval (choose a arms))) := by
  induction arms with
  | nil => contradiction
  | cons arm arms ih =>
    rw [choose]
    by_cases empty : arms = []
    · subst arms
      exact hit arm (by simp) (by simpa using mem)
    simp only [List.isEmpty_iff,empty,ite_false]
    have pick := IndexCases.select (doc := d) (ks := ks) r (Bytes.word r read) arm.addr
      (meterFirst (.fixed 8) arm.text) (choose a arms)
    apply Loops.prepend live pick
    by_cases eq : v = arm.addr
    · rw [ite_eq_left eq]; exact hit arm (by simp) eq
    · rw [ite_eq_right eq]
      exact ih (by simpa [eq] using mem) (fun other incl => hit other (List.mem_cons_of_mem _ incl))

def jump {src pc rest h id labels} (site : Valid src pc .JUMP none)
    (cap : (.choices id labels::rest : List Arg).length ≤ 1024+1)
    (arms : List (Arm src rest h labels))
    (all : ∀ n ∈ labels, UInt256.ofNat n ∈ arms.map Arm.addr) :
    Region src pc (.choices id labels::rest) (some h) where
  body := choose (.choices id labels) arms
  closes := by
    intro d s env ks vs r vals sc inside
    rw [arguments_cons] at vals
    cases av : Arg.word env (.choices id labels) <;> simp [av] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v ws
    subst vs
    have known := (Arg.choices_word.mp av).2
    have round : UInt256.ofNat v.toNat = v := by unfold UInt256.ofNat UInt256.toNat; simp
    refine select r (r.raw pc _).live av arms (round ▸ all _ known) ?_
    rintro arm _ rfl
    exact (Flow.jump site cap arm.valid (⟨arm.text,arm.checked known⟩ : Region src arm.addr rest (some h))).closes
      d _ _ _ _ r (by rw [arguments_cons,rv]; rfl) sc inside

/-- A saved label may travel as a variable across several shared bodies.
    If its only possible value is a single checked label, the original
    transfer can use the direct rule, including the price checkpoint. -/
def singleton {src pc rest h id n} (site : Valid src pc .JUMP none)
    (cap : (.choices id [n]::rest : List Arg).length ≤ 1024+1)
    (valid : Decode.isValidJumpDest src (UInt256.ofNat n).toNat = true)
    (next : Region src (UInt256.ofNat n) rest h) :
    Region src pc (.choices id [n]::rest) h where
  body := meterFirst (.fixed 8) next.body
  closes := by
    intro d s env ks vs r vals sc inside
    apply (Flow.jump site cap valid next).closes d s env ks vs r _ sc inside
    rw [arguments_cons] at vals ⊢
    cases value : Arg.word env (.choices id [n]) <;> simp [value] at vals
    rename_i v
    have label : v.toNat = n := List.mem_singleton.mp (Arg.choices_word.mp value).2
    have eq : UInt256.ofNat n = v := by rw [← label]; unfold UInt256.ofNat UInt256.toNat; simp
    rw [eq]
    simpa [Arg.word] using vals

def alternatives? {src} (graph : SourceInfo src) (h : Port) (rest : List Arg)
    (allowed menu : List Nat) : Option (List (Arm src rest h allowed)) := do
  let mut result := []
  for n in menu do
    let options := h.index.getD n []
    if required : n ∈ allowed then
      let ⟨route,mem⟩ ← options.find? (fun r => Loops.fitsLayout r.val.fixed rest)
      if ok : route.pc = UInt256.ofNat n ∧ graph.targets.accepts route.pc.toNat = true ∧
          Loops.fitsLayout route.fixed rest = true then
        let body ← Loops.forward? (src := src) h route mem rest ok.2.2
        result := ⟨route.pc,route.tag,body.body,graph.target ok.2.1,fun _ => body.closes⟩::result
      else return ← none
    else
      let ⟨route,_⟩ ← options.find? (fun r => r.val.fixed.length == rest.length)
      if ok : route.pc.toNat = n ∧ graph.targets.accepts route.pc.toNat = true then
        let args := (route.ordered rest).drop h.saved.args.length ++ List.replicate route.padding (.literal 0)
        result := ⟨route.pc,route.tag,yieldExpr (.literal route.tag::args),graph.target ok.2,by
          intro mem
          exact (required (ok.1 ▸ mem)).elim⟩::result
      else return ← none
  return result.reverse

end Decompiler.High.Flow.ReturnCases
