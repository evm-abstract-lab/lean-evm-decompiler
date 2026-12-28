import Decompiler.High.Outline.ReplyBuffer
import Decompiler.High.Outline.ReplySize

/-!
The caller and the reply helper pay matching fees with different locals,
memory buffers and scratch registers. The copy fee checks the actual
return data even if the requested length exceeds it. On success, the
continuation receives the unchanged bytes and handles the body itself.
-/
namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Simplify Flow DecompilerBase.Structured

/-- The four fee sequences used by the reply buffer transformation. -/
inductive Bills (x y : Locals) : List Fee → List Fee → Prop where
  | fixed (ns : List Nat) : Bills x y (fixed ns) (fixed ns)
  | cursor (ns : List Nat) : Bills x y (fixed ns ++ [cursorFee]) (fixed ns ++ [cursorFee])
  | header {i j : Nat} {p : UInt256} (ns : List Nat)
      (l : x.lookup i = some (.uint p)) (r : y.lookup j = some (.uint p)) :
      Bills x y (fixed ns ++ [storeFee i]) (fixed ns ++ [storeFee j])
  | copy {i j k l : Nat} {p n : UInt256}
      (left : x.lookup i = some (.uint p)) (right : y.lookup j = some (.uint p))
      (len : x.lookup k = some (.uint n)) (width : y.lookup l = some (.uint n)) :
      Bills x y [copyFee i k] [copyFee j l]

namespace Bills

open private paid from Decompiler.High.Outline.Payments

variable {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
    {R : Machine → Machine → Prop} {fs gs : List Fee} {buf : ByteArray} {pc : UInt256}
    {e f : Expr}

/-- Both charges produce corresponding states, including on exceptional exit. -/
def ChargePair (s : State) (buf : ByteArray) (pc : UInt256) (left right : Option State) : Prop :=
  ∃ t, left = some t ∧ right = some (held t buf pc) ∧ t.callStack = s.callStack ∧
    t.memory = s.memory ∧ t.returnData = s.returnData

theorem payPair (cost words : Nat) :
    ChargePair s buf pc (some (pay s cost words)) (some (pay (held s buf pc) cost words)) := by
  unfold pay
  rw [show (held s buf pc).gasAvailable = s.gasAvailable from rfl]
  split <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

def SameCharge (x y : Locals) (fee other : Fee) : Prop :=
  ∀ s buf pc, ChargePair s buf pc (charge x s fee) (charge y (held s buf pc) other)

/-- Cursor and header accesses both charge expansion for a single word. -/
theorem memory {dst dst' : Operand} {p : UInt256}
    (left : dst.resolve x = some p.toNat) (right : dst'.resolve y = some p.toNat) :
    SameCharge x y (.memory 3 dst (.const 32) 0) (.memory 3 dst' (.const 32) 0) := by
  intro s buf pc
  have fits : MachineState.activeWordsAfter s.activeWords.toNat p.toNat 32 < UInt256.size :=
    Bytes.bound _ p 32 s.activeWords.val.isLt
  have quote {env : Locals} {o : Operand} (hit : o.resolve env = some p.toNat) :
      (Fee.memory 3 o (.const 32) 0).quote env s.activeWords.toNat =
        some (3 + MachineState.memExpansionDelta s.activeWords.toNat p.toNat 32,
          MachineState.activeWordsAfter s.activeWords.toNat p.toNat 32) := by
    simp [Fee.quote,hit,show Operand.resolve env (.const 32) = some 32 from rfl,guard,fits]
  rw [charge_of_quote (s := s) (quote left),charge_of_quote (s := held s buf pc) (quote right)]
  exact payPair _ _

theorem resolve {i : Nat} {p : UInt256} (h : x.lookup i = some (.uint p)) :
    Operand.resolve x (.var i) = some p.toNat := by
  rw [Operand.resolve,h]
  rfl

/-- Align individual charges in execution order so a failure stops at the same fee. -/
inductive Schedule (x y : Locals) : List Fee → List Fee → Prop where
  | nil : Schedule x y [] []
  | cons {fee other fs gs} : SameCharge x y fee other → Schedule x y fs gs →
      Schedule x y (fee::fs) (other::gs)

theorem schedule (bills : Bills x y fs gs) : Schedule x y fs gs := by
  have prefixFixed {ls rs} (ns : List Nat) (tail : Schedule x y ls rs) :
      Schedule x y (ReplyBuffer.fixed ns ++ ls) (ReplyBuffer.fixed ns ++ rs) := by
    induction ns with
    | nil => exact tail
    | cons n ns ih => exact .cons (fun s _ _ => payPair n s.activeWords.toNat) ih
  cases bills with
  | fixed ns => simpa only [List.append_nil] using prefixFixed ns .nil
  | cursor ns => exact prefixFixed ns (.cons (memory (p := 64) rfl rfl) .nil)
  | header ns l r => exact prefixFixed ns (.cons (memory (resolve l) (resolve r)) .nil)
  | @copy i j k l p n left right len width =>
    refine .cons ?_ .nil
    intro s buf pc
    have fits := Bytes.bound s.activeWords.toNat p n s.activeWords.val.isLt
    unfold copyFee
    rw [charge_returnRange (s := s) (off := 0) (resolve left) rfl (resolve len) fits,
        charge_returnRange (s := held s buf pc) (off := 0) (resolve right) rfl (resolve width) fits,
        show (held s buf pc).gasAvailable = s.gasAvailable from rfl,
        show (held s buf pc).returnData = s.returnData from rfl]
    -- An affordable base charge gives the bounds exception priority over expansion.
    split
    · exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
    · exact payPair _ _

/-- Stop just before the target's remaining charges. Each fee can exit
    both machines before either expression is evaluated. -/
theorem prepend {more : List Fee} (bills : Bills x y fs gs)
    (live : s.isDone = false) (top : s.callStack = [])
    (next : ∀ {t : State}, t.isDone = false → t.callStack = [] → t.memory = s.memory →
      t.returnData = s.returnData → Pair d d' R
        (machine t x a (.eval e)) (machine (held t buf pc) y b (.eval (.meter more f)))) :
    Pair d d' R (machine s x a (.eval (.meter fs e)))
      (machine (held s buf pc) y b (.eval (.meter (gs ++ more) f))) := by
  have charges := bills.schedule
  clear bills
  induction charges generalizing s with
  | nil =>
    refine before (.one ?_) ⟨0,.nil _⟩ (next live top rfl rfl)
    rw [step_live live]
    rfl
  | @cons fee other fs gs same _ ih =>
    obtain ⟨t,lo,hi,stack,mem,reply⟩ := same s buf pc
    have left := paid (d := d) (a := a) (fees := fs) (src := e) live lo
    have right := paid (d := d') (a := b) (fees := gs ++ more) (src := f)
      (show (held s buf pc).isDone = false from live) hi
    rw [show observeExit (held t buf pc) = observeExit t from rfl] at right
    cases done : t.isDone with
    | true => exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit left right done done⟩
    | false =>
      rw [show observeExit t = [] by simp [observeExit,done]] at left right
      apply before (.one left) (.one right)
      exact ih done (stack.trans top) fun active empty bytes data =>
        next active empty (bytes.trans mem) (data.trans reply)

/-- Enter both bodies after the complete matching fee sequences. -/
theorem enter (bills : Bills x y fs gs) (live : s.isDone = false) (top : s.callStack = [])
    (next : ∀ {t : State}, t.isDone = false → t.callStack = [] → t.memory = s.memory →
      t.returnData = s.returnData → Pair d d' R
        (machine t x a (.eval e)) (machine (held t buf pc) y b (.eval f))) :
    Pair d d' R (machine s x a (.eval (.meter fs e)))
      (machine (held s buf pc) y b (.eval (.meter gs f))) := by
  rw [← List.append_nil gs]
  apply bills.prepend live top
  intro t active empty mem data
  refine before ⟨0,.nil _⟩ (.one ?_) (next active empty mem data)
  rw [step_live (show (held t buf pc).isDone = false from active)]
  rfl

end Bills
end Decompiler.High.Outline.ReplyBuffer
