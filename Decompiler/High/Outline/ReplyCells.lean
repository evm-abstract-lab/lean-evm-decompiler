import Decompiler.High.Outline.ReplyRun
import Decompiler.High.Track.Values

/-! Match buffer reads and updates with explicit inputs of the helper.
    The read is at 64 even when no bytes have been written there. -/
namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured

variable {s : State} {x y : Locals} {n p z : UInt256} {i j : Nat} {e f : EvmLang.High.Expr}

private theorem value (src : admissible true i e = true) (dst : admissible false j f = true)
    {v : Scalar} (left : readTerm (image s true) x e = some v) (right : compute y f = some v) :
    Together s x y e f (Word fun t w => t = s ∧ w = v) := by
  intro d d' buf pc a b R live top after
  have l := evaluateWith (d := d) true x a live e src
  have r := evaluateWith (d := d') false y b (s := held s buf pc) live f dst
  rw [left] at l
  rw [show readTerm (image (held s buf pc) false) y f = some v from right] at r
  exact before l r (after live top ⟨v,rfl,rfl,rfl,rfl⟩)

private theorem unary {op : String} {fields : List Field} {im : Option Scalar}
    {v w : Scalar} (arg : readTerm im x e = some v) (read : pureValues op fields [v] = some [w]) :
    readTerm im x (.apply op fields [e]) = some w := by
  rw [readTerm,readTerms,arg]
  change oneValue op fields [v] = _
  rw [oneValue,read]; rfl

open private Decompiler.High.Track.Fact.window from Decompiler.High.Track.Values in
private theorem pointer_read {m : ByteArray} {env : Locals} {base : EvmLang.High.Expr} {im : Option Scalar}
    (hit : readTerm im env base = some (Bytes.snapshot m)) :
    readTerm im env (pointer base) = some (.uint (MachineState.readWord m 64)) := by
  have load : readTerm im env (.apply "slice_zero_padded" [] [base,num 64,num 32]) =
      some (Bytes.snapshot (MachineState.readPadded m 64 32)) := by
    rw [readTerm,readTerms,hit]
    exact Decompiler.High.Track.Fact.window m 64 32
  exact unary load (Bytes.unpackWord_value _ (Proof.Memory.read_size m 64 32))

def cursor (s : State) := MachineState.readWord s.memory 64

theorem readCursor (base : y.lookup 1 = some (contents s.memory)) :
    Together s x y (pointer .buffer) (pointer (.var 1))
      (Word fun t w => t = s ∧ w = .uint (cursor s)) :=
  value (i := 0) (j := 2) rfl rfl (pointer_read (base := .buffer) (env := x) (m := s.memory) (im := image s true) rfl)
    (pointer_read (base := .var 1) (env := y) (m := s.memory) (im := none) base)

theorem offset (a : x.lookup i = some (.uint p)) (b : y.lookup 3 = some (.uint p)) :
    Together s x y (nextWord i) (nextWord 3) (Word fun t w => t = s ∧ w = .uint (p+32)) := by
  apply value (i := i+1) (j := 4)
  · simp only [admissible,admissibleList,Nat.lt_succ_self,decide_true]; rfl
  · rfl
  · simp only [readTerm,readTerms,a]; rfl
  · simp only [compute,readTerm,readTerms,b]; rfl

/-- The source commits a byte array. At the same point the helper
    returns those bytes as the next immutable value. -/
private theorem writeImage (src : admissible true i e = true) (dst : admissible false j f = true)
    (same : readTerm (image s true) x e = compute y f) :
    Together s x y (.setBuffer e) f (Image fun t => t.returnData = s.returnData) := by
  intro d d' buf pc a b R live top after
  apply before (silentStep live rfl) ⟨0,.nil _⟩
  have l := evaluateWith (d := d) true x (.setBuffer::a) live e src
  have r := evaluateWith (d := d') false y b (s := held s buf pc) live f dst
  rw [show readTerm (image (held s buf pc) false) y f = readTerm (image s true) x e from same.symm] at r
  cases hit : readTerm (image s true) x e with
  | none =>
    rw [hit] at l
    obtain ⟨_,trail,active,bad⟩ := l
    exact before trail ⟨0,.nil _⟩ (stuck active live bad)
  | some w =>
    rw [hit] at l r
    apply before l r
    cases w with
    | bytes data =>
      let t := {s with memory := ⟨data.toArray⟩}
      have eq : contents t.memory = .bytes data := by simp [t,contents]
      exact before (silentStep live rfl) ⟨0,.nil _⟩
        (after (t := t) live top ⟨rfl,congrArg (fun v => [v]) eq.symm,rfl⟩)
    | _ => exact stuck live live (by rw [step_live live]; rfl)

theorem allocateImage (base : y.lookup 1 = some (contents s.memory))
    (a : x.lookup i = some (.uint p)) (b : y.lookup 3 = some (.uint p))
    (c : x.lookup j = some (.uint n)) (d : y.lookup 0 = some (.uint n)) :
    Together s x y (.setBuffer (allocate .buffer i j)) (allocate (.var 1) 3 0)
      (Image fun t => t.returnData = s.returnData) := by
  apply writeImage (i := i+j+1) (j := 5)
  · have hi : i < i+j+1 := by omega
    have hj : j < i+j+1 := by omega
    simp only [admissible,admissibleList,hi,hj,decide_true]; rfl
  · rfl
  · simp only [compute,readTerm,readTerms,a,b,c,d,base]; rfl

theorem headerImage (base : y.lookup 5 = some (contents s.memory))
    (a : x.lookup i = some (.uint p)) (b : y.lookup 3 = some (.uint p))
    (c : x.lookup j = some (.uint n)) (d : y.lookup 0 = some (.uint n)) :
    Together s x y (.setBuffer (header .buffer i j)) (header (.var 5) 3 0)
      (Image fun t => t.returnData = s.returnData) := by
  apply writeImage (i := i+j+1) (j := 7)
  · have hi : i < i+j+1 := by omega
    have hj : j < i+j+1 := by omega
    simp only [admissible,admissibleList,hi,hj,decide_true]; rfl
  · rfl
  · simp only [compute,readTerm,readTerms,a,b,c,d,base]; rfl

end Decompiler.High.Outline.ReplyBuffer
