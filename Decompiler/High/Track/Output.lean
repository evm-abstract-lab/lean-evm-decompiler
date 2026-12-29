import Decompiler.High.Track.Actions
import Decompiler.High.Track.Overlay
import Decompiler.Proof.Segments

/-!
Forward an entire stored field to a RETURN or REVERT that immediately
extracts it from the new immutable image. Both price lists survive in
order. No price of the second list may mention the eliminated image.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Track.Fact.window from Decompiler.High.Track.Values

variable {P Q : Rel} {through : Bool} {e f : Expr} {src : ByteArray} {d : Document}
    {s : State} {m : ByteArray} {x y : Locals} {a b : List Kont} {name : String} {k : Nat}

def slice (base : Expr) (p len : UInt256) :=
  Expr.apply "slice_zero_padded" [] [base,.literal (.uint p),.literal (.uint len)]

def output (name : String) (e : Expr) := Expr.apply name [] [e]

def omits (n : Nat) (fee : Fee) : Bool :=
  (({} : Scope).define n (.literal .unit)).keepFee fee

private theorem prices {n f v} (ok : omits n f = true) (s : State) :
    charge ((n,v)::x) s f = charge x s f := by
  have same : ({} : Scope).agree x x := by intro i; simp [Scope.tracks]
  have kept : (({} : Scope).define n (.literal v)).keepFee f = true := by
    have sameKeep (p : Operand) :
        (({} : Scope).define n (.literal v)).keep p = (({} : Scope).define n (.literal .unit)).keep p := by
      cases p <;> simp [Scope.keep,Scope.retains,Scope.define,Scope.defineAt,Scope.visible,Scope.tracks]
    unfold omits at ok
    cases f <;> simp only [Scope.keepFee,sameKeep] <;> first
      | exact ok
      | simpa [Scope.keepFee,Scope.retains,Scope.define,Scope.defineAt,Scope.visible,Scope.tracks] using ok
  exact (same.define (n := n) (e := .literal v) (Nat.zero_le n) rfl rfl).fee s kept

private theorem selected {base data : ByteArray} (n : Nat) (p len : UInt256)
    (size : len.toNat = data.size) :
    fetch m ((n,Bytes.snapshot (MachineState.writeBytes base data p.toNat))::x) (slice (.var n) p len) =
      some (Bytes.snapshot data) := by
  have all : MachineState.readPadded data 0 data.size = data := by
    apply Proof.Memory.bytes_ext (by simp)
    intro i h
    rw [Proof.Memory.read_size] at h
    rw [Proof.Memory.read_byte _ _ _ _ h,Nat.zero_add]
  have window := Decompiler.High.Track.Fact.window (MachineState.writeBytes base data p.toNat) p len
  rw [size,Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _),
    Nat.sub_self,all] at window
  simpa [fetch,slice,readTerm,readTerms,List.lookup] using window

private theorem send {n val} (r : Ready src s) (ok : admissible true n e = true)
    (h : fetch s.memory x e = some val) :
    Silent d (machine s x a (.eval (output name e))) (machine s x a (.args (.prim name []) [val] [])) := by
  have one := evaluateList (limit := n) (d := d) true x a r.live (.prim name []) [] [e]
    ((Bool.and_eq_true _ _).mpr ⟨ok,rfl⟩)
  have get : readTerm (image s true) x e = some val := h
  simp only [readTerms,get,Option.pure_def,List.append_nil] at one
  exact Silent.then (b := machine s x a (.args (.prim name []) [] [e])) (.one (liveStep r rfl)) one

theorem deliver {i j data} (r : Ready src s) (endOp : name = "return" ∨ name = "revert")
    (old : admissible true i e = true) (new : admissible true j f = true)
    (left : fetch s.memory x e = some (.bytes data)) (right : fetch m y f = some (.bytes data)) :
    Run d (machine s x a (.eval (output name e))) (machine (changeMemory s m) y b (.eval (output name f))) := by
  refine Run.silent (a := machine s x a (.args (.prim name []) [.bytes data] []))
    (b := machine (changeMemory s m) y b (.args (.prim name []) [.bytes data] []))
    (ready r m).live r.live (send r old left) (send (ready r m) new right) ?_
  rcases endOp with rfl | rfl
  · exact finish (vs := [.bytes data]) (kind := .Returned) (data := ⟨data.toArray⟩) r
      (by intro _ _ _ _ _; rfl) (fun _ => rfl)
      (by simp [State.isDone,State.isHalted,State.isRunning,r.top])
  · exact finish (vs := [.bytes data]) (kind := .Reverted) (data := ⟨data.toArray⟩) r
      (by intro _ _ _ _ _; rfl) (fun _ => rfl)
      (by simp [State.isDone,State.isHalted,State.isRunning,r.top])

private theorem priced {gs : List Fee} {n val} (r : Ready src s)
    (free : gs.all (omits n) = true)
    (next : ∀ {t}, Ready src t → t.memory = s.memory →
      Run d (machine t ((n,val)::x) a (.eval e)) (machine (changeMemory t m) x b (.eval f))) :
    Run d (machine s ((n,val)::x) a (.eval (.meter gs e))) (machine (changeMemory s m) x b (.eval (.meter gs f))) := by
  have go : Run d (machine s ((n,val)::x) a (.eval (.meter gs e)))
      (machine (changeMemory s m) x b (.eval (.meter (gs++[]) f))) := by
    refine payments (fs := gs) (fun fee hf => prices (List.all_eq_true.mp free _ hf)) r m ?_
    intro t rt mem
    exact Run.right rt.live (.one (liveStep (ready rt m) rfl)) (next rt mem)
  simpa only [List.append_nil] using go

theorem Keeps.forward {fs gs : List Fee} (narrow : Bool) (p len : UInt256) (n : Nat) (arg : Expr)
    (endOp : name = "return" ∨ name = "revert") (size : len.toNat = bytes narrow)
    (store : admissible true k (Erase.write (.literal (.uint p)) (pack narrow arg)) = true)
    (load : admissible true k (slice (.var n) p len) = true)
    (pure : Simplify.simple k (pack narrow arg) = true)
    (canSend : admissible true k (pack narrow arg) = true)
    (free : gs.all (omits n) = true) :
    Keeps P through
      (.bind false [some n] (.meter fs (Erase.write (.literal (.uint p)) (pack narrow arg)))
        (.meter gs (Erase.output name (slice (.var n) p len))))
      (payFirst fs (.meter gs (Erase.output name (pack narrow arg)))) Q := by
  intro src d s m x a b r _ _ _
  let rhs := Erase.write (.literal (.uint p)) (pack narrow arg)
  let body := Expr.meter gs (Erase.output name (slice (.var n) p len))
  let ks := Kont.bind [some n] body::a
  refine Run.left (a := machine s x ks (.eval (.meter fs rhs))) (ready r m).live (.one (liveStep r rfl)) ?_
  refine insert (fs := fs) r m ?_
  intro t rt _
  have eval := evaluateWith (d := d) true x ks rt.live rhs store
  cases hit : readTerm (image t true) x rhs with
  | none =>
    rw [hit] at eval
    obtain ⟨_,path,live,miss⟩ := eval
    exact Run.stopped (ready rt m).live path live miss
  | some val =>
    rw [hit] at eval
    refine Run.left (a := machine t x ks (.values [val])) (ready rt m).live eval ?_
    obtain ⟨data,width,field,eq⟩ := store_data (arg := arg) (m := t.memory) (x := x) narrow p hit
    subst val
    let buffer := Bytes.snapshot (MachineState.writeBytes t.memory data p.toNat)
    refine Run.left (a := machine t ((n,buffer)::x) (.pop 1::a) (.eval body)) (ready rt m).live
      (.one (liveStep rt rfl)) ?_
    refine priced rt free ?_
    intro z rz _
    rw [fetch_same t.memory m x pure] at field
    exact deliver rz endOp load canSend (selected n p len (size.trans width.symm)) field

end Decompiler.High.Track.Erase
