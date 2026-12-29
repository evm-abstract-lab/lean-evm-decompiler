import Batteries.Tactic.OpenPrivate
import Decompiler.High.Flow.Location
import Decompiler.High.Flow.Packed
import Decompiler.High.Flow.Bounds

/-!
An eager buffer can keep scalar equations and verified word observations.
Each new store is materialized at the actual write. Retain an observation
only if the ordinary alias checker can prove it for the updated memory.
-/
namespace Decompiler.High.Flow.Relative
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (Holds Image Suffix)
open Dispatcher (Valid)
open private Packed.install from Decompiler.High.Flow.Packed

inductive Facts where
  | empty
  | binary (prev : Facts) (op : IR.Binary) (a b result : Arg)
  | word (prev : Facts) (addr value : Arg)

def Facts.image : Facts → Image
  | .empty => .initial
  | .binary i op a b r => .arithmetic i.image op a b r
  | .word i p v => .read i.image p v

theorem same_memory {src base env mem i} (h : Holds src base env (Facts.image i) mem) : mem = base := by
  induction i with
  | empty => cases h; rfl
  | binary i op a b r ih => cases h with | arithmetic prior _ _ _ => exact ih prior
  | word i p v ih => cases h with | read prior _ _ => exact ih prior

private def refresh (ctx : Image) : Facts → Facts
  | .empty => .empty
  | .binary prev op a b result => .binary (refresh ctx prev) op a b result
  | .word prev addr _ =>
    let before := refresh ctx prev
    match Immutable.forward? addr ctx with
    | none => before
    | some found => .word before addr found.value

private theorem refreshed {src base env mem i ctx data}
    (known : Holds src base env (Facts.image i) mem)
    (updated : Holds src base env ctx data) :
    Holds src data env (refresh ctx i).image data := by
  induction i with
  | empty => exact .initial
  | binary i op a b r ih =>
    cases known with
    | arithmetic prior left right result => exact .arithmetic (ih prior) left right result
  | word i p v ih =>
    cases known with
    | read prior pos _ =>
      simp only [refresh]
      split
      · exact ih prior
      · rename_i value _
        exact .read (ih prior) pos (value.read updated pos)

def update (i : Facts) (p v : Arg) : Facts :=
  .word (refresh (.store i.image p v) i) p v

private theorem updated {src base env i p v data}
    (known : Holds src base env (.store (Facts.image i) p v) data) :
    Holds src data env (update i p v).image data := by
  have also := known
  cases known with
  | store prior pos value =>
    refine .read (refreshed prior also) pos ?_
    rw [MachineState.readWord,Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _)
      (by simp),Nat.sub_self,Bytes.wholeWord,Proof.Memory.decode_be32]
    exact value

abbrev Code (src : ByteArray) (pc : UInt256) (args : List Arg) (i : Facts)
    (port : Option Port := none) := Suffix src pc args i.image (.resume port)

def store {src pc i port} (p v : Arg) (args : List Arg)
    (site : Valid src pc .MSTORE none) (cap : args.length+2 ≤ 1024+2)
    (tail : Code (port := port) src (pc+1) args (update i p v)) : Code (port := port) src pc (p::v::args) i :=
  let stage := Image.store i.image p v
  let t : Packed.Committed src (pc+1) args port stage :=
    ⟨tail.body,fun d s env ks vs r vals _ facts sc inside =>
      tail.closes d s env ks vs s.memory r vals (updated facts) sc ⟨rfl,inside⟩⟩
  Immutable.store p v args site (by simp only [List.length_cons,Operation.pushArity,Operation.popArity];omega)
    (Packed.install stage stage.expr (fun r h => h.eval r) t)

def finish {src pc slots port} (facts : Facts) (r : Region src pc slots port) : Code (port := port) src pc slots facts where
  body := r.body
  closes := by
    intro port d s env ks vs mem live vals h sc inside
    obtain ⟨rfl,valid⟩ := inside
    obtain rfl := same_memory h
    exact r.closes d s env ks vs live vals sc valid

def forget {src pc args port} (t : Code src pc args .empty) : Region src pc args port where
  body := t.body
  closes := fun d s env ks vs r vals _ _ =>
    Open.weaken (p := (rootScope src d).cut) (fun _ _ impossible => False.elim impossible)
      (t.closes d s env ks vs s.memory r vals .initial (rootScope src d) ⟨rfl,True.intro⟩)

end Decompiler.High.Flow.Relative
