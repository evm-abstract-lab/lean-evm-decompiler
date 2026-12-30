import Decompiler.High.Track.Agreement
import Decompiler.High.Track.Need
import Decompiler.High.Track.Values

/-!
Record only the bytes a pure expression can read. An unrecognized use
of the buffer requires its exact length and contents. A padded read
with known bounds can demand less, even inside a larger expression.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Track.Fact.window from Decompiler.High.Track.Values

def window (p n : UInt256) : Need := .view ⟨p.toNat,p.toNat+n.toNat⟩

structure Reads (e : Expr) where
  input : Need
  valid : ∀ m n x, input.holds m n → fetch m x e = fetch n x e

structure Inputs (es : List Expr) where
  input : Need
  valid : ∀ m n x, input.holds m n → readArgs m x es = readArgs n x es

theorem sliced (m : ByteArray) (x : Locals) (p n : UInt256) :
    fetch m x (.apply "slice_zero_padded" [] [.buffer,.literal (.uint p),.literal (.uint n)]) =
      some (Bytes.snapshot (MachineState.readPadded m p.toNat n.toNat)) :=
  Decompiler.High.Track.Fact.window m p n

mutual
def reads : (e : Expr) → Reads e
  | .apply "slice_zero_padded" [] [.buffer,.literal (.uint p),.literal (.uint len)] =>
    ⟨window p len, by
      intro m n x h
      rw [sliced,sliced,Need.read (p := p.toNat) (len := len.toNat) h]⟩
  | .apply name fs args =>
    let data := inputs args
    ⟨data.input,by
      intro m n x h
      have same := data.valid m n x h
      unfold fetch
      unfold readArgs at same
      rw [readTerm,readTerm,same]⟩
  | .literal _ | .var _ => ⟨.free,fun _ _ _ _ => rfl⟩
  | _ => ⟨.full,by intro m n x h; change m = n at h; rw [h]⟩
termination_by structural e => e

def inputs : (es : List Expr) → Inputs es
  | [] => ⟨.free,fun _ _ _ _ => rfl⟩
  | e::es =>
    let first := reads e
    let rest := inputs es
    ⟨first.input.union rest.input,by
      intro m n x h
      have both := Need.both (a := first.input) (b := rest.input) h
      have a := first.valid m n x both.1
      have b := rest.valid m n x both.2
      unfold fetch at a
      unfold readArgs at b ⊢
      rw [readTerms,readTerms,a,b]⟩
termination_by structural es => es
end

theorem Keeps.read {e : Expr} {k} {d post : Need} (ok : admissible true k e = true)
    (same : ∀ m n x, d.holds m n → fetch m x e = fetch n x e) :
    Keeps (d.union post).holds true e e post.holds := by
  intro src doc s m x a b r h _ after
  obtain ⟨left,right⟩ := Need.both (a := d) (b := post) h
  exact values (m := m) (allow := true) r ok (same _ _ _ left) (fun _ _ => after rfl r right)

theorem Keeps.tuple {es : List Expr} {k} {d post : Need} (ok : admissibleList true k es = true)
    (same : ∀ m n x, d.holds m n → readArgs m x es = readArgs n x es) :
    Keeps (d.union post).holds true (.tuple es) (.tuple es) post.holds := by
  intro src doc s m x a b r h _ after
  obtain ⟨left,right⟩ := Need.both (a := d) (b := post) h
  apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
  have one := evaluateList (d := doc) true x a r.live .tuple [] es ok
  cases hit : readTerms (image s true) x es with
  | none =>
    rw [hit] at one
    obtain ⟨_,path,live,bad⟩ := one
    exact Run.stopped (ready r m).live path live bad
  | some vs =>
    have two := evaluateList (d := doc) true x b (ready r m).live .tuple [] es ok
    have eq : readTerms (image (changeMemory s m) true) x es = some vs :=
      (same _ _ _ left).symm.trans hit
    simp only [hit,Option.map_some,List.append_nil] at one
    simp only [eq,Option.map_some,List.append_nil] at two
    refine Run.silent (a := machine s x a (.args .tuple vs.reverse []))
      (b := machine (changeMemory s m) x b (.args .tuple vs.reverse []))
      (ready r m).live r.live one two ?_
    exact Run.step (liveStep r rfl) (liveStep (ready r m) rfl) (after rfl r right)

end Decompiler.High.Track.Erase
