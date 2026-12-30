import Decompiler.High.Track.LogWindowEvent
import Decompiler.High.Track.Overlay

/-!
A one-field MSTORE or MSTORE8 followed by a matching LOG. The payload
and all topics use immutable operands. The certified continuation may
use any bytes it can justify with an empty incoming memory demand.
-/
namespace Decompiler.High.Track.Erase.LogWindow
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Track.Erase.beforeWrite from Decompiler.High.Track.Writes
open private Decompiler.High.Track.Erase.LogWindow.readWhole from Decompiler.High.Track.LogWindowNative

structure Site where
  tag : Tag
  narrow : Bool
  offset : UInt256
  size : UInt256
  value : EvmLang.High.Expr
  topics : List EvmLang.High.Expr
  before : List Fee
  after : List Fee
  width : size.toNat = bytes narrow
  checked : admissible true limit (write (.literal (.uint offset)) (pack narrow value)) = true
  pure : simple limit (pack narrow value) = true
  arguments : simpleList limit topics = true
  initial : before.all supported = true
  continuing : after.all supported = true
  writer : before.getLast? =
    some (.memory 3 (.const offset.toNat) (.const size.toNat) 0)

/-- The last store checkpoint supplies the exact byte offset and width
    even when the only surviving visible operand is the packed field. -/
theorem Site.paid (w : Site) : w.before.any (pays w.offset.toNat w.size.toNat) = true :=
  List.any_eq_true.mpr ⟨_,List.mem_of_getLast? w.writer,by simp [pays]⟩

def Site.store (w : Site) := write (.literal (.uint w.offset)) (pack w.narrow w.value)
def Site.view (w : Site) := EvmLang.High.Expr.apply "buffer.view" [] [.literal (.uint w.offset),.literal (.uint w.size)]
def Site.old (w : Site) := EvmLang.High.Expr.apply w.tag.emit [] (w.view::w.topics)
def Site.new (w : Site) := EvmLang.High.Expr.apply w.tag.log [] (pack w.narrow w.value::w.topics)

def Site.source (w : Site) (u : EvmLang.High.Expr) :=
  EvmLang.High.Expr.seq (.meter w.before (.setBuffer w.store)) (.seq (.meter w.after w.old) u)
def Site.replacement (w : Site) (v : EvmLang.High.Expr) :=
  EvmLang.High.Expr.seq (.meter (w.before++w.after) w.new) v

variable {src : ByteArray} {d : Document} {s : State} {x : Locals} {a b : List Kont}
  {m : ByteArray} {u v : EvmLang.High.Expr}

private theorem inputs (w : Site) (r : Ready src s) (m data : ByteArray)
    (size : data.size = w.size.toNat)
    (covered : Covered s.activeWords.toNat w.offset.toNat w.size.toNat)
    (window : MachineState.readPadded s.memory w.offset.toNat w.size.toNat = data)
    (packed : compute x (pack w.narrow w.value) = some (Bytes.snapshot data))
    (next : ∀ {t}, Ready src t →
      Run d (machine t x a (.values [.unit])) (machine (changeMemory t m) x b (.values [.unit]))) :
    Run d (machine s x a (.eval w.old)) (machine (changeMemory s m) x b (.eval w.new)) := by
  let arg := pack w.narrow w.value
  have old : simpleList limit (w.view::w.topics) = true :=
    (Bool.and_eq_true _ _).mpr ⟨rfl,w.arguments⟩
  have new : simpleList limit (arg::w.topics) = true :=
    (Bool.and_eq_true _ _).mpr ⟨w.pure,w.arguments⟩
  have first := evaluateList (d := d) false x a r.live (.prim w.tag.emit []) [] (w.view::w.topics) old
  have last := evaluateList (d := d) false x b (ready r m).live (.prim w.tag.log []) [] (arg::w.topics) new
  have view : readTerm none x w.view = some (.view w.offset w.size) := rfl
  change readTerm none x arg = _ at packed
  apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
  cases hit : readTerms none x w.topics with
  | none =>
    simp only [image,Bool.false_eq_true,ite_false,readTerms,view,hit] at first
    obtain ⟨_,path,live,bad⟩ := first
    exact Run.stopped (ready r m).live path live bad
  | some vs =>
    have lhs : readTerms none x (w.view::w.topics) = some (.view w.offset w.size::vs) := by
      rw [readTerms,view,hit]; rfl
    have rhs : readTerms none x (arg::w.topics) = some (Bytes.snapshot data::vs) := by
      rw [readTerms,packed,hit]; rfl
    simp only [image,Bool.false_eq_true,ite_false,lhs,rhs,Option.map_some,List.append_nil] at first last
    exact Run.silent (a := machine s x a (.args (.prim w.tag.emit []) (Scalar.view w.offset w.size::vs).reverse []))
      (b := machine (changeMemory s m) x b (.args (.prim w.tag.log []) (Bytes.snapshot data::vs).reverse []))
      (ready r m).live r.live first last (action w.tag r m data vs size covered window next)

private theorem chargeLog (w : Site) (r : Ready src s) (m : ByteArray)
    (covered : Covered s.activeWords.toNat w.offset.toNat w.size.toNat)
    (next : ∀ {t}, Ready src t → t.memory = s.memory →
      Covered t.activeWords.toNat w.offset.toNat w.size.toNat →
      Run d (machine t x a (.eval w.old)) (machine (changeMemory t m) x b (.eval w.new))) :
    Run d (machine s x a (.eval (.meter w.after w.old)))
      (machine (changeMemory s m) x b (.eval (.meter w.after w.new))) := by
  have paid : Run d (machine s x a (.eval (.meter w.after w.old)))
      (machine (changeMemory s m) x b (.eval (.meter (w.after++[]) w.new))) := by
    refine payments r m w.continuing (.inl covered) ?_
    intro t active same ok
    exact Run.right active.live (.one (liveStep (ready active m) rfl)) (next active same ok)
  simpa only [List.append_nil] using paid

private theorem written (w : Site) {raw : Octets} (hit : fetch m x w.store = some (.bytes raw)) :
    ∃ data, data.size = w.size.toNat ∧
      MachineState.readPadded ⟨raw.toArray⟩ w.offset.toNat w.size.toNat = data ∧
      compute x (pack w.narrow w.value) = some (Bytes.snapshot data) := by
  obtain ⟨data,size,field,equal⟩ := store_data (arg := w.value) (m := m) (x := x) w.narrow w.offset hit
  have width := size.trans w.width.symm
  refine ⟨data,width,?_,(stable none _ x _ w.pure).trans field⟩
  rw [Scalar.bytes.inj equal,Array.toArray_toList]
  rw [← width,Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _),Nat.sub_self]
  rw [width]; exact Decompiler.High.Track.Erase.LogWindow.readWhole data w.size width

/-- Erase the private image only after proving the entire following
    computation can start with arbitrary (possibly different) images. -/
theorem Site.keep {through : Bool} {Q : Rel} (w : Site)
    (tail : Keeps Need.free.holds through u v Q) :
    Keeps Need.free.holds through (w.source u) (w.replacement v) Q := by
  intro src d s m x a b r _ final resume
  let rest := EvmLang.High.Expr.seq (.meter w.after w.old) u
  apply Run.step (liveStep r rfl) (liveStep (ready r m) rfl)
  refine payments r m w.initial (.inr w.paid) ?_
  intro t rt _ covered
  refine Decompiler.High.Track.Erase.beforeWrite rt w.checked (ready rt m).live ?_
  intro raw hit
  obtain ⟨data,size,window,packed⟩ := written w hit
  let updated := changeMemory t ⟨raw.toArray⟩
  have active : Ready src updated := ready rt _
  have step : Silent d (machine updated x (.next rest::a) (.values [.unit]))
      (machine updated x (.next u::a) (.eval (.meter w.after w.old))) :=
    (Silent.one (b := machine updated x a (.eval rest)) (liveStep active rfl)).then
      (.one (liveStep active rfl))
  refine Run.left (ready rt m).live step ?_
  refine chargeLog w active m covered ?_
  intro z rz mem paid
  have same : MachineState.readPadded z.memory w.offset.toNat w.size.toNat = data := by
    rw [mem]; exact window
  refine inputs w rz m data size paid same packed ?_
  intro last ok
  exact Run.step (liveStep ok rfl) (liveStep (ready ok m) rfl)
    (tail ok (Need.unused _ _) final resume)

end Decompiler.High.Track.Erase.LogWindow
