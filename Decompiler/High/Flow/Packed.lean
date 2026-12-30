import Decompiler.High.Flow.Immutable
import Decompiler.High.Flow.LoopValues
import Decompiler.Memory.PackedHashScan

/-!
Commit a series of full-word stores as one packed write on the language
buffer. The HIR analysis proposes field boundaries. The checked simulation
independently retains every evaluated address, word and gas checkpoint.
Before any subsequent load, including the cursor reload, the two memories
coincide again. No alias or allocation assumption is necessary.
-/
namespace Decompiler.High.Flow.Packed
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (Image Holds Suffix)

private def wordArgs : Image → Option (List Arg)
  | .initial => some []
  | .arithmetic prev .. => wordArgs prev
  | .store prev p v => return (← wordArgs prev) ++ [p,v]
  | _ => none

/-- The image records pushes in reverse chronological order. The explicit
    expression lists the position and *whole word* in source order. -/
private theorem replay {src base env i mem args} (h : Holds src base env i mem)
    (writes : wordArgs i = some args) :
    ∃ ws, arguments env args = some ws ∧
      PackedWindow.stores base (ws.map Scalar.uint).reverse = some mem := by
  induction h generalizing args with
  | initial =>
    obtain rfl := Option.some.inj writes
    exact ⟨[],rfl,rfl⟩
  | arithmetic _ _ _ _ ih => exact ih writes
  | @store prev prior p v off val _ pos value ih =>
    cases old : wordArgs prev with
    | none => simp [wordArgs,old] at writes
    | some xs =>
      obtain ⟨ws,ok,same⟩ := ih old
      have eq : xs ++ [p,v] = args := by simpa [wordArgs,old] using writes
      subst args
      refine ⟨ws ++ [off,val],?_,?_⟩
      · rw [arguments_append,arguments_cons,arguments_cons,pos,value,ok]
        rfl
      · simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,
          List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
        rw [PackedWindow.stores,same]
        rfl
  | _ => contradiction

private def storeExpr (fs : List Field) (args : List Arg) : EvmLang.High.Expr :=
  .apply "abi.packed_store" fs (.buffer :: args.map Arg.expr)

private theorem store_eval {src s d env i mem args fs} (r : Ready src s)
    (h : Holds src s.memory env i mem) (writes : wordArgs i = some args)
    (valid : PackedWindow.valid fs = true) (width : args.length = 2*fs.length) :
    Bytes.Eval d s env (storeExpr fs args) (Bytes.snapshot mem) := by
  obtain ⟨ws,ok,same⟩ := replay h writes
  apply Bytes.onBuffer r ok
  change valueEval "abi.packed_store" fs (.bytes s.memory.data.toList :: ws.map Scalar.uint) = _
  apply packed_store_value valid _ same
  rw [← width,← argLength ok,List.map_map]
  exact List.map_const'

/-- Commit immediately after the last word, before the first possible
    consumer of the bytes. It is valid to return into a loop or a join. -/
def commit? {src pc slots} (i : Image) (fs : List Field) :
    Option (∀ {port}, Region src pc slots port → Suffix src pc slots i (.resume port)) := do
  let some args := wordArgs i | none
  if ok : wordArgs i = some args ∧ PackedWindow.valid fs = true ∧ args.length = 2*fs.length then
    return fun {_} tail => {
      body := .seq (.setBuffer (storeExpr fs args)) tail.body
      closes := by
        intro port' d s env ks vs mem r vals h sc inside
        obtain ⟨rfl,ready⟩ := inside
        let saved := Kont.next tail.body::ks
        let next := {s with memory := mem}
        let operation := storeExpr fs args
        have after : Ready src next := ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
        have enter : d.step (machine s env ks (.eval (.seq (.setBuffer operation) tail.body))) =
            some (machine s env saved (.eval (.setBuffer operation)),[]) := liveStep r rfl
        have begin : d.step (machine s env saved (.eval (.setBuffer operation))) =
            some (machine s env (.setBuffer::saved) (.eval operation),[]) := liveStep r rfl
        have write : d.step (machine s env (.setBuffer::saved) (.values [Bytes.snapshot mem])) =
            some (machine next env saved (.values [.unit]),[]) := by
          apply liveStep r
          change some (machine {s with memory := ⟨mem.data.toList.toArray⟩} env saved (.values [.unit]),[]) = _
          simp [next]
        have resume : d.step (machine next env saved (.values [.unit])) =
            some (machine next env ks (.eval tail.body),[]) := liveStep after rfl
        have eval := store_eval (d := d) r h ok.1 ok.2.1 ok.2.2 (.setBuffer::saved)
        exact Loops.prepend (after.raw pc vs).live
          ((Silent.one enter).then ((Silent.one begin).then (eval.then
            ((Silent.one write).then (Silent.one resume)))))
          (tail.closes d next env ks vs after vals sc ready) }
  else none

def resume {src pc slots port} (s : Suffix src pc slots .initial (.resume port)) :
    Region src pc slots port where
  body := s.body
  closes := fun d st env ks vs r vals sc valid =>
    s.closes d st env ks vs st.memory r vals .initial sc ⟨rfl,valid⟩

/-- A literal contributes a fixed byte prefix; address-width shifts expose
    a 160-bit field. A whole word need not denote a numeric ABI parameter. -/
def field (f : MemoryPresentation.PackedHash.Field) : Field :=
  match f.operand with
  | .shifted _ 20 _ => .address
  | .shifted _ width _ => .uint (8*width)
  | .word _ => .uint 256
  | .literal _ => .fixed f.width

def layout (p : MemoryPresentation.PackedHash.Packet) : List Field :=
  p.fields.map field

end Decompiler.High.Flow.Packed
