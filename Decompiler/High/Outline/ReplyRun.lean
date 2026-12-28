import Decompiler.High.Outline.ReplySize
import Decompiler.High.Outline.ReplyBuffer

/-!
The caller updates its own memory directly. The pure callee constructs
successive byte strings in locals and installs the final image on return.
These combinators hide only completed, immutable binding scopes.
-/
namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify DecompilerBase.Structured

abbrev Result := State → List Scalar → List Scalar → Prop

def Together (s : State) (x y : Locals) (e f : EvmLang.High.Expr) (Q : Result) : Prop :=
  ∀ {d d' : Document} {buf : ByteArray} {pc : UInt256} {a b : List Kont} {R : Machine → Machine → Prop},
    s.isDone = false → s.callStack = [] →
    (∀ {t : State} {vs ws : List Scalar}, t.isDone = false → t.callStack = [] → Q t vs ws →
      Pair d d' R (machine t x a (.values vs)) (machine (held t buf pc) y b (.values ws))) →
    Pair d d' R (machine s x a (.eval e)) (machine (held s buf pc) y b (.eval f))

def Word (P : State → Scalar → Prop) : Result := fun t vs ws =>
  ∃ w, vs = [w] ∧ ws = [w] ∧ P t w

def Image (P : State → Prop) : Result := fun t vs ws =>
  vs = [.unit] ∧ ws = [contents t.memory] ∧ P t

def Done (n ptr : UInt256) : Result := fun t vs ws =>
  vs = [.uint n,.uint ptr] ∧ ws = [.uint n,.uint ptr,contents t.memory]

variable {d d' : Document} {s : State} {x y : Locals} {a b : List Kont}
  {e f u v : EvmLang.High.Expr} {i j : Nat} {Q : Result} {buf : ByteArray} {pc : UInt256}

theorem silentStep {c : Control} {m : Machine}
    (live : s.isDone = false) (one : transition d (machine s x a c) = some (m,[])) :
    Silent d (machine s x a c) m := .one ((step_live live).trans one)

private theorem push (i : Nat) (v : Scalar) (live : s.isDone = false) :
    Silent d (machine s x (.bind [some i] u::a) (.values [v]))
      (machine s ((i,v)::x) (.pop 1::a) (.eval u)) := by
  cases v <;> exact silentStep live rfl

theorem Together.bind {P : State → Scalar → Prop} (first : Together s x y e f (Word P))
    (body : ∀ {t w}, P t w → Together t ((i,w)::x) ((j,w)::y) u v Q) :
    Together s x y (localBind i e u) (localBind j f v) Q := by
  intro d d' buf pc a b R live top after
  apply before (silentStep live rfl) (silentStep (s := held s buf pc) live rfl)
  apply first live top
  rintro t _ _ active empty ⟨w,rfl,rfl,ok⟩
  apply before (push i w active) (push (s := held t buf pc) j w active)
  apply body ok active empty
  intro r vs ws running clear out
  exact before (silentStep running rfl) (silentStep (s := held r buf pc) running rfl) (after running clear out)

/-- The new local holds exactly the committed image. The old source
    writes Unit to the sequence continuation and creates no local. -/
theorem Together.store {P : State → Prop} (first : Together s x y e f (Image P))
    (body : ∀ {t}, P t → Together t x ((j,contents t.memory)::y) u v Q) :
    Together s x y (.seq e u) (localBind j f v) Q := by
  intro d d' buf pc a b R live top after
  apply before (silentStep live rfl) (silentStep (s := held s buf pc) live rfl)
  apply first live top
  rintro t _ _ active empty ⟨rfl,rfl,ok⟩
  apply before (silentStep active rfl) (push (s := held t buf pc) j (contents t.memory) active)
  apply body ok active empty
  intro r vs ws running clear out
  exact before ⟨0,.nil _⟩ (silentStep (s := held r buf pc) running rfl) (after running clear out)

/-- The second and later size samples are replaced by an explicit
    two-gas charge followed by a read of the saved size. -/
theorem sizeLocal {n : UInt256} (same : UInt256.ofNat s.returnData.size = n)
    (saved : y.lookup 0 = some (.uint n)) :
    Together s x y size (.meter [.fixed 2] (.var 0))
      (Word fun t w => t.memory = s.memory ∧ t.returnData = s.returnData ∧ w = .uint n) := by
  intro d d' buf pc a b R live top after
  apply paidSize live top
  intro t active clear mem reply
  rw [same]
  have load : Silent d' (machine (held t buf pc) y b (.eval (.var 0)))
      (machine (held t buf pc) y b (.values [.uint n])) := by
    apply silentStep (s := held t buf pc) active
    change (do let w ← y.lookup 0
               some (machine (held t buf pc) y b (.values [w]),[])) = _
    rw [saved]; rfl
  exact before ⟨0,.nil _⟩ load (after active clear ⟨_,rfl,rfl,mem,reply,rfl⟩)

end Decompiler.High.Outline.ReplyBuffer
