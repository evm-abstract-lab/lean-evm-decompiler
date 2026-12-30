import Decompiler.High.Outline.ReplyFees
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

private def sample : Option (List Nat) → Expr
  | none => lengthRead
  | some ns => .meter (fixed ns) lengthRead

/-- The source performs another native read and installs a local.
    Its target pays the same two gas before the next operation, even
    when that payment is the first unaffordable one. -/
private theorem sampleStep {R : Machine → Machine → Prop} {n : UInt256}
    (prior : Option (List Nat)) (same : UInt256.ofNat s.returnData.size = n)
    (live : s.isDone = false) (top : s.callStack = [])
    (next : ∀ {t : State}, t.isDone = false → t.callStack = [] → t.memory = s.memory →
      t.returnData = s.returnData → Pair d d' R (machine t x a (.values [.uint n]))
        (machine (held t buf pc) y b (.eval e))) :
    Pair d d' R (machine s x a (.eval (sample prior)))
      (machine (held s buf pc) y b (.eval (.meter (fixed (prior.getD []) ++ [.fixed 2]) e))) := by
  cases prior with
  | none =>
    subst n
    exact paidSize live top next
  | some ns =>
    apply Bills.prepend (more := [.fixed 2]) (.fixed ns) live top
    intro t active clear mem data
    apply paidSize active clear
    rw [show UInt256.ofNat t.returnData.size = n by rw [data,same]]
    exact fun open' empty bytes reply => next open' empty (bytes.trans mem) (reply.trans data)

/-- A repeated size followed by a write becomes the write alone.
    The old size local and the helper's new image are both removed on
    return. The next read can reuse the length only if the write proved
    that the physical return data was preserved. -/
theorem Together.sampleStore {n : UInt256} (prior : Option (List Nat))
    (same : UInt256.ofNat s.returnData.size = n)
    (first : ∀ {t : State}, t.memory = s.memory → t.returnData = s.returnData →
      Together t ((i,.uint n)::x) y e f (Image fun z => z.returnData = t.returnData))
    (body : ∀ {t : State}, t.returnData = s.returnData →
      Together t ((i,.uint n)::x) ((j,contents t.memory)::y) u v Q) :
    Together s x y (localBind i (sample prior) (.seq e u))
      (localBind j (.meter (fixed (prior.getD []) ++ [.fixed 2]) f) v) Q := by
  intro d d' buf pc a b R live top after
  apply before (silentStep live rfl) (silentStep (s := held s buf pc) live rfl)
  apply sampleStep prior same live top
  intro t active clear mem data
  apply before ((push i (.uint n) active).then (silentStep active rfl)) ⟨0,.nil _⟩
  apply first mem data active clear
  rintro z _ _ ready empty ⟨rfl,rfl,reply⟩
  apply before (silentStep ready rfl) (push (s := held z buf pc) j (contents z.memory) ready)
  apply body (reply.trans data) ready empty
  intro r vs ws running done result
  exact before (silentStep running rfl) (silentStep (s := held r buf pc) running rfl)
    (after running done result)

/-- The last sample originally preceded the destination calculation.
    Retain that order and both original source scopes, with just the
    destination scope on the helper side. -/
theorem Together.sampleBind {n : UInt256} {k : Nat} {P : State → Scalar → Prop}
    (same : UInt256.ofNat s.returnData.size = n)
    (first : ∀ {t : State}, t.memory = s.memory → t.returnData = s.returnData →
      Together t ((i,.uint n)::x) y e f (Word P))
    (body : ∀ {t w}, P t w → Together t ((j,w)::(i,.uint n)::x) ((k,w)::y) u v Q) :
    Together s x y (localBind i lengthRead (localBind j e u))
      (localBind k (.meter [.fixed 2] f) v) Q := by
  intro d d' buf pc a b R live top after
  apply before (silentStep live rfl) (silentStep (s := held s buf pc) live rfl)
  apply sampleStep none same live top
  intro t active clear mem data
  apply before ((push i (.uint n) active).then (silentStep active rfl)) ⟨0,.nil _⟩
  apply first mem data active clear
  rintro z _ _ ready empty ⟨w,rfl,rfl,result⟩
  apply before (push j w ready) (push (s := held z buf pc) k w ready)
  apply body result ready empty
  intro r vs ws running done delivered
  exact before ((silentStep running rfl).then (silentStep running rfl))
    (silentStep (s := held r buf pc) running rfl) (after running done delivered)

end Decompiler.High.Outline.ReplyBuffer
