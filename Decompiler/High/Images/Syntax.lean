import Decompiler.High.Images.Operand

/-!
Pass a returned byte image directly to its next consumer. Only a closed
callee whose code cannot read or write frame memory is eligible. Its
ordinary prices, private loops and assignments still execute.
-/
namespace Decompiler.High.Images
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify

mutual
/-- The callee cannot observe the current frame image. A fee depends on
    operands and the gas state, including activeWords, not on memory.data. -/
def privateBody : Expr → Bool
  | .buffer | .setBuffer _ | .invoke .. => false
  | .literal _ | .var _ | .nextIter => true
  | .meter _ a | .assign _ a | .loop _ a | .exitLoop a => privateBody a
  | .bind _ _ a b | .seq a b | .andThen a b | .orElse a b | .whileDo a b
  | .forIn _ a b | .builder _ a b => privateBody a && privateBody b
  | .branch a b c => privateBody a && privateBody b && privateBody c
  | .tuple es => privateList es
  | .apply op fs es => (pureTypes op fs).isSome && privateList es
termination_by structural e => e

def privateList : List Expr → Bool
  | [] => true
  | e::es => privateBody e && privateList es
termination_by structural es => es
end

/-- The consumer either produces the next image directly, or binds a
    group of results and immediately installs the selected result. -/
inductive Install where
  | direct
  | tuple (names : List (Option Nat)) (slot : Nat)

def Install.use : Install → Expr → Expr → Expr
  | .direct, e, u => .seq (.setBuffer e) u
  | .tuple ns k, e, u => .bind false ns e (.seq (.setBuffer (.var k)) u)

def Install.frames : Install → Expr → List Kont → List Kont
  | .direct, u, a => .setBuffer :: .next u :: a
  | .tuple ns k, u, a => .bind ns (.seq (.setBuffer (.var k)) u) :: a

structure Site (d : Document) where
  image : Nat
  dest : Install
  id : Nat
  fees : List Fee
  args : List Expr
  func : Func
  found : d.functions.find? (·.name == id) = some func
  localOnly : privateBody func.body = true
  simpleArgs : admissibleList false 65536 args = true

def Site.apply {d : Document} (p : Site d) (image : Expr) :=
  Expr.invoke p.id (.meter p.fees image :: p.args)

def Site.source {d : Document} (p : Site d) (u : Expr) :=
  Expr.seq (.setBuffer (.var p.image)) (p.dest.use (p.apply .buffer) u)

def Site.target {d : Document} (p : Site d) (v : Expr) :=
  p.dest.use (p.apply (.var p.image)) v

abbrev Allowed (h : Bool) (e : Expr) := h = true → privateBody e = true
abbrev Arguments (h : Bool) (es : List Expr) := h = true → privateList es = true

def Trusted (h : Bool) : Target → Prop
  | .tuple => True
  | .prim op fs => h = true → (pureTypes op fs).isSome = true
  | .fn _ => h = false

/-- While a private image is pending the body is unchanged. Only the
    message itself can contain the certified handoff. -/
inductive Edit (d : Document) : Bool → Expr → Expr → Prop where
  | same {h e} : Allowed h e → Edit d h e e
  | bind {h w ns a a' b b'} : Edit d h a a' → Edit d h b b' →
      Edit d h (.bind w ns a b) (.bind w ns a' b')
  | seq {h a a' b b'} : Edit d h a a' → Edit d h b b' →
      Edit d h (.seq a b) (.seq a' b')
  | branch {h c c' a a' b b'} : Edit d h c c' → Edit d h a a' → Edit d h b b' →
      Edit d h (.branch c a b) (.branch c' a' b')
  | loop {h ks e e'} : Edit d h e e' → Edit d h (.loop ks e) (.loop ks e')
  | whileDo {h c c' body body'} : Edit d h c c' → Edit d h body body' →
      Edit d h (.whileDo c body) (.whileDo c' body')
  | meter {h fs e e'} : Edit d h e e' → Edit d h (.meter fs e) (.meter fs e')
  | feed {u v} (p : Site d) : Edit d false u v → Edit d false (p.source u) (p.target v)
  | update {u v n e f fs} : Operand.Same n e f → Edit d false u v →
      Edit d false (.seq (.setBuffer (.var n)) (.seq (.meter fs (.setBuffer e)) u))
        (.seq (.meter fs (.setBuffer f)) v)

theorem Edit.refl (d : Document) (e : Expr) : Edit d false e e :=
  .same (by intro h; contradiction)

end Decompiler.High.Images
