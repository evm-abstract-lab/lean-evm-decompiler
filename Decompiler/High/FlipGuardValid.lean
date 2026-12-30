import Decompiler.High.FlipGuard
import Decompiler.High.Publication

/-!
Changing the orientation of a conditional preserves the result of the
reference type checker. Reuse an existing witness after the whole-document
rewrite without inferring the body or the declarations again.
-/
namespace Decompiler.High.FlipGuard
open EvmLang EvmLang.High DecompilerBase.Structured
open private EvmLang.High.inferArgs from EvmLang.Check
open private signatures original from Decompiler.High.FlipGuard

private def boolean (test : Option (List Ty)) := test.any (· == [.boolean])

private def merge (left right : Option (List Ty)) : Option (List Ty) := do
  let a ← left
  let b ← right
  guard (a.isEmpty || b.isEmpty || a == b)
  return if a.isEmpty then b else a

/-- Never has no normal result and contributes the other arm's type.
    Reject an ill-typed arm even if its peer always terminates. -/
private theorem merge_comm (left right : Option (List Ty)) :
    merge left right = merge right left := by
  rcases left with _|a <;> rcases right with _|b <;> try rfl
  rcases a with _|⟨a,as⟩ <;> rcases b with _|⟨b,bs⟩ <;> try rfl
  letI : LawfulBEq Ty := {
    eq_of_beq := by intro x y eq; cases x <;> cases y <;> first | rfl | contradiction
    rfl := by intro x; cases x <;> rfl }
  by_cases same : a::as = b::bs
  · rw [same]
  · simp [merge,guard,same,Ne.symm same]
    rfl

private theorem branch (ctx : Context) (c a b : Expr) :
    infer ctx (.branch c a b) =
      if boolean (infer ctx c) then merge (infer ctx a) (infer ctx b) else none := by
  rw [infer]
  cases infer ctx c with
  | none => rfl
  | some ts =>
    by_cases hit : ts == [.boolean] <;> simp [boolean,guard,merge,hit]

private theorem negate (ctx : Context) (v : Expr) :
    boolean (infer ctx (.apply "!" [] [v])) = boolean (infer ctx v) := by
  rw [infer,EvmLang.High.inferArgs]
  cases infer ctx v with
  | none => rfl
  | some ts =>
    cases ts with
    | nil => rfl
    | cons ty rest => cases ty <;> cases rest <;> rfl

/-- A direct comparison uses the same two input types after inversion.
    For all other shapes, a logical negation accepts exactly the original
    branch's required singleton boolean, including in a pure function. -/
private theorem reverse_boolean (ctx : Context) (c : Expr) :
    boolean (infer ctx (reverseTest (rewrite c))) = boolean (infer ctx (rewrite c)) := by
  unfold reverseTest
  cases hit : inverseTest? (rewrite c) with
  | none => exact negate ctx _
  | some t =>
    obtain ⟨op,alt,l,r,found,rfl,rfl⟩ := original hit
    obtain ⟨_,left,right⟩ := signatures found
    have sig : signature ctx.effectful alt [] = signature ctx.effectful op [] := by
      rw [signature,signature,left,right]
    change boolean (infer ctx (.apply alt [] [rewrite l,rewrite r])) =
      boolean (infer ctx (.apply op [] [rewrite l,rewrite r]))
    rw [infer,infer,sig]

private theorem empty_eq (es : List Expr) : (rewriteList es).isEmpty = es.isEmpty := by
  cases es <;> rfl

mutual
/-- Preserve every normal type tuple, Never and type-checking failure. -/
theorem infer_eq (ctx : Context) (e : Expr) : infer ctx (rewrite e) = infer ctx e := by
  cases e <;> rw [rewrite] <;> try rfl
  case branch c a b =>
    split
    · rw [branch,branch,reverse_boolean,merge_comm]
      simp only [infer_eq]
    · simp only [branch,infer_eq]
  all_goals simp only [infer,infer_eq,inferArgs_eq,empty_eq]
termination_by structural e

private theorem inferArgs_eq (ctx : Context) (es : List Expr) :
    EvmLang.High.inferArgs ctx (rewriteList es) = EvmLang.High.inferArgs ctx es := by
  cases es with
  | nil => rfl
  | cons v vs => simp only [rewriteList,EvmLang.High.inferArgs,infer_eq,inferArgs_eq]
termination_by structural es
end

theorem declarations_eq (sigs : Signatures) (fs : List Func) :
    declarations sigs (functions fs) = declarations sigs fs := by
  induction fs generalizing sigs with
  | nil => rfl
  | cons f fs ih =>
    change declarations sigs (function f::functions fs) = _
    simp only [declarations,function,infer_eq,ih]
    rfl

theorem valid_eq (d : Document) : (document d).valid = d.valid := by
  simp only [Document.valid,document,declarations_eq,infer_eq]

private theorem cast_isSome {u v : Bool} (eq : u = v) (known : Option (PLift (u = true))) :
    (cast (congrArg (fun b => Option (PLift (b = true))) eq) known).isSome = known.isSome := by
  cases eq
  rfl

/-- Preserve the optional proof as-is. Missing evidence still requires
    the normal publication check. -/
@[inline] def publishTyped {e : Evidence} (known : Publication.Typed e) : Publication.Typed (publish e) :=
  cast (congrArg (fun b => Option (PLift (b = true))) (valid_eq e.document).symm) known

theorem publishTyped_isSome {e : Evidence} (known : Publication.Typed e) :
    (publishTyped known).isSome = known.isSome :=
  cast_isSome (valid_eq e.document).symm known

end Decompiler.High.FlipGuard
