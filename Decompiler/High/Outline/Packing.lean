import Decompiler.High.Outline.Return

/-!
Factor a fixed byte prefix followed by one word. Only the word is
passed to the helper. The selector remains part of the definition.
The original RETURN or REVERT and all its prices stay at the caller.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

structure Packing where
  name : String
  bytes : Octets
  word : UInt256

namespace Packing

def parse? : Expr → Option Packing
  | .apply action [] [.apply "++" [] [.literal (.bytes bytes),
      .apply "pack_bytes" [.uint 256] [.literal (.uint n)]]] =>
    if action == "return" || action == "revert" then some ⟨action,bytes,n⟩ else none
  | _ => none

def term (bytes : Octets) (arg : Expr) :=
  Expr.apply "++" [] [.literal (.bytes bytes),.apply "pack_bytes" [.uint 256] [arg]]

def declaration (id : Nat) (bytes : Octets) : Func :=
  ⟨id,[(0,.number)],[.bytes],term bytes (.var 0)⟩

def source (p : Packing) := Expr.apply p.name [] [term p.bytes (.literal (.uint p.word))]

def replacement (p : Packing) (id : Nat) :=
  Expr.apply p.name [] [.invoke id [.literal (.uint p.word)]]

private theorem enter {d : Document} {s : State} (live : s.isDone = false)
    (env : Locals) (ks : List Kont) (p : Packing) (id : Nat)
    (found : d.functions.find? (·.name == id) = some (declaration id p.bytes)) :
    Silent d (machine s env ks (.eval (.invoke id [.literal (.uint p.word)])))
      (machine s [(0,.uint p.word)] (.restore env::ks) (.eval (term p.bytes (.var 0)))) := by
  let v := Scalar.uint p.word
  let k := Kont.collect (.fn id) [] []
  have a : d.step (machine s env ks (.eval (.invoke id [.literal v]))) =
      some (machine s env ks (.args (.fn id) [] [.literal v]),[]) := by rw [step_live live]; rfl
  have b : d.step (machine s env ks (.args (.fn id) [] [.literal v])) =
      some (machine s env (k::ks) (.eval (.literal v)),[]) := by rw [step_live live]; rfl
  have c : d.step (machine s env (k::ks) (.eval (.literal v))) =
      some (machine s env (k::ks) (.values [v]),[]) := by rw [step_live live]; rfl
  have e : d.step (machine s env (k::ks) (.values [v])) =
      some (machine s env ks (.args (.fn id) [v] []),[]) := by rw [step_live live]; rfl
  have f : d.step (machine s env ks (.args (.fn id) [v] [])) =
      some (machine s [(0,v)] (.restore env::ks) (.eval (term p.bytes (.var 0))),[]) := by
    rw [step_live live]
    change (do
      let g ← d.functions.find? (fun (f : Func) => f.name == id)
      guard (g.params.length == [v].length)
      let args := (g.params.map Prod.fst).zip [v]
      some (machine s args (.restore env::ks) (.eval g.body),[])) = _
    rw [found]; rfl
  exact (Silent.one a).then ((Silent.one b).then ((Silent.one c).then ((Silent.one e).then (.one f))))

/-- The equal computations may both be partial. In that case we exhibit
    the old stuck state, just as for an ordinary extracted value. No
    assumption on the bytes, incoming machine, or gas balance is used. -/
theorem share {q : Scope} (p : Packing) (id : Nat) (endAt : unaryOutput p.name [] = false)
    (found : q.table.find? (·.name == id) = some (declaration id p.bytes)) (u v : Expr) :
    Fragment q q p.source (p.replacement id) u v where
  statement := by simp [source,boundary,endAt]
  runs := by
    intro d d' table s live x y _ a b pre _
    let t := Target.prim p.name []
    let k := Kont.collect t [] []
    let word := Scalar.uint p.word
    let old := term p.bytes (.literal word)
    let fn := term p.bytes (.var 0)
    let env : Locals := [(0,word)]
    let call := Expr.invoke id [.literal word]
    have a₁ : d.step (machine s x a (.eval p.source)) =
        some (machine s x a (.args t [] [old]),[]) := by rw [step_live live]; rfl
    have a₂ : d.step (machine s x a (.args t [] [old])) =
        some (machine s x (k::a) (.eval old),[]) := by rw [step_live live]; rfl
    have b₁ : d'.step (Prepared s y b (p.replacement id) pre) =
        some (machine s y b (.args t [] [call]),[]) := by cases pre <;> rw [Prepared] <;> exact (step_live live).trans rfl
    have b₂ : d'.step (machine s y b (.args t [] [call])) =
        some (machine s y (k::b) (.eval call),[]) := by rw [step_live live]; rfl
    have invoked : Silent d' (machine s y (k::b) (.eval call))
        (machine s env (.restore y::k::b) (.eval fn)) :=
      enter live y (k::b) p id (by rw [← table]; exact found)
    have left := evaluate (d := d) (limit := 0) x (k::a) live old (by rfl)
    have right := evaluate (d := d') (limit := 1) env (.restore y::k::b) live fn (by rfl)
    have eq : compute x old = compute env fn := by rfl
    rw [eq] at left
    have paired : Pair d d' (Resume q q x y a b u v)
        (machine s x (k::a) (.eval old)) (machine s y (k::b) (.eval call)) := by
      cases result : compute env fn with
      | none =>
        rw [result] at left
        obtain ⟨_,path,active,bad⟩ := left
        exact ⟨_,_,path,⟨0,.nil _⟩,active,live,.stuck bad⟩
      | some val =>
        rw [result] at left right
        have ret := returnFrom (x := env) (y := y) (d := d') (a := k::b) live [val] 0
        exact ⟨_,_,left,invoked.then (Silent.then right ret),live,live,
          .success (.operand (.same q))⟩
    obtain ⟨_,_,⟨_,xs⟩,⟨_,ys⟩,out⟩ := paired
    exact ⟨_,_,⟨_,Steps.cons a₁ (.cons a₂ xs)⟩,⟨_,Steps.cons b₁ (.cons b₂ ys)⟩,out⟩

end Packing
end Decompiler.High.Outline
