import Decompiler.High.Outline.Outputs

/-!
The capture list is explicit. Require every argument to exist on entry,
even if the first attempted price would already halt. Function-local
numbers are independent of the names at different call sites.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

def initial (ns : List Nat) : Names := ⟨ns.zip (List.range' 1 ns.length),0,1+ns.length,true⟩

def capturedEnv (ns : List Nat) (vs : List Scalar) (mem : ByteArray) : Locals :=
  (0,contents mem)::(List.range' 1 ns.length).zip vs

variable {q : Scope} {x y : Locals} {m : ByteArray} {ns : List Nat}

private theorem indexed {args : List Nat} {values : List Scalar}
    (ok : select x args = some values) (base a b : Nat)
    (lookup : (args.zip (List.range' base args.length)).lookup a = some b) :
    base ≤ b ∧ b < base+args.length ∧
      ∃ val, x.lookup a = some val ∧ ((List.range' base args.length).zip values).lookup b = some val := by
  induction args generalizing values base with
  | nil => contradiction
  | cons i rest ih =>
    rw [select_cons] at ok
    cases get : x.lookup i <;> cases more : select x rest <;> simp [get,more] at ok
    subst values
    simp only [List.length_cons,List.range'_succ,List.zip_cons_cons,List.lookup] at lookup ⊢
    by_cases hit : a = i
    · subst a
      simp at lookup
      subst b
      exact ⟨Nat.le_refl _,by omega,_,get,by simp⟩
    · rw [beq_eq_false_iff_ne.mpr hit] at lookup
      obtain ⟨lo,hi,val,word,bound⟩ := ih more (base+1) lookup
      exact ⟨by omega,by omega,val,word,by rw [beq_eq_false_iff_ne.mpr (show b ≠ base by omega)]; exact bound⟩

def scalarNames (ns : List Nat) : Names := ⟨ns.zip (List.range' 0 ns.length),0,ns.length,false⟩

def scalarEnv (ns : List Nat) (vs : List Scalar) : Locals :=
  (List.range' 0 ns.length).zip vs

/-- A call always has a first argument carrying its local charges.
    When the block never reads the incoming image, the first live
    word fills that slot directly. -/
inductive Parameters where
  | buffered (tail : List Nat)
  | words (first : Nat) (tail : List Nat)

namespace Parameters

def ofList (image : Bool) : List Nat → Parameters
  | [] => .buffered []
  | n::ns => if image then .buffered (n::ns) else .words n ns

def first : Parameters → Expr
  | .buffered _ => .buffer
  | .words n _ => .var n

def others : Parameters → List Nat
  | .buffered ns | .words _ ns => ns

def inputs : Parameters → List Nat
  | .buffered ns => ns
  | .words n ns => n::ns

def root : Parameters → Names
  | .buffered ns => initial ns
  | .words n ns => scalarNames (n::ns)

def indices (p : Parameters) := 0 :: List.range' 1 p.others.length

def signature (p : Parameters) : List (Nat × Ty) :=
  let head : Ty := match p with | .buffered _ => .bytes | .words .. => .number
  (0,head) :: (List.range' 1 p.others.length).map fun n => (n,.number)

end Parameters

theorem scalarReads {values : List Scalar} (read : select x ns = some values) :
    Reads (scalarNames ns) x (scalarEnv ns values) := by
  intro i j get
  obtain ⟨_,hi,v,first,second⟩ := indexed read 0 i j get
  rw [Nat.zero_add] at hi
  exact ⟨hi,v,first,second⟩

theorem initial_matches {values : List Scalar} (mem : ByteArray) (read : select x ns = some values) :
    Matches (initial ns) x (capturedEnv ns values mem) mem where
  buffer := by simp [capturedEnv,initial]
  bound := by simp [initial]; omega
  lookup := by
    intro i j get
    obtain ⟨lo,hi,v,first,second⟩ := indexed read 1 i j get
    refine ⟨hi,v,first,?_⟩
    simpa [List.lookup,capturedEnv,beq_eq_false_iff_ne.mpr (show j ≠ 0 by omega)] using second

theorem capture (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (h : q.agree x y) (known : ∀ n ∈ ns, q.visible n = true) :
    ∃ values, select x ns = some values ∧ select y ns = some values := by
  induction ns with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons i rest ih =>
    obtain ⟨here,keep⟩ := List.forall_mem_cons.mp known
    obtain ⟨val,a,b⟩ := captured (Scope.tracks_table active) clean h here
    obtain ⟨vs,left,right⟩ := ih keep
    exact ⟨val::vs,by rw [select_cons,a,left]; rfl,by rw [select_cons,b,right]; rfl⟩

end Decompiler.High.Outline
