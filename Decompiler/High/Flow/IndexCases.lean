import Decompiler.High.Flow.ZeroBranch
import Decompiler.High.Flow.ByteValues

/-! A branch for every possible bounded index specializes a table lookup.
    The index expression is paid and evaluated once, even for a large table. -/
namespace Decompiler.High.Flow.IndexCases
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

def test (e : Expr) (v : UInt256) : Expr := .apply "==" [] [e,.literal (.uint v)]

theorem select {doc src s env e value ks} (r : Ready src s)
    (read : Bytes.Eval doc s env e (.uint value)) (v : UInt256) (yes no : Expr) :
    Silent doc (machine s env ks (.eval (.branch (test e v) yes no)))
      (machine s env ks (.eval (if value = v then yes else no))) := by
  let k := Kont.choose yes no
  let t := Target.prim "==" []
  have enter : doc.step (machine s env ks (.eval (.branch (test e v) yes no))) =
      some (machine s env (k::ks) (.eval (test e v)),[]) := liveStep r rfl
  have start : doc.step (machine s env (k::ks) (.eval (test e v))) =
      some (machine s env (k::ks) (.args t [] [e,.literal (.uint v)]),[]) := liveStep r rfl
  have lit : Bytes.Eval doc s env (.literal (.uint v)) (.uint v) :=
    fun _ => Silent.one (liveStep r rfl)
  have compare : doc.step (machine s env (k::ks) (.args t [.uint v,.uint value] [])) =
      some (machine s env (k::ks) (.values [.boolean (value == v)]),[]) := liveStep r rfl
  have finish : doc.step (machine s env (k::ks) (.values [.boolean (value == v)])) =
      some (machine s env ks (.eval (if value = v then yes else no)),[]) := by
    apply liveStep r
    change some (machine s env ks (.eval (if (value == v) then yes else no)),[]) = _
    simp
  exact (Silent.one enter).then ((Silent.one start).then ((evalArg r r read).then
    ((evalArg r r lit).then ((Silent.one compare).then (Silent.one finish)))))

structure Arm (src : ByteArray) (pc : UInt256) (rest : List Arg) (port : Option Port) where
  index : UInt256
  region : Region src pc (.literal index::rest) port

private def casesOf {src pc rest port} (e : Expr) : List (Arm src pc rest port) → Expr
  | [] => .literal .unit
  | a::as => if as.isEmpty then a.region.body
    else .branch (test e a.index) a.region.body (casesOf e as)

private theorem choose {src pc rest port doc s env e value ks} (r : Ready src s)
    (read : Bytes.Eval doc s env e (.uint value)) (arms : List (Arm src pc rest port))
    (mem : value ∈ arms.map Arm.index) :
    ∃ a : Arm src pc rest port, a.index = value ∧
      Silent doc (machine s env ks (.eval (casesOf e arms)))
        (machine s env ks (.eval a.region.body)) := by
  induction arms with
  | nil => contradiction
  | cons a as ih =>
    rw [casesOf]
    split
    · rename_i last
      have empty := List.isEmpty_iff.mp last
      subst as
      exact ⟨a,by simpa [eq_comm] using mem,0,.nil _⟩
    · have picked := select (ks := ks) r read a.index a.region.body (casesOf e as)
      by_cases eq : value = a.index
      · rw [ite_eq_left eq] at picked
        exact ⟨a,eq.symm,picked⟩
      · rw [ite_eq_right eq] at picked
        obtain ⟨arm,ok,tail⟩ := ih (by simpa [eq] using mem)
        exact ⟨arm,ok,picked.then tail⟩

/-- The bounds are established by the actual producer (MOD, AND, etc.).
    A finite covering list selects an already-checked literal continuation.
    All comparisons with that name take place silently in the same state. -/
def bounded {src pc rest port} (id hi : Nat)
    (arms : List (Arm src pc rest port))
    (all : arms.map Arm.index = (List.range hi).map UInt256.ofNat) :
    Region src pc (.bounded id 0 hi::rest) port where
  body := casesOf (.var id) arms
  closes := by
    intro doc s env ks vs r vals sc inside
    rw [arguments_cons] at vals
    cases av : Arg.word env (.bounded id 0 hi) <;> simp [av] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v ws
    subst vs
    have mem : v ∈ arms.map Arm.index := by
      rw [all]
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Arg.bounded_word.mp av).2.2,by
        unfold UInt256.ofNat UInt256.toNat; simp⟩
    obtain ⟨arm,eq,chosen⟩ := choose (doc := doc) (ks := ks) r (Bytes.word r av) arms mem
    have target : arguments env (.literal arm.index::rest) = some (v::ws) := by
      rw [arguments_cons,rv,eq]; rfl
    have tail := arm.region.closes doc _ _ _ _ r target sc inside
    rcases Open.aligned _ _ tail with (⟨n,last,t,arrived⟩|done)|⟨es,l,h,lo,high,next⟩
    · obtain ⟨k,steps⟩ := chosen.then (show Silent doc _ _ from ⟨n,t⟩)
      exact Open.boundary ⟨k,last,steps,arrived⟩
    · exact (Bool.false_ne_true ((r.raw pc _).live.symm.trans done.1)).elim
    · exact Open.join lo (chosen.finish high) next

end Decompiler.High.Flow.IndexCases
