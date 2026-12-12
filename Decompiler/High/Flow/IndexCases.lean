import Decompiler.High.Flow.ZeroBranch
import Decompiler.High.Flow.ByteValues

/-! A branch for every possible remainder specializes a bounded table
    lookup. Each arm is independently checked at its actual stack value. -/
namespace Decompiler.High.Flow.IndexCases
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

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
      · rw [if_pos eq] at picked
        exact ⟨a,eq.symm,picked⟩
      · rw [if_neg eq] at picked
        obtain ⟨arm,ok,tail⟩ := ih (by simpa [eq] using mem)
        exact ⟨arm,ok,picked.then tail⟩

private def remainder (a : Arg) (n : UInt256) : Expr :=
  .apply "%" [] [a.expr,.literal (.uint n)]

private theorem evaluated {src doc s env a value} (r : Ready src s)
    (read : Arg.word env a = some value) (n : UInt256) :
    Bytes.Eval doc s env (remainder a n) (.uint (value % n)) := by
  intro ks
  have args : arguments env [a,.literal n] = some [value,n] := by rw [arguments_cons,read]; rfl
  exact (primArgs (d := doc) (ks := ks) r "%" args).then (Silent.one (liveStep r rfl))

private theorem covered (value n : UInt256) (positive : 0 < n.toNat) :
    value % n ∈ (List.range n.toNat).map UInt256.ofNat := by
  have less : (value % n).toNat < n.toNat := by
    change (UInt256.mod value n).toNat < n.toNat
    rw [UInt256.mod,if_neg (show n.val.val ≠ 0 from Nat.ne_of_gt positive)]
    exact Nat.mod_lt _ positive
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr less,by unfold UInt256.ofNat UInt256.toNat; simp⟩

def lift {src pc rest port} (a : Arg) (n : UInt256)
    (arms : List (Arm src (pc+1) rest port))
    (site : Valid src pc .MOD none) (room : rest.length+1 ≤ 1024)
    (positive : 0 < n.toNat) (all : arms.map Arm.index = (List.range n.toNat).map UInt256.ofNat) :
    Region src pc (a::.literal n::rest) port where
  body := .meter [.fixed 5] (casesOf (remainder a n) arms)
  closes := by
    intro doc s env ks vs r vals sc inside
    rw [arguments_cons,arguments_cons] at vals
    cases av : a.word env <;> simp [av,show Arg.word env (.literal n) = some n from rfl] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v ws
    subst vs
    have size : ws.length + 1 ≤ 1024 := argLength rv ▸ room
    have live := r.deduct 5
    have mem : v % n ∈ arms.map Arm.index := by rw [all]; exact covered _ _ positive
    obtain ⟨arm,eq,chosen⟩ := choose (doc := doc) (ks := ks) live (evaluated live av n) arms mem
    refine ZeroBranch.advance r site (by change ws.length+1+1+1 ≤ 1024+2; omega)
      (fun _ _ => rfl) (pc+1) (v%n::ws) (fun _ => rfl) chosen ?_
    have target : arguments env (.literal arm.index::rest) = some (v%n::ws) := by
      rw [arguments_cons,rv,eq]; rfl
    exact arm.region.closes doc _ _ _ _ live target sc inside

end Decompiler.High.Flow.IndexCases
