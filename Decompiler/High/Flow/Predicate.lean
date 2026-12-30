import Decompiler.High.Flow.Branch
import Decompiler.High.Flow.ZeroBranch

/-!
A comparison whose word is consumed by a branch can remain a Boolean.
Only the checked, straight-line suffix may use the result. A DUP, another
consumer or a computed destination normally ends this rule. A retained
Boolean can instead specialize each outgoing stack to its precise value. The original
checkpoints still run in order, even when a test is inverted several times.
-/
namespace Decompiler.High.Flow.Predicate
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Row)
open Dispatcher (Valid)

private def carry {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

private theorem carry_read {env rest ws} (save : Bool) (v : UInt256) (ok : arguments env rest = some ws) :
    arguments env (carry save (.literal v) rest) = some (carry save v ws) := by
  cases save <;> simp [carry,arguments_cons,Arg.word,ok]

private def bit (b : Bool) : UInt256 := if b then 1 else 0

private inductive Comparison where
  | eq | lt | gt

private def Comparison.op : Comparison → Operation
  | .eq => .EQ | .lt => .LT | .gt => .GT

private def Comparison.symbol : Comparison → Bool → String
  | .eq, false => "==" | .eq, true => "!="
  | .lt, false => "<"  | .lt, true => ">="
  | .gt, false => ">"  | .gt, true => "<="

private def Comparison.flag : Comparison → UInt256 → UInt256 → Bool
  | .eq, x, y => x == y
  | .lt, x, y => decide (x < y)
  | .gt, x, y => decide (x > y)

private theorem eqWord (x y : UInt256) : x.eq y = bit (x == y) := by
  by_cases h : x = y
  · subst y; simp [UInt256.eq,bit]; rfl
  · have ne : x.toNat ≠ y.toNat := by
      intro eq; apply h; cases x; cases y; exact congrArg UInt256.mk (Fin.ext eq)
    simp [UInt256.eq,bit,h,ne]; rfl

private theorem choose {doc src s env ks a b x y} (r : Ready src s)
    (left : Arg.word env a = some x) (right : Arg.word env b = some y)
    (cmp : Comparison) (neg : Bool) (yes no : Expr) :
    Silent doc (machine s env ks (.eval (.branch (.apply (cmp.symbol neg) [] [a.expr,b.expr]) yes no)))
      (machine s env ks (.eval (if (if neg then !(cmp.flag x y) else cmp.flag x y) then yes else no))) := by
  let k := Kont.choose yes no
  let test := Expr.apply (cmp.symbol neg) [] [a.expr,b.expr]
  let flag := if neg then !(cmp.flag x y) else cmp.flag x y
  have enter : doc.step (machine s env ks (.eval (.branch test yes no))) =
      some (machine s env (k::ks) (.eval test),[]) := liveStep r rfl
  have args : arguments env [a,b] = some [x,y] := by rw [arguments_cons,arguments_cons,left,right]; rfl
  have compare : doc.step (machine s env (k::ks) (.args (.prim (cmp.symbol neg) []) [.uint y,.uint x] [])) =
      some (machine s env (k::ks) (.values [.boolean flag]),[]) := by
    apply liveStep r
    cases cmp <;> cases neg <;> try rfl
    · have le : (!decide (x < y)) = decide (y ≤ x) := by
        change (!decide (x.toNat < y.toNat)) = decide (y.toNat ≤ x.toNat)
        rw [← decide_not]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,Nat.not_lt]
      dsimp only [flag,Comparison.flag,if_true]; rw [le]; rfl
    · have le : (!decide (x > y)) = decide (x ≤ y) := by
        change (!decide (y.toNat < x.toNat)) = decide (x.toNat ≤ y.toNat)
        rw [← decide_not]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,Nat.not_lt]
      dsimp only [flag,Comparison.flag,if_true]; rw [le]; rfl
  have pick : doc.step (machine s env (k::ks) (.values [.boolean flag])) =
      some (machine s env ks (.eval (if flag then yes else no)),[]) := liveStep r rfl
  exact (Silent.one enter).then ((primArgs (d := doc) (ks := k::ks) r (cmp.symbol neg) args).then
    ((Silent.one compare).then (Silent.one pick)))

/-- Indexed by the last consumed PC. The only instructions between
    the producer and the literal transfer are Boolean inversions. -/
private inductive Suffix (src : ByteArray) : UInt256 → Type where
  | branch {pc} (site : ZeroBranch.Site src pc) : Suffix src pc
  | save {pc} (dup : Valid src (pc+1) (.Dup ⟨0⟩) none) (site : ZeroBranch.Site src (pc+1)) : Suffix src pc
  | label {pc} (site : Valid src (pc+1) .JUMPDEST none) (tail : Suffix src (pc+1)) : Suffix src pc
  | invert {pc} (site : Valid src (pc+1) .ISZERO none) (tail : Suffix src (pc+1)) : Suffix src pc

namespace Suffix

private def scan {src} (graph : SourceInfo src) (pc : UInt256) : Nat → Option (Suffix src pc)
  | 0 => none
  | fuel+1 => do
    if src[(pc+1).toNat]? == some 0x15 then
      if h : Valid src (pc+1) .ISZERO none then
        return .invert h (← scan graph (pc+1) fuel)
      else none
    else if src[(pc+1).toNat]? == some 0x80 then
      if h : Valid src (pc+1) (.Dup ⟨0⟩) none then
        return .save h (← ZeroBranch.site? graph (pc+1))
      else none
    else if src[(pc+1).toNat]? == some 0x5b then
      if h : Valid src (pc+1) .JUMPDEST none then
        return .label h (← scan graph (pc+1) fuel)
      else none
    else return .branch (← ZeroBranch.site? graph pc)

private def keeps {src pc} : Suffix src pc → Bool
  | .branch _ => false
  | .save .. => true
  | .label _ tail | .invert _ tail => tail.keeps

private def addr {src pc} : Suffix src pc → UInt256
  | .branch b | .save _ b => b.addr
  | .label _ tail | .invert _ tail => tail.addr

private def jumpPC {src pc} : Suffix src pc → UInt256
  | .branch b | .save _ b => b.jumpPC
  | .label _ tail | .invert _ tail => tail.jumpPC

private def negated {src pc} : Suffix src pc → Bool
  | .branch _ | .save .. => false
  | .label _ tail => tail.negated
  | .invert _ tail => !tail.negated

private def rows {src pc} : Suffix src pc → List Row
  | .branch b => [sourceRow src (pc+1) (.Push b.push)]
  | .save _ b => [sourceRow src (pc+1) (.Dup ⟨0⟩),sourceRow src (pc+1+1) (.Push b.push)]
  | .label _ tail => sourceRow src (pc+1) .JUMPDEST :: tail.rows
  | .invert _ tail => sourceRow src (pc+1) .ISZERO :: tail.rows

private def body {src pc} (test yes no : Expr) : Suffix src pc → Expr
  | .branch b => .meter [.fixed (Gas.baseCost .Osaka (.Push b.push))]
      (.meter [.fixed 10] (.branch test yes no))
  | .save _ b => .meter [.fixed 3] (.meter [.fixed (Gas.baseCost .Osaka (.Push b.push))]
      (.meter [.fixed 10] (.branch test yes no)))
  | .label _ tail => .meter [.fixed 1] (tail.body test yes no)
  | .invert _ tail => .meter [.fixed 3] (tail.body test yes no)

private theorem finish {src pc} (b : ZeroBranch.Site src pc) {d s env ks ws cut} (r : Ready src s)
    (size : List.length ws + 2 ≤ 1024) (flag : Bool) (test yes no : Expr)
    (select : ∀ t, Ready src t → Silent d (machine t env ks (.eval (.branch test yes no)))
      (machine t env ks (.eval (if flag then yes else no))))
    (endAt : ∀ t, Ready src t → Open d cut (raw t (if flag then b.addr else b.jumpPC+1) ws)
      (machine t env ks (.eval (if flag then yes else no)))) :
    Open d cut (raw s (pc+1) (bit flag::ws)) (machine s env ks (.eval (body test yes no (.branch b)))) := by
  let p := Gas.baseCost .Osaka (.Push b.push)
  let r₁ := r.deduct p
  let r₂ := r₁.deduct 10
  refine ZeroBranch.advance r b.literal (by change ws.length+1+1 ≤ 1024; omega)
    (fun _ _ => rfl) b.jumpPC (b.addr::bit flag::ws)
    (paidPush b.push _ b.addr (b.width+1) (by simp [b.positive]) _ _ _) ⟨0,.nil _⟩ ?_
  refine ZeroBranch.advance r₁ b.branch (by change ws.length+1+1+0 ≤ 1024+2; omega)
    (fun _ _ => rfl) (if flag then b.addr else b.jumpPC+1) ws ?_ (select _ r₂) ?_
  · intro paid
    have valid : Decode.isValidJumpDest s.executionEnv.code b.addr.toNat = true := r.code ▸ b.target
    cases flag <;> simp only [callOperation,stepF.stackMemFlow,State.consumeGas,raw,deduct,bit,
      Bool.false_eq_true,if_true,if_false,valid] <;> rfl
  · exact endAt _ r₂
private theorem run {src pc} (seq : Suffix src pc) {d s env ks ws cut} (r : Ready src s)
    (size : List.length ws + 2 + seq.keeps.toNat ≤ 1024) (flag : Bool) (test yes no : Expr)
    (select : ∀ t, Ready src t →
      Silent d (machine t env ks (.eval (.branch test yes no)))
        (machine t env ks (.eval (if (if seq.negated then !flag else flag) then yes else no))))
    (taken : ∀ t, Ready src t → Open d cut (raw t seq.addr (carry seq.keeps 1 ws)) (machine t env ks (.eval yes)))
    (fall : ∀ t, Ready src t → Open d cut (raw t (seq.jumpPC+1) (carry seq.keeps 0 ws)) (machine t env ks (.eval no))) :
    Open d cut (raw s (pc+1) (bit flag::ws)) (machine s env ks (.eval (seq.body test yes no))) := by
  induction seq generalizing s flag with
  | @invert pc site tail ih =>
    refine ZeroBranch.advance r site (by change ws.length+1+1 ≤ 1024+1; omega)
      (fun _ _ => rfl) (pc+1+1) (bit (!flag)::ws) (fun _ => by cases flag <;> rfl)
      ⟨0,.nil _⟩ ?_
    apply ih (r.deduct 3) size (!flag) _ taken fall
    intro t live
    specialize select t live
    cases h : tail.negated <;> cases flag <;> simp [negated,h] at select ⊢ <;> exact select
  | @branch pc b =>
    exact finish b r size flag test yes no select (by
      intro t live; cases flag
      · exact fall t live
      · exact taken t live)
  | @label pc site tail ih =>
    refine ZeroBranch.advance r site (by change ws.length+1+0 ≤ 1024+0; omega)
      (fun _ _ => rfl) (pc+1+1) (bit flag::ws) (fun _ => rfl) ⟨0,.nil _⟩ ?_
    exact ih (r.deduct 1) size flag select taken fall
  | @save pc dup b =>
    change ws.length+2+1 ≤ 1024 at size
    refine ZeroBranch.advance r dup (by change ws.length+1+2 ≤ 1024+1; omega)
      (fun _ _ => rfl) (pc+1+1) (bit flag::bit flag::ws) (fun _ => rfl) ⟨0,.nil _⟩ ?_
    refine finish b (r.deduct 3) (by change ws.length+1+2 ≤ 1024; omega) flag test yes no select ?_
    intro t live; cases flag
    · exact fall t live
    · exact taken t live

end Suffix

private def binary {src pc} (tail : Suffix src pc) (cmp : Comparison)
    (a b : Arg) (rest : List Arg) (site : Valid src pc cmp.op none)
    (room : rest.length+2+tail.keeps.toNat ≤ 1024) : Decision src pc (a::b::rest) where
  addr := tail.addr
  jumpPC := tail.jumpPC
  yesArgs := carry tail.keeps (.literal 1) rest
  noArgs := carry tail.keeps (.literal 0) rest
  leading := sourceRow src pc cmp.op :: tail.rows
  header yes no := .meter [.fixed 3]
    (tail.body (.apply (cmp.symbol tail.negated) [] [a.expr,b.expr]) yes no)
  opens := by
    intro d s env ks vs cut r vals yes no taken fall
    rw [arguments_cons,arguments_cons] at vals
    cases va : a.word env <;> simp [va] at vals
    cases vb : b.word env <;> simp [vb] at vals
    cases vr : arguments env rest <;> simp [vr] at vals
    rename_i x y ws
    subst vs
    have size : ws.length+2+tail.keeps.toNat ≤ 1024 := argLength vr ▸ room
    have next := Suffix.run (ks := ks) tail (r.deduct 3) size (cmp.flag x y)
      (.apply (cmp.symbol tail.negated) [] [a.expr,b.expr]) yes no
      (fun _ live => choose live va vb cmp tail.negated yes no)
      (fun _ live => taken _ _ live (carry_read tail.keeps 1 vr)) (fun _ live => fall _ _ live (carry_read tail.keeps 0 vr))
    have eq := eqWord x y
    have lt : x.lt y = bit (decide (x < y)) := by simp [bit,UInt256.lt]; rfl
    have gt : x.gt y = bit (decide (x > y)) := by simp [bit,UInt256.gt]; rfl
    cases cmp
    · refine ZeroBranch.advance r site (by change ws.length+1+1+1 ≤ 1024+2; omega)
        (fun _ _ => rfl) (pc+1) (bit (x == y)::ws) ?_ ⟨0,.nil _⟩ next
      intro paid; rw [← eq]; rfl
    · refine ZeroBranch.advance r site (by change ws.length+1+1+1 ≤ 1024+2; omega)
        (fun _ _ => rfl) (pc+1) (bit (decide (x < y))::ws) ?_ ⟨0,.nil _⟩ next
      intro paid; rw [← lt]; rfl
    · refine ZeroBranch.advance r site (by change ws.length+1+1+1 ≤ 1024+2; omega)
        (fun _ _ => rfl) (pc+1) (bit (decide (x > y))::ws) ?_ ⟨0,.nil _⟩ next
      intro paid; rw [← gt]; rfl

private def zero {src pc} (tail : Suffix src pc) (a : Arg) (rest : List Arg)
    (site : Valid src pc .ISZERO none) (room : rest.length+2+tail.keeps.toNat ≤ 1024) :
    Decision src pc (a::rest) where
  addr := tail.addr
  jumpPC := tail.jumpPC
  yesArgs := carry tail.keeps (.literal 1) rest
  noArgs := carry tail.keeps (.literal 0) rest
  leading := sourceRow src pc .ISZERO :: tail.rows
  header yes no := .meter [.fixed 3]
    (tail.body (.apply (Comparison.eq.symbol tail.negated) [] [a.expr,.literal (.uint 0)]) yes no)
  opens := by
    intro d s env ks vs cut r vals yes no taken fall
    rw [arguments_cons] at vals
    cases va : a.word env <;> simp [va] at vals
    cases vr : arguments env rest <;> simp [vr] at vals
    rename_i x ws
    subst vs
    have size : ws.length+2+tail.keeps.toNat ≤ 1024 := argLength vr ▸ room
    refine ZeroBranch.advance r site (by change ws.length+1+1 ≤ 1024+1; omega)
      (fun _ _ => rfl) (pc+1) (bit (x == 0)::ws) ?_ ⟨0,.nil _⟩ ?_
    · intro paid; rw [← eqWord]; rfl
    · exact Suffix.run tail (r.deduct 3) size (x == 0) _ yes no
        (fun _ live => choose live va (b := .literal 0) (y := 0) rfl .eq tail.negated yes no)
        (fun _ live => taken _ _ live (carry_read tail.keeps 1 vr)) (fun _ live => fall _ _ live (carry_read tail.keeps 0 vr))

/-- Keep ordinary constant folding and the stronger retained-alias rule.
    Lookahead limits only the size of one fused comparison. -/
def recognize {src} (graph : SourceInfo src) (pc : UInt256) (op : Operation) (slots : List Arg) :
    Option (Decision src pc slots) := do
  match op with
  | .ISZERO =>
    match h : slots with
    | a::rest =>
      guard a.binding.isSome
      guard (!(rest.head? == some a && (ZeroBranch.at? graph pc).isSome))
      let tail ← Suffix.scan graph pc 32
      if ok : Valid src pc .ISZERO none ∧ rest.length+2+tail.keeps.toNat ≤ 1024 then
        return h ▸ zero tail a rest ok.1 ok.2
      else none
    | _ => none
  | _ =>
    let cmp ← match op with
      | .EQ => some Comparison.eq | .LT => some .lt | .GT => some .gt | _ => none
    match h : slots with
    | a::b::rest =>
      guard (a.binding.isSome || b.binding.isSome)
      let tail ← Suffix.scan graph pc 32
      if ok : Valid src pc cmp.op none ∧ rest.length+2+tail.keeps.toNat ≤ 1024 then
        return h ▸ binary tail cmp a b rest ok.1 ok.2
      else none
    | _ => none

end Decompiler.High.Flow.Predicate
