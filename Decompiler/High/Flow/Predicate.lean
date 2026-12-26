import Decompiler.High.Flow.SmallConstants
import Decompiler.High.Flow.BranchFacts
import Decompiler.High.Flow.Branch
import Decompiler.High.Flow.Message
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
open SmallConstants (compactArg compactArg_eval)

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

/-- A comparison also constrains the copies of its operands that remain
    live on the selected edge. The upper endpoint is exclusive. -/
private def edgeBound (cmp : Comparison) (truth : Bool) (a : Arg) : Nat × Nat :=
  let (lo,hi) := Bounds.interval a
  match cmp,truth with
  | .lt,true => (0,hi-1)
  | .lt,false => (lo,UInt256.size)
  | .gt,true => (lo+1,UInt256.size)
  | .gt,false => (0,hi)
  | .eq,true => (lo,hi)
  | .eq,false =>
    if hi ≤ 1 then (1,UInt256.size)
    else if lo ≥ UInt256.size-1 then (0,UInt256.size-1)
    else (0,UInt256.size)

private theorem edge_valid {env b x y truth} (cmp : Comparison)
    (vb : Arg.word env b = some y) (test : cmp.flag x y = truth) :
    (edgeBound cmp truth b).1 ≤ x.toNat ∧ x.toNat < (edgeBound cmp truth b).2 := by
  have small := Bounds.within vb
  have left : x.toNat < UInt256.size := x.val.isLt
  have right : y.toNat < UInt256.size := y.val.isLt
  have inj : x.toNat = y.toNat → x = y := by
    intro h; cases x; cases y; exact congrArg UInt256.mk (Fin.ext h)
  cases cmp <;> cases truth
  · have ne : x.toNat ≠ y.toNat := fun h => by simp [Comparison.flag,inj h] at test
    simp only [edgeBound]
    split <;> try split
    all_goals dsimp only <;> omega
  · have same : x = y := by simpa [Comparison.flag] using test
    subst x; exact small
  · have h : ¬ x.toNat < y.toNat := of_decide_eq_false test
    change (Bounds.interval b).1 ≤ x.toNat ∧ x.toNat < UInt256.size
    omega
  · have h : x.toNat < y.toNat := of_decide_eq_true test
    change 0 ≤ x.toNat ∧ x.toNat < (Bounds.interval b).2 - 1
    omega
  · have h : ¬ x.toNat > y.toNat := of_decide_eq_false test
    change 0 ≤ x.toNat ∧ x.toNat < (Bounds.interval b).2
    omega
  · have h : x.toNat > y.toNat := of_decide_eq_true test
    change (Bounds.interval b).1+1 ≤ x.toNat ∧ x.toNat < UInt256.size
    omega

private def exchange : Comparison → Comparison
  | .lt => .gt | .gt => .lt | .eq => .eq

private theorem flips (cmp : Comparison) (x y : UInt256) :
    (exchange cmp).flag y x = cmp.flag x y := by
  cases cmp <;> try rfl
  apply Bool.eq_iff_iff.mpr
  change ((y == x) = true ↔ (x == y) = true)
  rw [beq_iff_eq,beq_iff_eq,eq_comm]

open BranchFacts

private def update (old new : Arg) (args : List Arg) : List Arg :=
  if old == new || !args.contains old then args else args.map fun v => if v = old then new else v

private theorem update_words {env old new v args ws} (a : Arg.word env old = some v)
    (b : Arg.word env new = some v) (ok : arguments env args = some ws) :
    arguments env (update old new args) = some ws := by
  unfold update
  split
  · exact ok
  rw [arguments,List.mapM_map]
  have eq : (Arg.word env ∘ fun x => if x = old then new else x) = Arg.word env := by
    funext x
    by_cases same : x = old
    · subst x; simp [a,b]
    · simp [same]
  rw [eq]
  exact ok

/-- JUMPI consumes the word itself. In particular, the nonzero arm
    does not imply that the original value was one. -/
def word {src pc addr c rest} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = true) :
    Decision src pc (.literal addr::c::rest) :=
  if !rest.contains c then Decision.ofWord site cap target else
  Decision.ofWordWith site cap target (update c (tighten c (1,UInt256.size)) rest)
    (update c (tighten c (0,1)) rest)
    (fun {_ _ v} kept read nz =>
      update_words read (tight read ⟨Nat.pos_of_ne_zero nz,v.val.isLt⟩) kept)
    (fun kept read => update_words read (tight read ⟨Nat.zero_le _,Nat.lt_succ_self 0⟩) kept)

private def refineArgs (cmp : Comparison) (a b : Arg) (truth : Bool) (args : List Arg) : List Arg :=
  let left := tighten a (edgeBound cmp truth b)
  let right := tighten b (edgeBound (exchange cmp) truth a)
  update b right (update a left args)

private theorem refine_words {env a b x y rest ws truth} {cmp : Comparison}
    (va : Arg.word env a = some x) (vb : Arg.word env b = some y) (test : cmp.flag x y = truth)
    (input : arguments env rest = some ws) :
    arguments env (refineArgs cmp a b truth rest) = some ws :=
  update_words vb (tight vb (edge_valid (exchange cmp) va ((flips cmp x y).trans test)))
    (update_words va (tight va (edge_valid cmp vb test)) input)

private theorem eqWord (x y : UInt256) : x.eq y = bit (x == y) := by
  by_cases h : x = y
  · subst y; simp [UInt256.eq,bit]; rfl
  · have ne : x.toNat ≠ y.toNat := by
      intro eq; apply h; cases x; cases y; exact congrArg UInt256.mk (Fin.ext eq)
    simp [UInt256.eq,bit,h,ne]; rfl

private theorem compared {doc src s env a b x y} (r : Ready src s)
    (left : Arg.word env a = some x) (right : Arg.word env b = some y)
    (cmp : Comparison) (neg : Bool) :
    Bytes.Eval doc s env (.apply (cmp.symbol neg) [] [compactArg a,compactArg b])
      (.boolean (if neg then !(cmp.flag x y) else cmp.flag x y)) := by
  apply Bytes.binary r (compactArg_eval r left) (compactArg_eval r right)
  cases cmp <;> cases neg <;> try rfl
  · have le : (!decide (x < y)) = decide (y ≤ x) := by
      change (!decide (x.toNat < y.toNat)) = decide (y.toNat ≤ x.toNat)
      rw [← decide_not]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,Nat.not_lt]
    dsimp only [Comparison.flag,if_true]; rw [le]; rfl
  · have le : (!decide (x > y)) = decide (x ≤ y) := by
      change (!decide (y.toNat < x.toNat)) = decide (x.toNat ≤ y.toNat)
      rw [← decide_not]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,Nat.not_lt]
    dsimp only [Comparison.flag,if_true]; rw [le]; rfl

private theorem choose {doc src s env ks a b x y} (r : Ready src s)
    (left : Arg.word env a = some x) (right : Arg.word env b = some y)
    (cmp : Comparison) (neg : Bool) (yes no : Expr) :
    Silent doc (machine s env ks (.eval (.branch (.apply (cmp.symbol neg) [] [compactArg a,compactArg b]) yes no)))
      (machine s env ks (.eval (if (if neg then !(cmp.flag x y) else cmp.flag x y) then yes else no))) := by
  let k := Kont.choose yes no
  let test := Expr.apply (cmp.symbol neg) [] [compactArg a,compactArg b]
  let flag := if neg then !(cmp.flag x y) else cmp.flag x y
  have enter : doc.step (machine s env ks (.eval (.branch test yes no))) =
      some (machine s env (k::ks) (.eval test),[]) := liveStep r rfl
  have pick : doc.step (machine s env (k::ks) (.values [.boolean flag])) =
      some (machine s env ks (.eval (if flag then yes else no)),[]) := liveStep r rfl
  exact (Silent.one enter).then ((compared r left right cmp neg _).then (Silent.one pick))

/-- Indexed by the last consumed PC. The only instructions between
    the producer and the literal transfer are Boolean inversions. -/
private inductive Suffix (src : ByteArray) : UInt256 → Type where
  | branch {pc} (site : ZeroBranch.Site src pc) : Suffix src pc
  | save {pc} (dup : Valid src (pc+1) (.Dup ⟨0⟩) none) (site : ZeroBranch.Site src (pc+1)) : Suffix src pc
  | savedBeforeNot {pc} (dup : Valid src (pc+1) (.Dup ⟨0⟩) none)
      (inv : Valid src (pc+1+1) .ISZERO none) (site : ZeroBranch.Site src (pc+1+1)) : Suffix src pc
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
        if inv : Valid src (pc+1+1) .ISZERO none then
          return .savedBeforeNot h inv (← ZeroBranch.site? graph (pc+1+1))
        return .save h (← ZeroBranch.site? graph (pc+1))
      else none
    else if src[(pc+1).toNat]? == some 0x5b then
      if h : Valid src (pc+1) .JUMPDEST none then
        return .label h (← scan graph (pc+1) fuel)
      else none
    else return .branch (← ZeroBranch.site? graph pc)

private def keeps {src pc} : Suffix src pc → Bool
  | .branch _ => false
  | .save .. | .savedBeforeNot .. => true
  | .label _ tail | .invert _ tail => tail.keeps

private def addr {src pc} : Suffix src pc → UInt256
  | .branch b | .save _ b | .savedBeforeNot _ _ b => b.addr
  | .label _ tail | .invert _ tail => tail.addr

private def jumpPC {src pc} : Suffix src pc → UInt256
  | .branch b | .save _ b | .savedBeforeNot _ _ b => b.jumpPC
  | .label _ tail | .invert _ tail => tail.jumpPC

private def negated {src pc} : Suffix src pc → Bool
  | .branch _ | .save .. => false
  | .savedBeforeNot .. => true
  | .label _ tail => tail.negated
  | .invert _ tail => !tail.negated

/-- DUP1 before the final ISZERO preserves the opposite of the tested
    bit. Earlier inversions change the predicate but not this relation. -/
private def retained {src pc} (taken : Bool) : Suffix src pc → UInt256
  | .savedBeforeNot .. => bit (!taken)
  | .label _ tail | .invert _ tail => retained taken tail
  | _ => bit taken

private def rows {src pc} : Suffix src pc → List Row
  | .branch b => [sourceRow src (pc+1) (.Push b.push)]
  | .save _ b => [sourceRow src (pc+1) (.Dup ⟨0⟩),sourceRow src (pc+1+1) (.Push b.push)]
  | .savedBeforeNot _ _ b => [sourceRow src (pc+1) (.Dup ⟨0⟩),sourceRow src (pc+1+1) .ISZERO,
      sourceRow src (pc+1+1+1) (.Push b.push)]
  | .label _ tail => sourceRow src (pc+1) .JUMPDEST :: tail.rows
  | .invert _ tail => sourceRow src (pc+1) .ISZERO :: tail.rows

private def body {src pc} (test yes no : Expr) : Suffix src pc → Expr
  | .branch b => prependFee (.fixed (Gas.baseCost .Osaka (.Push b.push)))
      (prependFee (.fixed 10) (.branch test yes no))
  | .save _ b => prependFee (.fixed 3) (prependFee (.fixed (Gas.baseCost .Osaka (.Push b.push)))
      (prependFee (.fixed 10) (.branch test yes no)))
  | .savedBeforeNot _ _ b => prependFee (.fixed 3) (prependFee (.fixed 3)
      (prependFee (.fixed (Gas.baseCost .Osaka (.Push b.push))) (prependFee (.fixed 10) (.branch test yes no))))
  | .label _ tail => prependFee (.fixed 1) (tail.body test yes no)
  | .invert _ tail => prependFee (.fixed 3) (tail.body test yes no)

private theorem finishValue {src pc} (b : ZeroBranch.Site src pc) {d s env ks ws cut} (r : Ready src s)
    (size : List.length ws + 2 ≤ 1024) (flag : Bool) (word : UInt256)
    (zero : word.toNat = 0 ↔ flag = false) (test yes no : Expr)
    (select : ∀ t, Ready src t → Silent d (machine t env ks (.eval (.branch test yes no)))
      (machine t env ks (.eval (if flag then yes else no))))
    (endAt : ∀ t, Ready src t → Open d cut (raw t (if flag then b.addr else b.jumpPC+1) ws)
      (machine t env ks (.eval (if flag then yes else no)))) :
    Open d cut (raw s (pc+1) (word::ws)) (machine s env ks (.eval (body test yes no (.branch b)))) := by
  let p := Gas.baseCost .Osaka (.Push b.push)
  let r₁ := r.deduct p
  let r₂ := r₁.deduct 10
  refine ZeroBranch.advance r b.literal (by change ws.length+1+1 ≤ 1024; omega)
    (fun _ _ => rfl) b.jumpPC (b.addr::word::ws)
    (paidPush b.push _ b.addr (b.width+1) (by simp [b.positive]) _ _ _) ⟨0,.nil _⟩ ?_
  refine ZeroBranch.advance r₁ b.branch (by change ws.length+1+1+0 ≤ 1024+2; omega)
    (fun _ _ => rfl) (if flag then b.addr else b.jumpPC+1) ws ?_ (select _ r₂) ?_
  · intro paid
    have valid : Decode.isValidJumpDest s.executionEnv.code b.addr.toNat = true := r.code ▸ b.target
    cases flag <;> simp only [callOperation,stepF.stackMemFlow,State.consumeGas,raw,deduct,zero,
      Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,valid] <;> rfl
  · exact endAt _ r₂

private theorem finish {src pc} (b : ZeroBranch.Site src pc) {d s env ks ws cut} (r : Ready src s)
    (size : List.length ws + 2 ≤ 1024) (flag : Bool) (test yes no : Expr)
    (select : ∀ t, Ready src t → Silent d (machine t env ks (.eval (.branch test yes no)))
      (machine t env ks (.eval (if flag then yes else no))))
    (endAt : ∀ t, Ready src t → Open d cut (raw t (if flag then b.addr else b.jumpPC+1) ws)
      (machine t env ks (.eval (if flag then yes else no)))) :
    Open d cut (raw s (pc+1) (bit flag::ws)) (machine s env ks (.eval (body test yes no (.branch b)))) :=
  finishValue b r size flag (bit flag) (by cases flag <;> decide) test yes no select endAt

private theorem runWith {src pc} (seq : Suffix src pc) {d s env ks ws cut} (r : Ready src s)
    (size : List.length ws + 2 + seq.keeps.toNat ≤ 1024) (flag : Bool) (test yes no : Expr)
    (select : ∀ t, Ready src t →
      Silent d (machine t env ks (.eval (.branch test yes no)))
        (machine t env ks (.eval (if (if seq.negated then !flag else flag) then yes else no))))
    (taken : ∀ t, Ready src t → flag = !seq.negated → Open d cut (raw t seq.addr (carry seq.keeps (seq.retained true) ws)) (machine t env ks (.eval yes)))
    (fall : ∀ t, Ready src t → flag = seq.negated → Open d cut (raw t (seq.jumpPC+1) (carry seq.keeps (seq.retained false) ws)) (machine t env ks (.eval no))) :
    Open d cut (raw s (pc+1) (bit flag::ws)) (machine s env ks (.eval (seq.body test yes no))) := by
  induction seq generalizing s flag with
  | @invert pc site tail ih =>
    refine ZeroBranch.advance r site (by change ws.length+1+1 ≤ 1024+1; omega)
      (fun _ _ => rfl) (pc+1+1) (bit (!flag)::ws) (fun _ => by cases flag <;> rfl)
      ⟨0,.nil _⟩ ?_
    refine ih (r.deduct 3) size (!flag) ?_ (fun t live h => taken t live ?_) (fun t live h => fall t live ?_)
    case refine_2 | refine_3 => cases e : tail.negated <;> cases flag <;> simp [negated,e] at h ⊢
    intro t live
    specialize select t live
    cases h : tail.negated <;> cases flag <;> simp [negated,h] at select ⊢ <;> exact select
  | @branch pc b =>
    exact finish b r size flag test yes no select (by
      intro t live; cases flag
      · exact fall t live rfl
      · exact taken t live rfl)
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
    · exact fall t live rfl
    · exact taken t live rfl
  | @savedBeforeNot pc dup inv b =>
    change ws.length+2+1 ≤ 1024 at size
    refine ZeroBranch.advance r dup (by change ws.length+1+2 ≤ 1024+1; omega)
      (fun _ _ => rfl) (pc+1+1) (bit flag::bit flag::ws) (fun _ => rfl) ⟨0,.nil _⟩ ?_
    refine ZeroBranch.advance (r.deduct 3) inv (by change ws.length+1+1+1 ≤ 1024+1; omega)
      (fun _ _ => rfl) (pc+1+1+1) (bit (!flag)::bit flag::ws)
      (fun _ => by cases flag <;> rfl) ⟨0,.nil _⟩ ?_
    refine finish b ((r.deduct 3).deduct 3) (by change ws.length+1+2 ≤ 1024; omega)
      (!flag) test yes no select ?_
    intro t live; cases flag
    · exact taken t live rfl
    · exact fall t live rfl

private theorem run {src pc} (seq : Suffix src pc) {d s env ks ws cut} (r : Ready src s)
    (size : List.length ws + 2 + seq.keeps.toNat ≤ 1024) (flag : Bool) (test yes no : Expr)
    (select : ∀ t, Ready src t →
      Silent d (machine t env ks (.eval (.branch test yes no)))
        (machine t env ks (.eval (if (if seq.negated then !flag else flag) then yes else no))))
    (taken : ∀ t, Ready src t → Open d cut (raw t seq.addr (carry seq.keeps (seq.retained true) ws)) (machine t env ks (.eval yes)))
    (fall : ∀ t, Ready src t → Open d cut (raw t (seq.jumpPC+1) (carry seq.keeps (seq.retained false) ws)) (machine t env ks (.eval no))) :
    Open d cut (raw s (pc+1) (bit flag::ws)) (machine s env ks (.eval (seq.body test yes no))) := by
  exact runWith seq r size flag test yes no select (fun t live _ => taken t live) (fun t live _ => fall t live)

end Suffix

private def binary {src pc} (tail : Suffix src pc) (cmp : Comparison)
    (a b : Arg) (rest : List Arg) (site : Valid src pc cmp.op none)
    (room : rest.length+2+tail.keeps.toNat ≤ 1024) : Decision src pc (a::b::rest) where
  addr := tail.addr
  jumpPC := tail.jumpPC
  yesArgs := carry tail.keeps (.literal (tail.retained true)) (refineArgs cmp a b (!tail.negated) rest)
  noArgs := carry tail.keeps (.literal (tail.retained false)) (refineArgs cmp a b tail.negated rest)
  leading := sourceRow src pc cmp.op :: tail.rows
  header yes no := prependFee (.fixed 3)
    (tail.body (.apply (cmp.symbol tail.negated) [] [compactArg a,compactArg b]) yes no)
  opens := by
    intro d s env ks vs cut r vals yes no taken fall
    rw [arguments_cons,arguments_cons] at vals
    cases va : a.word env <;> simp [va] at vals
    cases vb : b.word env <;> simp [vb] at vals
    cases vr : arguments env rest <;> simp [vr] at vals
    rename_i x y ws
    subst vs
    have size : ws.length+2+tail.keeps.toNat ≤ 1024 := argLength vr ▸ room
    have next := Suffix.runWith (ks := ks) tail (r.deduct 3) size (cmp.flag x y)
      (.apply (cmp.symbol tail.negated) [] [compactArg a,compactArg b]) yes no
      (fun _ live => choose live va vb cmp tail.negated yes no)
      (fun _ live h => taken _ _ live (carry_read tail.keeps (tail.retained true)
        (refine_words (cmp := cmp) va vb h vr)))
      (fun _ live h => fall _ _ live (carry_read tail.keeps (tail.retained false)
        (refine_words (cmp := cmp) va vb h vr)))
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
  yesArgs := carry tail.keeps (.literal (tail.retained true)) (refineArgs .eq a (.literal 0) (!tail.negated) rest)
  noArgs := carry tail.keeps (.literal (tail.retained false)) (refineArgs .eq a (.literal 0) tail.negated rest)
  leading := sourceRow src pc .ISZERO :: tail.rows
  header yes no := prependFee (.fixed 3)
    (tail.body (.apply (Comparison.eq.symbol tail.negated) [] [compactArg a,.literal (.uint 0)]) yes no)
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
    · exact Suffix.runWith tail (r.deduct 3) size (x == 0) _ yes no
        (fun _ live => choose live va (b := .literal 0) (y := 0) rfl .eq tail.negated yes no)
        (fun _ live h => taken _ _ live (carry_read tail.keeps (tail.retained true)
          (refine_words (cmp := .eq) va (b := .literal 0) (y := 0) rfl h vr)))
        (fun _ live h => fall _ _ live (carry_read tail.keeps (tail.retained false)
          (refine_words (cmp := .eq) va (b := .literal 0) (y := 0) rfl h vr)))

/-- A nonzero XOR or a nonzero modular difference is precisely
    inequality. This rule is for a direct consumer of the word. A saved
    arithmetic value must never be silently converted into a Boolean. -/
private inductive Difference where
  | xor | sub

private def Difference.op : Difference → Operation
  | .xor => .XOR | .sub => .SUB

private def Difference.apply : Difference → UInt256 → UInt256 → UInt256
  | .xor => UInt256.xor | .sub => UInt256.sub

private theorem Difference.zero (kind : Difference) (x y : UInt256) :
    (kind.apply x y).toNat = 0 ↔ x = y := by
  have same : x = y ↔ x.toNat = y.toNat := ⟨fun h => h ▸ rfl,fun h => congrArg UInt256.mk (Fin.ext h)⟩
  rw [same]
  have hx : x.toNat < UInt256.size := x.val.isLt
  have hy : y.toNat < UInt256.size := y.val.isLt
  cases kind with
  | sub =>
    change (UInt256.size-y.toNat+x.toNat) % UInt256.size = 0 ↔ _
    unfold UInt256.size at *
    omega
  | xor =>
    change (x.toNat ^^^ y.toNat) % UInt256.size = 0 ↔ _
    rw [UInt256.size,Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 256) hx hy)]
    constructor
    · intro h
      have cancel := congrArg (· ^^^ y.toNat) h
      simpa [Nat.xor_assoc] using cancel
    · intro h; rw [h,Nat.xor_self]

private def different {src pc} (jump : ZeroBranch.Site src pc) (kind : Difference)
    (a b : Arg) (rest : List Arg) (site : Valid src pc kind.op none)
    (room : rest.length+2 ≤ 1024) : Decision src pc (a::b::rest) where
  addr := jump.addr
  jumpPC := jump.jumpPC
  yesArgs := refineArgs .eq a b false rest
  noArgs := refineArgs .eq a b true rest
  leading := [sourceRow src pc kind.op,sourceRow src (pc+1) (.Push jump.push)]
  header yes no := prependFee (.fixed 3)
    (Suffix.body (.apply "!=" [] [compactArg a,compactArg b]) yes no (.branch jump))
  opens := by
    intro d s env ks vs cut r vals yes no taken fall
    rw [arguments_cons,arguments_cons] at vals
    cases va : a.word env <;> simp [va] at vals
    cases vb : b.word env <;> simp [vb] at vals
    cases vr : arguments env rest <;> simp [vr] at vals
    rename_i x y ws
    subst vs
    have size : ws.length+2 ≤ 1024 := argLength vr ▸ room
    have next := Suffix.finishValue (ks := ks) jump (r.deduct 3) size (!(x == y)) (kind.apply x y)
      (by simp [Difference.zero]) (.apply "!=" [] [compactArg a,compactArg b]) yes no
      (fun _ live => choose live va vb .eq true yes no) (by
        intro t live
        cases flag : (x == y)
        · exact taken t ws live (refine_words (cmp := .eq) va vb flag vr)
        · exact fall t ws live (refine_words (cmp := .eq) va vb flag vr))
    cases kind <;>
      exact ZeroBranch.advance r site (by change ws.length+1+1+1 ≤ 1024+2; omega)
        (fun _ _ => rfl) (pc+1) _ (fun _ => rfl) ⟨0,.nil _⟩ next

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
  | .XOR | .SUB =>
    match h : slots with
    | a::b::rest =>
      -- Leave x - x and x ^ x to the exact zero rule. Otherwise
      -- fusing the test would introduce a visibly impossible branch.
      guard (a != b && (a.binding.isSome || b.binding.isSome))
      let jump ← ZeroBranch.site? graph pc
      let kind := if op == .XOR then Difference.xor else Difference.sub
      if ok : Valid src pc kind.op none ∧ rest.length+2 ≤ 1024 then
        return h ▸ different jump kind a b rest ok.1 ok.2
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

/-- A consumed flag with no retained word. The caller supplies the
    Boolean expression and its evaluation in the actual lexical scope.
    Inversions and all source checkpoints remain in the checked suffix. -/
structure FlagBranch (src : ByteArray) (pc : UInt256) where
  addr : UInt256
  jumpPC : UInt256
  leading : List Row
  header : Expr → Expr → Expr → Expr
  opens : ∀ {d s env ks ws cut flag test yes no}, Ready src s → List.length ws + 2 ≤ 1024 →
    (∀ t, Ready src t → Bytes.Eval d t env test (.boolean flag)) →
    (∀ t, Ready src t → Open d cut (raw t addr ws) (machine t env ks (.eval yes))) →
    (∀ t, Ready src t → Open d cut (raw t (jumpPC+1) ws) (machine t env ks (.eval no))) →
    Open d cut (raw s (pc+1) ((if flag then 1 else 0)::ws))
      (machine s env ks (.eval (header test yes no)))

private def invertTest (neg : Bool) (e : Expr) : Expr :=
  if neg then .apply "!" [] [e] else e

private theorem pickTest {src d s env ks test flag} (r : Ready src s)
    (read : Bytes.Eval d s env test (.boolean flag)) (neg : Bool) (yes no : Expr) :
    Silent d (machine s env ks (.eval (.branch (invertTest neg test) yes no)))
      (machine s env ks (.eval (if (if neg then !flag else flag) then yes else no))) := by
  let k := Kont.choose yes no
  let v := if neg then !flag else flag
  have value : Bytes.Eval d s env (invertTest neg test) (.boolean v) := by
    cases neg
    · exact read
    · exact Bytes.unary r read rfl
  have start : d.step (machine s env ks (.eval (.branch (invertTest neg test) yes no))) =
      some (machine s env (k::ks) (.eval (invertTest neg test)),[]) := liveStep r rfl
  have choose : d.step (machine s env (k::ks) (.values [.boolean v])) =
      some (machine s env ks (.eval (if v then yes else no)),[]) := liveStep r rfl
  exact (Silent.one start).then ((value _).then (Silent.one choose))

def flagBranch? {src} (graph : SourceInfo src) (pc : UInt256) : Option (FlagBranch src pc) := do
  let tail ← Suffix.scan graph pc 4
  -- A label can be an enclosing loop or join, so do not fuse across it.
  guard (!tail.rows.any (·.opcode == 0x5b))
  if dropped : tail.keeps = false then
    return ⟨tail.addr,tail.jumpPC,tail.rows,fun e => tail.body (invertTest tail.negated e),by
      intro d s env ks ws cut flag test yes no r size eval taken fall
      exact tail.run r (by simpa [dropped] using size) flag _ _ _
        (fun t ready => pickTest ready (eval t ready) tail.negated yes no)
        (by simpa [carry,dropped] using taken) (by simpa [carry,dropped] using fall)⟩
  else none

/-- The call flag may be below obsolete arguments after a SWAP. Follow
    just the stack permutations and pops before its first consumer.
    Their proof can use a numeric view of the source stack while the
    actual target environment contains a Boolean. -/
private structure Cleanup (src : ByteArray) (pc : UInt256) (slots : List Arg) where
  last : UInt256
  result : List Arg
  rows : List Row
  header : Expr → Expr
  opens : ∀ {port d s env ks vs aliases} (sc : Scope src port d),
    Ready src s → arguments aliases slots = some vs → ∀ body,
    (∀ t ws, Ready src t → arguments aliases result = some ws →
      Open d sc.cut (raw t (last+1) ws) (machine t env ks (.eval body))) →
    Open d sc.cut (raw s (pc+1) vs) (machine s env ks (.eval (header body)))

private def Cleanup.before {src pc slots after op} (site : Valid src (pc+1) op none)
    (room : slots.length+op.pushArity ≤ 1024+op.popArity)
    (quiet : ∀ x y, operationEvents op x y = [])
    (execute : ∀ s env vs, Ready src s → arguments env slots = some vs →
      ∀ h : Gas.baseCost .Osaka op ≤ s.gasAvailable, ∃ ws,
        arguments env after = some ws ∧
        callOperation op (raw s (pc+1) vs) ((raw s (pc+1) vs).consumeGas _ h) none =
          .ok (raw (deduct s (Gas.baseCost .Osaka op)) (pc+1+1) ws))
    (tail : Cleanup src (pc+1) after) : Cleanup src pc slots where
  last := tail.last
  result := tail.result
  rows := sourceRow src (pc+1) op::tail.rows
  header e := meterFirst (.fixed (Gas.baseCost .Osaka op)) (tail.header e)
  opens := fun sc r vals body finish =>
    enterWiring site room quiet execute _ r vals sc (tail.header body) fun _ next =>
      tail.opens sc (r.deduct _) next body finish

private def cleanup? (src : ByteArray) (pc : UInt256) (slots : List Arg) :
    Nat → Option (Cleanup src pc slots)
  | 0 => none
  | fuel+1 => do
    match DecompilerBase.Formal.decode src (pc+1).toNat with
    | some (.Dup d,none) =>
      match found : slots[d.idx.val]? with
      | some x =>
        if ok : Valid src (pc+1) (.Dup d) none ∧
            slots.length+(Operation.Dup d).pushArity ≤ 1024+(Operation.Dup d).popArity then
          return Cleanup.before ok.1 ok.2 (fun _ _ => rfl) (dupStep d x found)
            (← cleanup? src (pc+1) (x::slots) fuel)
        else none
      | none => none
    | some (.Swap d,none) =>
      match found : slots.exchange 0 (d.idx.val+1) with
      | some next =>
        if ok : Valid src (pc+1) (.Swap d) none ∧
            slots.length+(Operation.Swap d).pushArity ≤ 1024+(Operation.Swap d).popArity then
          return Cleanup.before ok.1 ok.2 (fun _ _ => rfl) (swapStep d found) (← cleanup? src (pc+1) next fuel)
        else none
      | none => none
    | some (.StackMemFlow .POP,none) =>
      match h : slots with
      | x::rest =>
        if ok : Valid src (pc+1) .POP none ∧ rest.length ≤ 1024 then
          let t ← cleanup? src (pc+1) rest fuel
          return by
            subst slots
            exact Cleanup.before ok.1 (Nat.succ_le_succ ok.2) (fun _ _ => rfl) popStep t
        else none
      | _ => none
    | _ => return ⟨pc,slots,[],id,fun _ r vals _ finish => finish _ _ r vals⟩

/-- A typed call may have either guard polarity. Only a completely
    closed arm can be pulled out as the body of a guard. -/
structure CallGuard (src : ByteArray) (pc : UInt256) (rest : List Arg) (n : Nat) where
  addr : UInt256
  jumpPC : UInt256
  yesArgs : List Arg
  noArgs : List Arg
  leading : List Row
  header : Expr → Expr → Expr
  opens : ∀ {port d s env ks ws v} (sc : Scope src port d), Ready src s →
    arguments env rest = some ws → v = 0 ∨ v = 1 → ∀ yes no,
    let locals := (n,Scalar.boolean (v.toNat != 0))::env
    (∀ t ys, Ready src t → arguments locals yesArgs = some ys →
      Open d sc.cut (raw t addr ys) (machine t locals ks (.eval yes))) →
    (∀ t ys, Ready src t → arguments locals noArgs = some ys →
      Open d sc.cut (raw t (jumpPC+1) ys) (machine t locals ks (.eval no))) →
    Open d sc.cut (raw s (pc+1) (v::ws)) (machine s locals ks (.eval (header yes no)))

def CallGuard.lift {src pc rest n port} (guard : CallGuard src pc rest n)
    (safe : floor port ≤ n) (continueOnTrue : Bool)
    (yes : Region src guard.addr guard.yesArgs (if continueOnTrue then port else none))
    (no : Region src (guard.jumpPC+1) guard.noArgs (if continueOnTrue then none else port)) :
    Reply src (pc+1) rest port where
  id := some n
  body := if continueOnTrue then .seq (guard.header (.literal .unit) no.body) yes.body
    else .seq (guard.header yes.body (.literal .unit)) no.body
  resume := by
    intro d s env ks ws ready read v flag sc inside
    let locals : Locals := (n,.boolean (v.toNat != 0))::env
    let outer := Kont.pop 1::ks
    have live := (ready.raw (pc+1) (v::ws)).live
    have next : sc.valid locals outer := sc.push _ inside safe
    have enter (first tail : Expr) (follow : Open d sc.cut (raw s (pc+1) (v::ws))
        (machine s locals (.next tail::outer) (.eval first))) :
        Open d sc.cut (raw s (pc+1) (v::ws))
          (machine s env (.bind [some n,none] (.seq first tail)::ks) (.values (resultValues s v))) :=
      Open.before live (liveStep ready rfl) (Open.before live (liveStep ready rfl) follow)
    cases continueOnTrue
    · exact enter _ _ (guard.opens sc ready read flag yes.body (.literal .unit)
        (fun _ _ r kept => closedArm yes r kept) (fun _ _ r kept => continueArm no sc next r kept))
    · exact enter _ _ (guard.opens sc ready read flag (.literal .unit) no.body
        (fun _ _ r kept => continueArm yes sc next r kept) (fun _ _ r kept => closedArm no r kept))

/-- A CALL status is a bit. DUP may copy it above other live words.
    Eliminate every retained numeric copy only on the edge on which
    its value is proved, before shadowing the name with a Boolean. -/
private def statusArgs (n : Nat) (flag : Bool) (args : List Arg) :=
  update (.local n) (.literal (bit flag)) args

private theorem status_read {env n value args ws flag} (live : Fresh n (statusArgs n flag args))
    (read : arguments ((n,.uint (bit flag))::env) args = some ws) :
    arguments ((n,value)::env) (statusArgs n flag args) = some ws := by
  have result : arguments ((n,.uint (bit flag))::env) (statusArgs n flag args) = some ws :=
    update_words (old := .local n) (new := .literal (bit flag)) (v := bit flag)
      (by simp [Arg.word,List.lookup]) rfl read
  rw [arguments_extend live] at result ⊢
  exact result

private def checkedGuard {src pc rest n} (moves : Cleanup src pc (.local n::rest))
    (tail : Suffix src moves.last) (args : List Arg) (found : moves.result = .local n::args)
    (free : Fresh n rest) (onTrue : Fresh n (statusArgs n (!tail.negated) args))
    (onFalse : Fresh n (statusArgs n tail.negated args))
    (room : args.length+2+tail.keeps.toNat ≤ 1024) :
    CallGuard src pc rest n where
  addr := tail.addr
  jumpPC := tail.jumpPC
  yesArgs := carry tail.keeps (.literal (tail.retained true)) (statusArgs n (!tail.negated) args)
  noArgs := carry tail.keeps (.literal (tail.retained false)) (statusArgs n tail.negated args)
  leading := moves.rows ++ tail.rows
  header yes no := moves.header (tail.body (invertTest tail.negated (.var n)) yes no)
  opens := by
    intro port d s env ks ws v sc r read flag yes no
    dsimp only
    intro taken fall
    let ok := v.toNat != 0
    let locals : Locals := (n,.boolean ok)::env
    have word : bit ok = v := by rcases flag with rfl | rfl <;> rfl
    apply moves.opens sc r (pushLocal (v := v) free read)
    intro t vs live slots
    rw [found,arguments_cons] at slots
    have head : Arg.word ((n,.uint v)::env) (.local n) = some v := by simp [Arg.word,List.lookup]
    cases saved : arguments ((n,.uint v)::env) args <;> simp [saved,head] at slots
    rename_i us
    subst vs
    have size : us.length+2+tail.keeps.toNat ≤ 1024 := argLength saved ▸ room
    have run := tail.runWith (ks := ks) (env := locals) (cut := sc.cut) (d := d)
      live size ok (invertTest tail.negated (.var n)) yes no
    rw [word] at run
    apply run
    · intro u rd
      have get : Bytes.Eval d u locals (.var n) (.boolean ok) := by
        intro stack
        apply Silent.one
        apply liveStep rd
        change (do let x ← List.lookup n locals
                   some (machine u locals stack (.values [x]),[])) = _
        simp [locals,List.lookup]
      exact pickTest rd get tail.negated yes no
    · intro _ rd eq
      exact taken _ _ rd (carry_read tail.keeps (tail.retained true)
        (status_read onTrue (by rw [← eq,word]; exact saved)))
    · intro _ rd eq
      exact fall _ _ rd (carry_read tail.keeps (tail.retained false)
        (status_read onFalse (by rw [← eq,word]; exact saved)))

def callGuard? {src} (graph : SourceInfo src) (pc : UInt256) (rest : List Arg)
    (n : Nat) (free : Fresh n rest) : Option (CallGuard src pc rest n) := do
  let moves ← cleanup? src pc (.local n::rest) 18
  let .local id::args := moves.result | none
  let tail ← Suffix.scan graph moves.last 32
  guard (id == n && !tail.rows.any (·.opcode == 0x5b))
  if ok : moves.result = .local n::args ∧ Fresh n (statusArgs n (!tail.negated) args) ∧
      Fresh n (statusArgs n tail.negated args) ∧ args.length+2+tail.keeps.toNat ≤ 1024 then
    return checkedGuard moves tail args ok.1 free ok.2.1 ok.2.2.1 ok.2.2.2
  else none

/-- A value followed by ISZERO is often needed as a numeric bit in
    a tuple or a store. Prove the inverted condition and bind it once.
    Both original fees still precede the first possible use. -/
private structure Normalized (o : Operator) (args : List Arg) where
  test : Expr
  eval : ∀ {d src s env vs}, Ready src s → arguments env args = some vs →
    ∃ b, bit b = (o.value vs).isZero ∧ Bytes.Eval d s env test (.boolean b)

private def normalize {src pc port} (o : Operator) (args rest : List Arg)
    (first : Valid src pc o.op none) (second : Valid src (pc+1) .ISZERO none)
    (arity : args.length = o.op.popArity) (push : o.op.pushArity = 1)
    (room : rest.length+1 ≤ 1024) (n : Nat) (fresh : Fresh n rest) (safe : floor port ≤ n)
    (display : Normalized o args) (tail : Region src (pc+1+1) (.bounded n 0 2::rest) port) :
    Region src pc (args++rest) port where
  body := meterFirst (.fixed (Gas.baseCost .Osaka o.op))
    (.bind false [some n] (.meter [.fixed 3] (conditionWord display.test)) tail.body)
  closes := by
    intro d s env ks vs r vals sc inside
    rw [arguments_append] at vals
    cases read : arguments env args <;> simp [read] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i input ws
    subst vs
    have size : ws.length + 1 ≤ 1024 := argLength kept ▸ room
    have len := (argLength read).trans arity
    let cost := Gas.baseCost .Osaka o.op
    let value := o.value input
    let k := Kont.bind [some n] tail.body
    let t := deduct (deduct s cost) 3
    have live : Ready src t := (r.deduct cost).deduct 3
    refine enterValues r sc first (by rw [List.length_append,len,push]; omega) o.quiet
      (pc+1) (value::ws) (fun u => o.source u pc input ws len _) ?_
    obtain ⟨flag,eq,get⟩ := display.eval (d := d) live read
    let expr := conditionWord display.test
    have eval : Silent d (machine t env (k::ks) (.eval expr))
        (machine t env (k::ks) (.values [.uint value.isZero])) := by
      unfold value
      rw [← eq]
      exact condition_evaluates live get
    have enter : d.step (machine (deduct s cost) env ks (.eval
        (.bind false [some n] (.meter [.fixed 3] expr) tail.body))) =
        some (machine (deduct s cost) env (k::ks) (.eval (.meter [.fixed 3] expr)),[]) :=
      liveStep (r.deduct cost) rfl
    apply Open.before ((r.deduct cost).raw (pc+1) _).live enter
    refine ZeroBranch.advance (vs := value::ws) (r.deduct cost) second (Nat.add_le_add_right size 1)
      (fun _ _ => rfl) (pc+1+1) (value.isZero::ws) (fun _ => rfl) eval ?_
    have bind : d.step (machine t env (k::ks) (.values [.uint value.isZero])) =
        some (machine t ((n,.uint value.isZero)::env) (.pop 1::ks) (.eval tail.body),[]) :=
      liveStep live rfl
    have bound : Arg.word ((n,.uint value.isZero)::env) (.bounded n 0 2) = some value.isZero := by
      apply Arg.bounded_word.mpr
      refine ⟨by simp [List.lookup],Nat.zero_le _,?_⟩
      unfold value
      rw [← eq]
      cases flag <;> decide
    exact Open.before (live.raw (pc+1+1) _).live bind (tail.closes d _ _ _ _ live
      (by rw [arguments_cons,bound,arguments_extend fresh,kept]; rfl) sc (sc.push _ inside safe))

private def twice (a : Arg) : Normalized (unaryRule .isZero) [a] where
  test := .apply "!=" [] [compactArg a,.literal (.uint 0)]
  eval := by
    intro d src s env vs r vals
    rw [arguments_cons] at vals
    cases read : a.word env <;> simp [read,arguments] at vals
    rename_i x
    subst vs
    refine ⟨x != 0,?_,compared r read (b := .literal 0) (y := 0) rfl .eq true⟩
    change bit (x != 0) = x.isZero.isZero
    by_cases h : x = 0
    · subst x; rfl
    · have ne : x.toNat ≠ 0 := fun z => h (congrArg UInt256.mk (Fin.ext z))
      rw [bit,if_pos (by simp [h]),UInt256.isZero,UInt256.isZero,if_neg ne]; rfl

private def Comparison.operator : Comparison → Operator
  | .eq => binaryRule .eq
  | .gt => binaryRule .gt
  | .lt => binaryRule .lt

private def opposite (cmp : Comparison) (a b : Arg) : Normalized cmp.operator [a,b] where
  test := .apply (cmp.symbol true) [] [compactArg a,compactArg b]
  eval := by
    intro d src s env vs r vals
    rw [arguments_cons,arguments_cons] at vals
    cases left : a.word env <;> simp [left] at vals
    cases right : b.word env <;> simp [right,arguments] at vals
    rename_i x y
    subst vs
    refine ⟨!(cmp.flag x y),?_,compared r left right cmp true⟩
    have value : cmp.operator.value [x,y] = bit (cmp.flag x y) := by
      cases cmp
      · exact eqWord x y
      · change x.lt y = bit (decide (x < y)); simp [UInt256.lt,bit]; rfl
      · change x.gt y = bit (decide (x > y)); simp [UInt256.gt,bit]; rfl
    rw [value]
    cases cmp.flag x y <;> rfl

private def Difference.operator : Difference → Operator
  | .sub => binaryRule .sub
  | .xor => binaryRule .xor

private def equalAfter (kind : Difference) (a b : Arg) : Normalized kind.operator [a,b] where
  test := .apply "==" [] [compactArg a,compactArg b]
  eval := by
    intro d src s env vs r vals
    rw [arguments_cons,arguments_cons] at vals
    cases left : a.word env <;> simp [left] at vals
    cases right : b.word env <;> simp [right,arguments] at vals
    rename_i x y
    subst vs
    refine ⟨x == y,?_,compared r left right .eq false⟩
    rw [show kind.operator.value [x,y] = kind.apply x y by cases kind <;> rfl]
    simp only [UInt256.isZero,bit,beq_iff_eq,kind.zero]
    split <;> rfl

structure BitPlan (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port) where
  args : List Arg
  lift : Region src (pc+1+1) args port → Region src pc slots port

def bitPlan? {src pc port op} (slots : List Arg) (first : Valid src pc op none)
    (n : Nat) (safe : floor port ≤ n) : Option (BitPlan src pc slots port) := do
  guard (src[(pc+1).toNat]? == some 0x15)
  if second : Valid src (pc+1) .ISZERO none then
    match hs : slots with
    | a::rest =>
      if test : op = .ISZERO then
        guard a.binding.isSome
        if ok : rest.length+1 ≤ 1024 ∧ Fresh n rest then
          return ⟨.bounded n 0 2::rest,fun t => by
            rw [hs]
            rw [test] at first
            exact normalize _ _ rest first second rfl rfl ok.1 n ok.2 safe (twice a) t⟩
        else return ← none
      match hr : rest with
      | b::xs =>
        guard (a != b && (a.binding.isSome || b.binding.isSome))
        let ⟨o,view⟩ ← (show Option (Σ op, Normalized op [a,b]) from
          match op with
          | .EQ => some ⟨_,opposite .eq a b⟩
          | .LT => some ⟨_,opposite .lt a b⟩
          | .GT => some ⟨_,opposite .gt a b⟩
          | .XOR => some ⟨_,equalAfter .xor a b⟩
          | .SUB => some ⟨_,equalAfter .sub a b⟩
          | _ => none)
        if ok : o.op = op ∧ o.op.popArity = 2 ∧ o.op.pushArity = 1 ∧ xs.length+1 ≤ 1024 ∧ Fresh n xs then
          return ⟨.bounded n 0 2::xs,fun t => by
            rw [hs,hr]
            exact normalize o [a,b] xs (ok.1 ▸ first) second ok.2.1.symm ok.2.2.1 ok.2.2.2.1 n
              ok.2.2.2.2 safe view t⟩
        else none
      | _ => none
    | _ => none
  else none

end Decompiler.High.Flow.Predicate
