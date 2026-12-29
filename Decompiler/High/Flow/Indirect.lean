import Decompiler.High.Flow.BoundsArithmetic
import Decompiler.High.Flow.Faults
import Decompiler.High.Flow.LoopValues

/-!
A finite dispatch over every legal JUMPDEST compatible with the
operand. All other words fault on a taken transfer. A false JUMPI skips
the destination test entirely. Every selected alternative still pays
for the physical transfer, including an out-of-gas exit.
-/
namespace Decompiler.High.Flow.Indirect
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

private def possible (a : Arg) (pc : Nat) : Bool :=
  let bounds := Bounds.interval a
  if bounds.1 ≤ pc && pc < bounds.2 then
    match a with
    | .choices _ labels => labels.contains pc
    | .fragment _ bits low => bits > 256 || pc % 2^bits == low
    | _ => true
  else false

def candidates {src} (g : SourceInfo src) : Arg → List Nat
  | .choices _ labels => labels
  | _ => g.targets.pcs

def destinations {src} (g : SourceInfo src) (a : Arg) : List UInt256 :=
  ((candidates g a).filter fun n => match a with
    | .choices .. => g.targets.accepts n
    | _ => possible a n).map UInt256.ofNat

private theorem complete {src env a v} (g : SourceInfo src) (read : Arg.word env a = some v)
    (valid : Decode.isValidJumpDest src v.toNat = true) : v ∈ destinations g a := by
  have range := Bounds.within read
  have test : possible a v.toNat = true := by
    unfold possible
    simp only [range.1,range.2,decide_true,Bool.and_self,ite_true]
    cases a <;> try rfl
    · simp [(Arg.fragment_word.mp read).2]
    · exact List.contains_iff_mem.mpr (Arg.choices_word.mp read).2
  have physical : v.toNat ∈ g.targets.pcs := by
    rw [g.compiled]; exact (IR.Targets.mem_compile ..).mpr valid
  refine List.mem_map.mpr ⟨v.toNat,List.mem_filter.mpr ?_,by
    unfold UInt256.ofNat UInt256.toNat; simp⟩
  cases a <;> try exact ⟨physical,test⟩
  exact ⟨(Arg.choices_word.mp read).2,by
    change g.targets.accepts v.toNat = true
    rw [g.compiled, IR.Targets.accepts_compile]
    exact valid⟩

structure Arm (src : ByteArray) (rest : List Arg) (port : Option Port) where
  addr : UInt256
  valid : Decode.isValidJumpDest src addr.toNat = true
  region : Region src addr rest port

private def choices {src rest port} (a : Arg) (fee : Nat) (bad : Expr) :
    List (Arm src rest port) → Expr
  | [] => bad
  | arm::tail => .branch (IndexCases.test a.expr arm.addr)
    (meterFirst (.fixed fee) arm.region.body) (choices a fee bad tail)

private theorem select {src rest port d s env ks cut a v x} (r : Ready src s)
    (live : State.isDone x = false) (read : Arg.word env a = some v) (fee : Nat) (bad : Expr)
    (arms : List (Arm src rest port))
    (hit : ∀ arm ∈ arms, v = arm.addr →
      Open d cut x (machine s env ks (.eval (meterFirst (.fixed fee) arm.region.body))))
    (miss : v ∉ arms.map Arm.addr → Open d cut x (machine s env ks (.eval bad))) :
    Open d cut x (machine s env ks (.eval (choices a fee bad arms))) := by
  induction arms with
  | nil => exact miss (by simp)
  | cons arm arms ih =>
    have pick := IndexCases.select (doc := d) (ks := ks) r (Bytes.word r read) arm.addr
      (meterFirst (.fixed fee) arm.region.body) (choices a fee bad arms)
    apply Loops.prepend live pick
    by_cases eq : v = arm.addr
    · rw [ite_eq_left eq]; exact hit arm (by simp) eq
    · rw [ite_eq_right eq]
      exact ih (fun other mem => hit other (List.mem_cons_of_mem _ mem))
        (fun absent => miss (by simp [eq,absent]))

def jump {src pc a rest port} (g : SourceInfo src) (site : Valid src pc .JUMP none)
    (cap : (a::rest : List Arg).length ≤ 1024+1) (arms : List (Arm src rest port))
    (all : arms.map Arm.addr = destinations g a) : Region src pc (a::rest) port where
  body := choices a 8 (.apply "evm.bad_jump" [] []) arms
  closes := by
    intro d s env ks vs r vals sc inside
    rw [arguments_cons] at vals
    cases av : a.word env <;> simp [av] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v ws
    subst vs
    refine select r (r.raw pc _).live av 8 _ arms ?_ ?_
    · rintro arm _ rfl
      exact (Flow.jump site cap arm.valid arm.region).closes d _ _ _ _ r
        (by rw [arguments_cons,rv]; rfl) sc inside
    · intro absent
      have bad : Decode.isValidJumpDest src v.toNat = false := Bool.eq_false_iff.mpr
        (fun h => absent (by rw [all]; exact complete g av h))
      exact (Faults.badJump (addr := v) (rest := rest) site cap bad).closes d _ _ _ _ r
        (by rw [arguments_cons,rv]; rfl) sc inside

/-- A finite label operand has no bad-jump alternative when every
    allowed address has a checked successor. Membership discharges the
    final equality test, while the final JUMP still pays at its own site.
    Each arm already carries its physical JUMPDEST proof. -/
def covered {src pc id labels rest port} (site : Valid src pc .JUMP none)
    (cap : (.choices id labels::rest : List Arg).length ≤ 1024+1)
    (arms : List (Arm src rest port)) (last : Arm src rest port)
    (all : ∀ n ∈ labels, UInt256.ofNat n ∈ arms.map Arm.addr ∨ UInt256.ofNat n = last.addr) :
    Region src pc (.choices id labels::rest) port where
  body := choices (.choices id labels) 8 (meterFirst (.fixed 8) last.region.body) arms
  closes := by
    intro d s env ks vs r vals sc inside
    rw [arguments_cons] at vals
    cases av : Arg.word env (.choices id labels) <;> simp [av] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v ws
    subst vs
    have take (arm : Arm src rest port) (eq : v = arm.addr) :
        Open d sc.cut (raw s pc (v::ws))
          (machine s env ks (.eval (meterFirst (.fixed 8) arm.region.body))) := by
      subst v
      exact (Flow.jump site cap arm.valid arm.region).closes d _ _ _ _ r
        (by rw [arguments_cons,rv]; rfl) sc inside
    refine select r (r.raw pc _).live av 8 _ arms (fun arm _ => take arm) ?_
    intro miss
    have known := all _ (Arg.choices_word.mp av).2
    rw [show UInt256.ofNat v.toNat = v by unfold UInt256.ofNat UInt256.toNat; simp] at known
    exact take last (known.resolve_left miss)

private def taken {src rest port} (a : Arg) (arms : List (Arm src rest port)) :=
  choices a 10 (.apply "evm.bad_branch" [] []) arms

private theorem ifTaken {src pc a c rest port d s env ks vs}
    (g : SourceInfo src) (site : Valid src pc .JUMPI none)
    (cap : (a::c::rest : List Arg).length ≤ 1024+2)
    (arms : List (Arm src rest port)) (all : arms.map Arm.addr = destinations g a)
    (r : Ready src s) (vals : arguments env (a::c::rest) = some vs)
    (nz : ∀ cond, c.word env = some cond → cond.toNat ≠ 0)
    (sc : Scope src port d) (inside : sc.valid env ks) :
    Open d sc.cut (raw s pc vs) (machine s env ks (.eval (taken a arms))) := by
  rw [arguments_cons,arguments_cons] at vals
  cases av : a.word env <;> simp [av] at vals
  cases cv : c.word env <;> simp [cv] at vals
  cases rv : arguments env rest <;> simp [rv] at vals
  rename_i v cond ws
  subst vs
  have ne := nz _ cv
  refine select r (r.raw pc _).live av 10 _ arms ?_ ?_
  · rintro arm _ rfl
    obtain ⟨next,eq⟩ : ∃ t : Region src (if cond.toNat = 0 then pc+1 else arm.addr) rest port,
        t.body = arm.region.body := by rw [ite_eq_right ne]; exact ⟨arm.region,rfl⟩
    rw [← eq]
    exact (knownIf (cond := cond) site cap (Or.inr arm.valid) next).closes d _ _ _ _ r
      (by rw [arguments_cons,arguments_cons,rv]; rfl) sc inside
  · intro absent
    have bad : Decode.isValidJumpDest src v.toNat = false := Bool.eq_false_iff.mpr
      (fun h => absent (by rw [all]; exact complete g av h))
    exact (Faults.badTaken (addr := v) (cond := cond) (rest := rest) site cap bad ne).closes
      d _ _ _ _ r (by rw [arguments_cons,arguments_cons,rv]; rfl) sc inside

private theorem ifSkipped {src pc a c rest port d s env ks vs}
    (site : Valid src pc .JUMPI none) (cap : (a::c::rest : List Arg).length ≤ 1024+2)
    (no : Region src (pc+1) rest port)
    (r : Ready src s) (vals : arguments env (a::c::rest) = some vs) (zero : c.word env = some 0)
    (sc : Scope src port d) (inside : sc.valid env ks) :
    Open d sc.cut (raw s pc vs) (machine s env ks (.eval (meterFirst (.fixed 10) no.body))) := by
  rw [arguments_cons,arguments_cons,zero] at vals
  cases av : a.word env <;> simp [av] at vals
  cases rv : arguments env rest <;> simp [rv] at vals
  rename_i v ws
  subst vs
  exact (knownIf (addr := v) (cond := 0) (rest := rest) site cap (.inl rfl) no).closes d _ _ _ _ r
    (by rw [arguments_cons,arguments_cons,rv]; rfl) sc inside

/-- Decide a conditional transfer directly from the incoming interval.
    The destination may be computed or invalid when the bit is zero. -/
def skip {src pc a c rest port} (site : Valid src pc .JUMPI none)
    (cap : (a::c::rest : List Arg).length ≤ 1024+2) (zero : (Bounds.interval c).2 ≤ 1)
    (no : Region src (pc+1) rest port) : Region src pc (a::c::rest) port where
  body := meterFirst (.fixed 10) no.body
  closes := by
    intro d s env ks vs r vals sc inside
    refine ifSkipped site cap no r vals ?_ sc inside
    rw [arguments_cons,arguments_cons] at vals
    cases av : a.word env <;> simp [av] at vals
    cases value : c.word env <;> simp [value] at vals
    rename_i v
    have h := (Bounds.within value).2
    have eq : v.toNat = 0 := by omega
    exact congrArg some (by cases v; exact congrArg UInt256.mk (Fin.ext eq))

/-- The destination is already validated. The condition can be any
    nonzero word, including a saved argument unrelated to a Boolean. -/
def direct {src pc addr c rest port} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = true) (positive : 0 < (Bounds.interval c).1)
    (yes : Region src addr rest port) : Region src pc (.literal addr::c::rest) port :=
  wiring site cap (fun _ _ => rfl) (fun s env vs r vals _ => by
    rw [arguments_cons,arguments_cons] at vals
    simp only [show (Arg.literal addr).word env = some addr from rfl] at vals
    cases value : c.word env <;> simp [value] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v ws
    subst vs
    have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le positive (Bounds.within value).1)
    refine ⟨_,rfl,?_⟩
    simp only [callOperation,stepF.stackMemFlow,raw,r.code,ite_eq_right ne,ite_eq_left target]
    rfl) yes

def invalid {src pc addr c rest port} (site : Valid src pc .JUMPI none)
    (cap : (.literal addr::c::rest : List Arg).length ≤ 1024+2)
    (target : Decode.isValidJumpDest src addr.toNat = false) (positive : 0 < (Bounds.interval c).1) :
    Region src pc (.literal addr::c::rest) port where
  body := (Faults.badTaken (port := port) (cond := 1) (rest := rest) site cap target (by decide)).body
  closes := by
    intro d s env ks vs r vals sc inside
    rw [arguments_cons,arguments_cons] at vals
    simp only [show (Arg.literal addr).word env = some addr from rfl] at vals
    cases value : c.word env <;> simp [value] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v ws
    subst vs
    have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le positive (Bounds.within value).1)
    exact (Faults.badTaken (addr := addr) (cond := v) (rest := rest) site cap target ne).closes
      d _ _ _ _ r (by rw [arguments_cons,arguments_cons,rv]; rfl) sc inside

def always {src pc a cond rest port} (g : SourceInfo src) (site : Valid src pc .JUMPI none)
    (cap : (a::.literal cond::rest : List Arg).length ≤ 1024+2) (nonzero : cond.toNat ≠ 0)
    (arms : List (Arm src rest port)) (all : arms.map Arm.addr = destinations g a) :
    Region src pc (a::.literal cond::rest) port where
  body := taken a arms
  closes := fun _ _ _ _ _ r vals sc inside => ifTaken g site cap arms all r vals
    (fun _ h => by cases h; exact nonzero) sc inside

def conditional {src pc a c rest port} (g : SourceInfo src) (site : Valid src pc .JUMPI none)
    (cap : (a::c::rest : List Arg).length ≤ 1024+2)
    (arms : List (Arm src rest port)) (all : arms.map Arm.addr = destinations g a)
    (no : Region src (pc+1) rest port) : Region src pc (a::c::rest) port where
  body := .branch (IndexCases.test c.expr 0) (meterFirst (.fixed 10) no.body) (taken a arms)
  closes := by
    intro d s env ks vs r vals sc inside
    have someValue : ∃ v, c.word env = some v := by
      rw [arguments_cons,arguments_cons] at vals
      cases h : c.word env <;> cases av : a.word env <;> simp [h,av] at vals ⊢
    obtain ⟨v,cv⟩ := someValue
    have pick := IndexCases.select (doc := d) (ks := ks) r (Bytes.word r cv) 0
      (meterFirst (.fixed 10) no.body) (taken a arms)
    apply Loops.prepend (r.raw pc vs).live pick
    by_cases ok : v = 0
    · rw [ite_eq_left ok]
      exact ifSkipped site cap no r vals (ok ▸ cv) sc inside
    · rw [ite_eq_right ok]
      refine ifTaken g site cap arms all r vals ?_ sc inside
      intro w h eq
      have same := Option.some.inj (cv.symm.trans h)
      subst w
      exact ok (congrArg UInt256.mk (Fin.ext eq))

end Decompiler.High.Flow.Indirect
