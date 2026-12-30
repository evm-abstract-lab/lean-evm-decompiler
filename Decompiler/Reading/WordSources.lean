import Decompiler.Reading.CallFrames

namespace Decompiler.Reading.Operand

open EvmSemantics EVM

/-- A literal or the result of a particular source instruction in the current frame. -/
inductive WordSource where
  | literal (value : UInt256)
  | producer (pc : Nat)
  deriving DecidableEq, Inhabited, Repr

abbrev WordSources := Array (Option WordSource)

def WordSource.value (env : Nat → UInt256) : WordSource → UInt256
  | .literal w => w
  | .producer pc => env pc

def Accurate (words : WordSources) (env : Nat → UInt256) (stack : List UInt256) : Prop :=
  ∀ d r, lookup words d = some r → stack[d]? = some (r.value env)

/-- Revisiting a PC can produce a different load or call result. Invalidate
    old aliases before binding the new result, including on a loop backedge. -/
private def surviving (pc : Nat) (words : WordSources) (d : Nat) : Option WordSource :=
  (lookup words d).filter (· != .producer pc)

private def produces (e : Effect) (visible : Bool) : Bool :=
  visible && (e matches .shift _ 1 | .binary _)

private def folded (e : Effect) (s : WordSources) : Option UInt256 := do
  let .binary f := e | none
  let .literal a ← lookup s 0 | none
  let .literal b ← lookup s 1 | none
  return f a b

private theorem folded_sound {s : WordSources} {env : Nat → UInt256} {before after : List UInt256}
    {e : Effect} (step : e.Describes before after) (h : Accurate s env before)
    {w : UInt256} (result : folded e s = some w) : after[0]? = some w := by
  cases e with
  | binary f =>
    cases a : lookup s 0 <;> simp [folded,a] at result
    rename_i x
    cases x with
    | producer _ => simp at result
    | literal x =>
      cases b : lookup s 1 <;> simp [b] at result
      rename_i y
      cases y with
      | producer _ => simp_all
      | literal y =>
        have ha := h 0 (.literal x) a
        have hb := h 1 (.literal y) b
        have eq : f x y = w := by simpa [folded,a,b] using result
        exact eq ▸ step.2.2 x y ha hb
  | _ => simp [folded] at result

def transferWords (pc : Nat) (e : Effect) (visible : Bool) (s : WordSources) : WordSources :=
  let value := folded e s
  let define := value.isSome || produces e visible
  let n := max define.toNat (width 64 e s.size)
  (Array.range n).map fun d =>
    if define && d == 0 then some ((value.map WordSource.literal).getD (.producer pc)) else relay WordSource.literal e (surviving pc s) d

def recordWord (env : Nat → UInt256) (pc : Nat) (stack : List UInt256) (i : Nat) : UInt256 :=
  if i == pc then stack.head?.getD 0 else env i

private theorem eval_relay (e : Effect) (env : Nat → UInt256) (get : Nat → Option WordSource) (d : Nat) :
    (relay WordSource.literal e get d).map (WordSource.value env) =
      relay id e (fun i => (get i).map (WordSource.value env)) d := by
  cases e <;> simp only [relay] <;> repeat' first | rfl | split

private theorem survive_sound {s : WordSources} {env : Nat → UInt256} {before after : List UInt256}
    (pc : Nat) (h : Accurate s env before) (d : Nat) (w : UInt256)
    (k : (surviving pc s d).map (WordSource.value (recordWord env pc after)) = some w) :
    before[d]? = some w := by
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp k
  obtain ⟨value,different⟩ := Option.filter_eq_some_iff.mp hr
  have read := h d r value
  cases r with
  | literal n => exact read
  | producer src =>
    have ne : src ≠ pc := by simpa using different
    simpa [WordSource.value,recordWord,ne] using read

private theorem produces_top {e : Effect} {visible : Bool} {before after : List UInt256}
    (yes : produces e visible = true) (step : e.Describes before after) : after ≠ [] := by
  cases e with
  | shift p q =>
    cases q with
    | zero => simp [produces] at yes
    | succ q =>
      cases q with
      | succ q => simp [produces] at yes
      | zero => intro empty; subst after; exact Nat.not_succ_le_zero 0 step.2
  | binary _ => intro empty; subst after; exact Nat.not_succ_le_zero 0 step.2.1
  | _ => simp [produces] at yes

theorem transferWords_sound {s : WordSources} {env : Nat → UInt256} {before after : List UInt256}
    {e : Effect} (pc : Nat) (visible : Bool) (step : e.Describes before after)
    (h : Accurate s env before) : Accurate (transferWords pc e visible s) (recordWord env pc after) after := by
  intro d r k
  simp only [lookup,transferWords,Array.getElem?_map,Array.getElem?_range] at k
  split at k <;> simp_all only [Option.map_some,Option.join_some,Option.map_none,Option.join_none,reduceCtorEq]
  by_cases fresh : (((folded e s).isSome || produces e visible) && d == 0) = true
  · simp only [fresh,ite_true,Option.some.injEq] at k
    subst r
    have ⟨yes,atTop⟩ := Bool.and_eq_true_iff.mp fresh
    have hd : d = 0 := beq_iff_eq.mp atTop
    subst d
    cases val : folded e s with
    | some word => simpa [val,WordSource.value] using folded_sound step h val
    | none =>
      have nonempty := produces_top (by simpa [val] using yes) step
      cases after <;> simp_all [WordSource.value,recordWord]
  · simp only [fresh,Bool.false_eq_true,ite_false] at k
    have value := congrArg (Option.map (WordSource.value (recordWord env pc after))) k
    rw [eval_relay] at value
    exact read_sound step (survive_sound pc h) d _ value

theorem source_meet_sound {a b : WordSources} {s : List UInt256} {env : Nat → UInt256}
    (h : Accurate a env s ∨ Accurate b env s) : Accurate (meet a b) env s := by
  intro d r v
  by_cases bound : d < min a.size b.size
  · have value : (if lookup a d == lookup b d then lookup a d else none) = some r := by
      simpa only [lookup,meet,Array.getElem?_map,Array.getElem?_range,ite_eq_left bound,Option.map_some,Option.join_some] using v
    by_cases eq : lookup a d = lookup b d
    · have left : lookup a d = some r := by simpa only [beq_iff_eq.mpr eq,ite_true] using value
      exact h.elim (fun ok => ok d r left) (fun ok => ok d r (eq ▸ left))
    · simp [eq] at value
  · simp [lookup,meet,bound] at v

theorem source_covers_sound {strong weak : WordSources} (ok : covers strong weak = true)
    {env : Nat → UInt256} {s : List UInt256} (h : Accurate strong env s) : Accurate weak env s := by
  intro d r v
  by_cases bound : d < weak.size
  · have hit := Array.all_eq_true_iff_forall_mem.mp ok d (Array.mem_range.mpr bound)
    exact h d r (by simpa [v] using hit)
  · simp [lookup,Array.getElem?_eq_none (Nat.le_of_not_gt bound)] at v

theorem frame_sources_sound {s t : State} {words : WordSources} {env : Nat → UInt256} (visible : Bool)
    (h : Accurate words env s.stack) (fork : s.fork = .Osaka) (run : s.halt = .Running)
    (normal : t.halt = .Running) (next : FrameInstruction s t) :
    Accurate (transferWords s.pc.toNat (callerAtPC s.executionEnv.code s.pc.toNat) visible words)
      (recordWord env s.pc.toNat t.stack) t.stack :=
  transferWords_sound _ _ (caller_effect_sound fork run normal next) h

/-- Finite caller-projected execution with its actual per-visit SSA environment.
    Visibility can differ for separate occurrences of the same physical PC. -/
inductive SourceTrace (image : ByteArray) : List (Nat × Bool) → State → State →
    (Nat → UInt256) → (Nat → UInt256) → Prop where
  | nil {s env} : SourceTrace image [] s s env env
  | cons {pc visible rest s t u env finalEnv} (code : s.executionEnv.code = image) (location : s.pc.toNat = pc)
      (fork : s.fork = .Osaka) (running : s.halt = .Running) (normal : t.halt = .Running)
      (step : FrameInstruction s t) (tail : SourceTrace image rest t u (recordWord env pc t.stack) finalEnv) :
      SourceTrace image ((pc,visible)::rest) s u env finalEnv

theorem source_trace_sound {image : ByteArray} {steps : List (Nat × Bool)} {s t : State} {env out}
    (path : SourceTrace image steps s t env out) {initial : WordSources} (h : Accurate initial env s.stack) :
    Accurate (steps.foldl (fun f (pc,visible) => transferWords pc (callerAtPC image pc) visible f) initial) out t.stack := by
  induction path generalizing initial with
  | nil => exact h
  | cons code location fork running normal step _ ih =>
    exact ih (code ▸ location ▸ frame_sources_sound _ h fork running normal step)

private def terminal : Option Operation → Bool
  | none | some .STOP | some .RETURN | some .REVERT | some .SELFDESTRUCT | some .INVALID => true
  | _ => false

def terminalAt (image : ByteArray) (pc : Nat) : Bool :=
  terminal ((Decode.decodeAt image pc).bind fun (o,_) => if o.availableInFork .Osaka then some o else none)

private theorem terminal_state {s : State} (fork : s.fork = .Osaka) :
    terminalAt s.executionEnv.code s.pc.toNat = terminal s.decodedOp := by
  cases dec : Decode.decodeAt s.executionEnv.code s.pc.toNat with
  | none => simp [terminalAt,State.decodedOp,State.decoded,dec]
  | some pair =>
    obtain ⟨o,imm⟩ := pair
    cases avail : o.availableInFork .Osaka <;> simp [terminalAt,State.decodedOp,State.decoded,dec,fork,avail]

set_option maxHeartbeats 2400000 in
private theorem continuing_op {s t : State} (step : StepRunning s t) (run : t.halt = .Running) :
    terminal s.decodedOp = false := by
  cases step <;> try contradiction
  all_goals try (simp only [*]; rfl)
  case pushN k data width pos dec gas cap => simp [State.decodedOp,dec,terminal]

/-- No normal same-frame successor can pass a physical terminal, including
    REVERT, INVALID, disabled instructions and a successful STOP/RETURN. -/
theorem terminal_no_continuation {s t : State} (fork : s.fork = .Osaka) (running : s.halt = .Running)
    (closed : terminalAt s.executionEnv.code s.pc.toNat = true) (step : FrameInstruction s t) : t.halt ≠ .Running := by
  intro next
  rw [terminal_state fork] at closed
  cases step with
  | localStep _ h =>
    obtain ⟨u,h,rfl⟩ := h
    rw [pad_halt] at next
    cases h with
    | running _ _ h => simp [continuing_op h next] at closed
    | precompileSuccess => contradiction
    | precompileOog => contradiction
    | returning h => cases h <;> simp_all
  | callStep kind _ =>
    rw [callAt_state s fork] at kind
    cases op : s.decodedOp with
    | none => simp [op,callPops] at kind
    | some o =>
      rw [op] at kind closed
      cases o <;> try (simp [callPops] at kind)
      case System sys => cases sys <;> simp_all [terminal]

end Decompiler.Reading.Operand
