import Decompiler.High.Track.CachedField
import Decompiler.High.Track.Actions

/-!
A second read of the same calldata word can use a successful earlier
sample. The first operation still checks all operands, including the
head bound. Indexed accesses use the native modular offset. The second
operation pays its original fee at the original position.
-/
namespace Decompiler.High.Track.Decisions.CalldataRead
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

open private Decompiler.High.Flow.Effect.stage
  from Decompiler.High.Flow.Effects

private def word (s : State) (p : UInt256) :=
  UInt256.ofNat (Data.Bytes.bytesToBigEndianNat (MachineState.readPadded s.executionEnv.calldata p.toNat 32))

private abbrev price := Gas.baseCost .Osaka .CALLDATALOAD

private theorem load {src s} (r : Ready src s) (p : UInt256) :
    native "evm.calldataload" [.uint p] s =
      if price ≤ s.gasAvailable then some (raw (deduct s price) (s.pc+1) [],[.uint (word s p)],[])
      else some (fault (raw s s.pc [p]),[],observeExit (fault s)) := by
  have step := (Effect.calldataload).stage r [p] rfl
  change native "evm.calldataload" [.uint p] s = _ at step
  let input := raw s s.pc [p]
  have act : applyOperation .CALLDATALOAD input =
      if price ≤ s.gasAvailable then raw (deduct s price) (s.pc+1) [word s p]
      else fault input := by
    unfold applyOperation
    rw [show input.fork = .Osaka from r.osaka]
    dsimp only
    split
    · rename_i paid
      rw [ite_eq_left (show price ≤ s.gasAvailable from paid)]
      rfl
    · rename_i short
      rw [ite_eq_right (show ¬ price ≤ s.gasAvailable from short)]
      rfl
  change native "evm.calldataload" [.uint p] s =
    collect .CALLDATALOAD (applyOperation .CALLDATALOAD input)
      (operationEvents .CALLDATALOAD input (applyOperation .CALLDATALOAD input) ++
        observeExit (applyOperation .CALLDATALOAD input)) at step
  rw [step,act]
  by_cases enough : price ≤ s.gasAvailable
  · simp only [ite_eq_left enough]
    let t := raw (deduct s price) (s.pc+1) [word s p]
    have live : Ready src t := (r.deduct price).raw _ _
    change collect .CALLDATALOAD t (operationEvents .CALLDATALOAD (raw s s.pc [p]) t ++ observeExit t) = _
    rw [observeLive live]
    have got : collect .CALLDATALOAD t [] = some ({t with stack := []},[.uint (word s p)],[]) := by
      unfold collect
      simp only [live.top,List.isEmpty_nil,show t.isRunning = true by
        change s.isRunning = true; simp [State.isRunning,r.running],Bool.true_and,ite_true]
      rfl
    exact got
  · simp only [ite_eq_right enough]
    let t := fault (raw s s.pc [p])
    change collect .CALLDATALOAD t (operationEvents .CALLDATALOAD (raw s s.pc [p]) t ++ observeExit t) = _
    simp only [collect,show t.isRunning = false from rfl,Bool.and_false,Bool.false_eq_true,ite_false]
    rfl

/-- A successful operation determines its byte offset for subsequent
    executions. Failure of the first evaluation provides no witness. -/
def allowed (name : String) (args : List EvmLang.High.Expr) : Bool :=
  indexed name || ((name == "evm.calldataload" || name == "abi.head") && args.length == 1)

private def Resolves (name : String) (vs : List Scalar) (p : UInt256) :=
  ∀ ⦃src s⦄, Ready src s → native name vs s = native "evm.calldataload" [.uint p] s

variable {n : Nat} {name : String} {args : List EvmLang.High.Expr} {src : ByteArray} {s : State}
  {x : Locals} {vs : List Scalar} {d : Document} {a b : List Kont}

private theorem enters (ok : allowed name args) : EntersPrimitive name := by
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ok | ⟨rfl | rfl,_⟩
  · exact indexed_enters ok
  · exact (Effect.rule .calldataload).enters
  · intro _ _ _ _ _; rfl

open private Decompiler.High.Track.indexed_load from Decompiler.High.Track.Indexed

private theorem normalize (v : Scalar) (r : Ready src s) :
    native "evm.calldataload" [v] s =
      v.numeric.bind (fun p => native "evm.calldataload" [.uint p] s) := by
  have live := r.running
  have top := r.top
  cases s
  simp only at live top
  subst_vars
  cases v <;> rfl

private theorem resolved {result} (ok : allowed name args) (r : Ready src s)
    (inputs : computeList x args = some vs) (call : native name vs s = some result) :
    ∃ p, Resolves name vs p := by
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with hit | ⟨choice,len⟩
  · obtain ⟨p,eq⟩ := Decompiler.High.Track.indexed_load hit call
    exact ⟨p,fun _ _ _ => eq _⟩
  rcases args with _ | ⟨e,_ | ⟨_,_⟩⟩ <;> simp at len
  cases value : compute x e with
  | none => simp [computeList,readTerms,value] at inputs
  | some v =>
    simp [computeList,readTerms,value] at inputs
    subst vs
    rcases choice with rfl | rfl
    · rw [normalize v r] at call
      cases read : v.numeric with
      | none => rw [read] at call; contradiction
      | some p =>
        exact ⟨p,fun _ _ live => by rw [normalize v live,read]; rfl⟩
    · cases read : v.numeric with
      | none => simp [native,read] at call
      | some i =>
        by_cases bound : 4 + 32 * i.toNat < UInt256.size
        · exact ⟨.ofNat (4 + 32*i.toNat),fun _ _ _ => by simp [native,read,guard,bound]⟩
        · simp [native,read,guard,bound] at call
          contradiction

/-- Operands are pure scalar terms. They may be undefined. The saved
    word is only established after a normal native result. -/
def Captured (name : String) (args : List EvmLang.High.Expr) (s : State) (x : Locals) (v : Scalar) :=
  ∃ vs p, computeList x args = some vs ∧ Resolves name vs p ∧ v = .uint (word s p)

theorem Captured.keep {t : State} {y : Locals} {v} (h : Captured name args s x v)
    (ok : simpleList n args) (env : t.executionEnv = s.executionEnv)
    (agree : ∀ i < n, y.lookup i = x.lookup i) : Captured name args t y v := by
  obtain ⟨vs,p,read,law,rfl⟩ := h
  exact ⟨vs,p,(computeList_congr agree args ok).trans read,law,by simp [word,env]⟩

/-- Both continuations receive the actual value at the same machine
    state, up to the private PC and stack corrected by Registers.replace. -/
def Returns (src : ByteArray) (d : Document) (s : State) (x : Locals)
    (e f : EvmLang.High.Expr) (Q : State → Scalar → Prop) : Prop :=
  ∀ {a b}, (∀ {t v}, Ready src t → t.executionEnv = s.executionEnv → Q t v →
      Run d (machine t x a (.values [v])) (machine t x b (.values [v]))) →
    Run d (machine s x a (.eval e)) (machine s x b (.eval f))

theorem first (r : Ready src s) (op : allowed name args) (ok : simpleList n args) :
    Returns src d s x (.apply name [] args) (.apply name [] args) (fun t => Captured name args t x) := by
  intro a b next
  apply Erase.arguments (m := s.memory) r ok
  intro vs hs
  cases hit : native name vs s with
  | none =>
    refine Run.stuck r.live r.live ?_
    rw [step_live r.live,enters op,List.reverse_reverse,hit]
    rfl
  | some result =>
    obtain ⟨p,law⟩ := resolved op r hs hit
    have call := (law r).trans (load r p)
    split at call
    · apply Run.step (nativeStep r (enters op) call r.top) (nativeStep r (enters op) call r.top)
      exact next ((r.deduct price).raw _ _) rfl ⟨vs,p,hs,law,rfl⟩
    · exact Run.step (nativeStep r (enters op) call r.top) (nativeStep r (enters op) call r.top)
        (Run.endAt (r.raw _ _).faultDone (r.raw _ _).faultDone)

theorem again {v : Scalar} (r : Ready src s) (op : allowed name args) (ok : simpleList n args)
    (known : Captured name args s x v) (old : x.lookup n = some v) :
    Returns src d s x (.apply name [] args) (.meter [.fixed price] (.var n)) (fun _ w => w = v) := by
  intro a b next
  obtain ⟨vs,p,actual,law,rfl⟩ := known
  have enter : d.step (machine s x a (.eval (.apply name [] args))) =
      some (machine s x a (.args (.prim name []) [] args),[]) := liveStep r rfl
  have run := evaluateList false (d := d) x a r.live (.prim name []) [] args ok
  simp only [show readTerms (image s false) x args = some vs from actual,Option.map_some,List.append_nil] at run
  have start : Silent d (machine s x a (.eval (.apply name [] args)))
      (machine s x a (.args (.prim name []) vs.reverse [])) := (Silent.one enter).then run
  refine Run.left r.live start ?_
  have call := (law r).trans (load r p)
  have paid := feeStep (d := d) (env := x) (ks := b) r price (.var n)
  dsimp only at paid
  by_cases enough : price ≤ s.gasAvailable
  · rw [ite_eq_left enough] at call paid
    rw [observeLive (r.deduct price)] at paid
    apply Run.step (nativeStep r (enters op) call r.top) paid
    let t := raw (deduct s price) (s.pc+1) []
    have live : Ready src t := (r.deduct price).raw _ _
    have get : d.step (machine (deduct s price) x b (.eval (.var n))) =
        some (machine (deduct s price) x b (.values [.uint (word s p)]),[]) := by
      apply liveStep (r.deduct price)
      change (do let w ← x.lookup n
                 some (machine (deduct s price) x b (.values [w]),[])) = _
      rw [old]
      rfl
    refine Run.right live.live ((Silent.one (afterFee (r.deduct price))).then (.one get)) ?_
    exact Registers.replace d (next live rfl rfl) live.top s.pc s.stack
  · rw [ite_eq_right enough] at call paid
    exact Run.step (nativeStep r (enters op) call r.top) paid
      (Run.endAt (r.raw _ _).faultDone r.faultDone)

variable {e f u v : EvmLang.High.Expr} {Q : State → Scalar → Prop}

theorem Returns.bind (r : Ready src s) (first : Returns src d s x e f Q)
    (tail : ∀ {t w}, Ready src t → t.executionEnv = s.executionEnv → Q t w →
      Run d (machine t ((n,w)::x) (.pop 1::a) (.eval u))
        (machine t ((n,w)::x) (.pop 1::b) (.eval v))) :
    Run d (machine s x a (.eval (.bind false [some n] e u)))
      (machine s x b (.eval (.bind false [some n] f v))) := by
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply first
  intro t w ready env fact
  have enter (ks body) : d.step (machine t x (.bind [some n] body::ks) (.values [w])) =
      some (machine t ((n,w)::x) (.pop 1::ks) (.eval body),[]) := by
    apply liveStep ready; cases w <;> rfl
  exact Run.step (enter a u) (enter b v) (tail ready env fact)

theorem Returns.priced {fs} (r : Ready src s)
    (body : ∀ {t : State}, Ready src t → t.executionEnv = s.executionEnv → Returns src d t x e f Q) :
    Returns src d s x (.meter fs e) (.meter fs f) Q := by
  intro a b next
  simpa only [List.map_id] using
    (meteredWithEnv (fees := fs) (a := a) (b := b) (u := e) (v := f) (d := d) (x := x)
      id (fun _ _ => rfl) r (fun ready _ env =>
        body ready env (fun live eq h => next live (eq.trans env) h)))

/-- The extra base charge comes after the full variable price prefix.
    Empty and failing prefixes still follow the original path. -/
theorem prepaid {fs} {w : Scalar} (r : Ready src s) (op : allowed name args) (ok : simpleList n args)
    (known : Captured name args s x w) (old : x.lookup n = some w) :
    Returns src d s x (.meter fs (.apply name [] args))
      (.meter (fs ++ [.fixed price]) (.var n)) (fun _ out => out = w) := by
  intro a b next
  induction fs generalizing s with
  | nil => exact Run.left r.live (.one (liveStep r rfl)) (again r op ok known old next)
  | cons g gs ih =>
    have go (rest : List Fee) (ks e) : d.step (machine s x ks (.eval (.meter (g::rest) e))) =
        (do let t ← charge x s g
            some (machine t x ks (.eval (.meter rest e)),observeExit t)) := liveStep r rfl
    cases paid : charge x s g with
    | none => exact Run.stuck r.live r.live (by rw [go,paid]; rfl)
    | some t =>
      have one := go gs a (.apply name [] args)
      have two := go (gs ++ [.fixed price]) b (.var n)
      rw [paid] at one two
      apply Run.step one two
      cases live : t.isDone with
      | true => exact Run.endAt live live
      | false =>
        obtain ⟨ready,_,env⟩ := (priceFrameWithEnv r paid).2 live
        exact ih ready (known.keep ok env (fun _ _ => rfl))
          (fun later eq h => next later (eq.trans env) h)

end Decompiler.High.Track.Decisions.CalldataRead
