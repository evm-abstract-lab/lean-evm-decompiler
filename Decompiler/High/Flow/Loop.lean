import Decompiler.High.Flow.LoopRegisters

namespace Decompiler.High.Flow.Loops
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

def slotNames : List Nat → List Parameter → List Arg
  | ns,.exactWord x::fs => .literal x :: slotNames ns fs
  | n::ns,f::fs => f.bind n::slotNames ns fs
  | _,_ => []

structure Layout (header : Port) where
  names : List Nat
  temps : List Nat
  shape : names.length = Route.arity header.fixed
  tempShape : names.length = temps.length
  distinct : names.Nodup
  tempDistinct : temps.Nodup
  separate : ∀ n ∈ names, n ∉ temps
  start : Nat
  newer : ∀ n ∈ names, start ≤ n

def layoutAt (targets : IR.Targets) (pc : UInt256) (slots : List Arg) (fresh : Nat) (saved : Saved := .empty)
    (refineBounds : Bool := false) : (h : Port) × Layout h :=
  let fixed : List Parameter := slots.map fun a => match a with
    | .bounded _ lo hi => if refineBounds then .bounded lo hi else .any
    | .literal v => if targets.accepts v.toNat then .exactWord v else .any
    | _ => .any
  let width := Route.arity fixed
  let names := List.range' fresh width
  let temps := List.range' (fresh+width) width
  -- Disjoint consecutive ranges are distinct by construction. Checking
  -- every pair of local identifiers at each join would be quadratic.
  have apart : ∀ n ∈ names, n ∉ temps := by
    intro n left right
    exact (Nat.not_le.mpr (List.mem_range'_1.mp left).2) (List.mem_range'_1.mp right).1
  ⟨⟨⟨pc,fixed,saved⟩,none,[],{}⟩,⟨names,temps,by simp [names,width],by simp [names,temps],
    List.nodup_range' 1,List.nodup_range' 1,apart,fresh,fun _ m => (List.mem_range'_1.mp m).1⟩⟩

/-- The full operand vector is recovered from the dynamic tuple and
    the constants established on every incoming edge. -/
theorem slotWords {ns fs vs env} (same : (ns : List Nat).length = Route.arity fs)
    (known : Port.accepts fs vs)
    (lookup : ∀ n v, (n,Scalar.uint v) ∈ locals ns (Route.project fs vs) →
      List.lookup n env = some (.uint v)) :
    arguments env (slotNames ns fs) = some vs := by
  induction fs generalizing ns vs with
  | nil => cases vs <;> cases ns <;> first | rfl | contradiction
  | cons f fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have ok := known.1
      have tail := known.2
      cases f with
      | exactWord word =>
        have eq : v = word := ok
        rw [slotNames,arguments_cons,ih same tail lookup,eq]; rfl
      | any | bounded _ _ | choices _ =>
        cases ns with
        | nil => contradiction
        | cons n ns =>
          have found := lookup n v (List.mem_cons_self ..)
          have step := ih (ns := ns) (Nat.succ.inj same) tail
            (fun k w mem => lookup k w (List.mem_cons_of_mem _ mem))
          simp only [slotNames,arguments_cons,step,Parameter.bind]
          first
          | rw [Arg.bounded_word.mpr ⟨found,ok⟩]; rfl
          | rw [Arg.choices_word.mpr ⟨found,ok⟩]; rfl
          | simp [Arg.word,found]

theorem Layout.size {h : Port} (p : Layout h) {vs} (ok : Port.accepts h.fixed vs) :
    p.names.length = (Route.project h.fixed vs).length :=
  p.shape.trans (projected_length ok).symm

theorem Layout.read {h : Port} (p : Layout h) (vs : List UInt256) (outer : Locals)
    (ok : Port.accepts h.fixed vs) :
    arguments (locals p.names (Route.project h.fixed vs) ++ outer) (slotNames p.names h.fixed) = some vs :=
  slotWords p.shape ok (fun _ _ mem => boundLookup (p.size ok) p.distinct outer mem)

def outerBody {h : Port} (p : Layout h) (body : Expr) : Expr :=
  if p.names.isEmpty then .seq (prependFee (.fixed 1) body) .nextIter
  else .bind false (p.temps.map some) (prependFee (.fixed 1) body) (updates p.names p.temps)

def outerStack {h : Port} (p : Layout h) (ks : List Kont) := if p.names.isEmpty then ks else Kont.pop p.names.length::ks

def latchStack {h : Port} (p : Layout h) (body : Expr) (ks : List Kont) :=
  let k := if p.names.isEmpty then Kont.next .nextIter else .bind (p.temps.map some) (updates p.names p.temps)
  k :: .boundary (.repeatBody (outerBody p body)) :: outerStack p ks

private def StateAt (src : ByteArray) (h : Port) (p : Layout h) (body : Expr) (outer : Locals) (ks : List Kont)
    (x : State) (y : Machine) : Prop :=
  ∃ s old next kept, Ready src s ∧ p.names.length = (old : List UInt256).length ∧ Port.accepts h.fixed next ∧
    arguments outer h.saved.args = some kept ∧ x = raw s h.pc (next++kept) ∧ y = machine s (locals p.names old++outer) (latchStack p body ks) (.values (yielded (Route.project h.fixed next)))

private theorem exitValues {d src s h} (p : Layout h) (body : Expr) (ready : Ready src s)
    (env : Locals) (ks : List Kont) (old : List UInt256) (size : p.names.length = old.length)
    {current stack} (inside : Locally (locals p.names old++env) (latchStack p body ks) current stack)
    (result : List Scalar) :
    Silent d (machine s current stack (.transfer (some result))) (machine s env ks (.values result)) := by
  apply (inside.dropTransfer ready result).then
  let saved := locals p.names old++env
  let boundary := Kont.boundary (.repeatBody (outerBody p body))::outerStack p ks
  have discard : d.step (machine s saved (latchStack p body ks) (.transfer (some result))) =
      some (machine s saved boundary (.transfer (some result)),[]) := by
    apply liveStep ready
    cases empty : p.names.isEmpty <;> simp only [latchStack,empty,Bool.false_eq_true,ite_false,ite_true] <;> rfl
  have finish : d.step (machine s saved boundary (.transfer (some result))) =
      some (machine s saved (outerStack p ks) (.values result),[]) := liveStep ready rfl
  apply ((Silent.one discard).then (Silent.one finish)).then
  cases empty : p.names.isEmpty with
  | true =>
    have names := List.isEmpty_iff.mp empty
    simp only [outerStack,saved,locals,names,List.zip_nil_left,List.nil_append]
    exact ⟨0,.nil _⟩
  | false =>
    simp only [outerStack,empty,Bool.false_eq_true,ite_false]
    apply Silent.one
    apply liveStep ready
    change some (machine s ((locals p.names old++env).drop p.names.length) ks (.values result),[]) = _
    rw [← locals_length size,List.drop_left]

private def bodyScope {src h parent} (p : Layout h) (body : Expr) (d : Document) (outside : Locals)
    (ks : List Kont) (old : List UInt256) (count : p.names.length = old.length)
    (sc : Scope src parent d) (active : sc.valid outside ks) : Scope src (some (h.inLoop parent)) d where
  cut a b := StateAt src h p body outside ks a b ∨ sc.cut a b
  values x y atEnd := by
    rcases atEnd with ⟨_,_,_,_,_,_,_,_,_,rfl⟩|arrived
    · exact ⟨_,rfl⟩
    · exact sc.values x y arrived
  valid current stack := Locally (locals p.names old++outside) (latchStack p body ks) current stack ∧
    Stable (floor (some (h.inLoop parent))) outside current
  extend added _ _ inside safe := ⟨.extend added inside.1,inside.2.extend added safe⟩
  forward p same := by cases same; intro r mem; contradiction
  arrive port eq _ s env k vs kept ready accepted saved inside := by
    cases eq
    obtain ⟨n,steps⟩ := inside.1.dropValues ready (yielded (Route.project h.fixed vs))
    have same := inside.2 h.saved (Port.own (h.inLoop parent))
    exact Open.boundary ⟨n,_,steps,Or.inl ⟨s,old,vs,kept,ready,count,accepted,same.symm.trans saved,rfl,rfl⟩⟩
  leave dest selected s env k vs kept ready accepted saved inside := by
    have same := inside.2 dest.saved (Port.outside (h := h.inLoop parent) selected)
    cases parent with
    | none => contradiction
    | some q =>
      have regular : q.routes = [] := by
        apply List.isEmpty_iff.mp
        cases ok : q.routes.isEmpty with
        | false => simp [Port.inLoop,Option.filter,ok] at selected
        | true => rfl
      have selected : some q.toOutlet = some dest := by
        simpa [Port.inLoop,Option.filter,regular] using selected
      obtain rfl : q.toOutlet = dest := Option.some.inj selected
      have escaped := exitValues (d := d) p body ready outside ks old count inside.1 (yielded (Route.project q.fixed vs))
      apply Open.weaken (fun _ _ => Or.inr)
      exact prepend (ready.raw q.pc (vs++kept)).live escaped
        (sc.arrive q rfl regular s outside ks vs kept ready accepted (same.symm.trans saved) active)

/-- Assign a nonempty register vector just outside an arbitrary loop
    boundary. Locals below the vector may include an untouched part of
    a larger interface. -/
theorem install {d src h s} (p : Layout h) (program : Expr) (r : Ready src s)
    (outer : Locals) (ks : List Kont) (old next : List UInt256) (oldSize : p.names.length = old.length)
    (nextSize : p.names.length = next.length) (nonempty : p.names ≠ []) :
    Silent d (machine s (locals p.names old++outer)
      (.bind (p.temps.map some) (updates p.names p.temps)::.boundary (.repeatBody program)::ks)
      (.values (yielded next)))
      (machine s (locals p.names next++outer) ks (.runLoop (.repeatBody program))) := by
  have nonemptyWords : next ≠ [] := by rintro rfl; exact nonempty (List.length_eq_zero_iff.mp nextSize)
  have output : yielded next = next.map Scalar.uint := by cases next <;> first | contradiction | rfl
  rw [output]
  let e := locals p.names next++outer
  let input := locals p.temps next
  let boundary := Kont.boundary (.repeatBody program) :: ks
  have bind := bindWordsStep (d := d) (ks := boundary) (env := locals p.names old++outer) r p.temps next
    (updates p.names p.temps) (p.tempShape.symm.trans nextSize)
  have moves := updateAll (d := d) r (.pop p.temps.length::boundary) outer p.names p.temps old next
    p.tempShape oldSize nextSize p.distinct p.tempDistinct p.separate
  have size : input.length = p.temps.length := locals_length (p.tempShape.symm.trans nextSize)
  have go : d.step (machine s (input++e) (.pop p.temps.length::boundary) (.eval .nextIter)) =
      some (machine s (input++e) (.pop p.temps.length::boundary) (.transfer none),[]) := liveStep r rfl
  have restore : d.step (machine s (input++e) (.pop p.temps.length::boundary) (.transfer none)) =
      some (machine s e boundary (.transfer none),[]) := by
    apply liveStep r
    change some (machine s ((input++e).drop p.temps.length) boundary (.transfer none),[]) = _
    rw [← size,List.drop_left]
  have repeatLoop : d.step (machine s e boundary (.transfer none)) =
      some (machine s e ks (.runLoop (.repeatBody program)),[]) := liveStep r rfl
  exact (Silent.one bind).then (moves.then ((Silent.one go).then ((Silent.one restore).then (Silent.one repeatLoop))))

/-- Parallel loop assignments capture every outgoing operand first, then
    write mutable loop-carried variables only in the restored lexical scope. -/
theorem restart {d src h s} (p : Layout h) (body : Expr) (r : Ready src s)
    (outer : Locals) (ks : List Kont) (old next : List UInt256) (oldSize : p.names.length = old.length)
    (nextSize : p.names.length = next.length) :
    Silent d (machine s (locals p.names old++outer) (latchStack p body ks) (.values (yielded next)))
      (machine s (locals p.names next++outer) (outerStack p ks) (.runLoop (.repeatBody (outerBody p body)))) := by
  by_cases empty : p.names = []
  · have n : next = [] := List.length_eq_zero_iff.mp (by simpa [empty] using nextSize.symm)
    have o : old = [] := List.length_eq_zero_iff.mp (by simpa [empty] using oldSize.symm)
    subst next; subst old
    let boundary := Kont.boundary (.repeatBody (outerBody p body)) :: outerStack p ks
    have k : latchStack p body ks = .next .nextIter::boundary := by simp [latchStack,empty,boundary]
    rw [k]
    let orig := locals p.names []++outer
    have a : d.step (machine s orig (.next .nextIter::boundary) (.values (yielded []))) =
        some (machine s orig boundary (.eval .nextIter),[]) := liveStep r rfl
    have b : d.step (machine s orig boundary (.eval .nextIter)) =
        some (machine s orig boundary (.transfer none),[]) := liveStep r rfl
    exact (Silent.one a).then ((Silent.one b).then (Silent.one (liveStep r rfl)))
  rw [latchStack, show p.names.isEmpty = false from List.isEmpty_eq_false_iff.mpr empty]
  exact install p _ r _ _ _ _ oldSize nextSize empty

private theorem iteration {src h parent} (p : Layout h) (body : Region src (h.pc+1) (slotNames p.names h.fixed ++ h.saved.args) (some (h.inLoop parent)))
    (site : Valid src h.pc .JUMPDEST none) (capacity : h.fixed.length + h.saved.args.length ≤ 1024)
    (safe : floor (some (h.inLoop parent)) ≤ p.start)
    (d : Document) (s : State) (outer : Locals) (ks : List Kont) (vs kept : List UInt256)
    (saved : arguments outer h.saved.args = some kept) (ready : Ready src s) (fixed : Port.accepts h.fixed vs) (sc : Scope src parent d) (active : sc.valid outer ks) :
    let prog := outerBody p body.body
    let frontier := StateAt src h p body.body outer ks
    ∃ es x y, Segment reference (raw s h.pc (vs++kept)) es x ∧
      Segment (language d) (machine s (locals p.names (Route.project h.fixed vs)++outer) (outerStack p ks) (.runLoop (.repeatBody prog))) es y ∧
      Open d (fun a b => frontier a b ∨ sc.cut a b) x y := by
  let prog := outerBody p body.body
  let env := locals p.names (Route.project h.fixed vs)++outer
  let outside := outerStack p ks
  let latch := latchStack p body.body ks
  let lo := raw s h.pc (vs++kept)
  have size := p.size fixed
  have step := instruction ready site (show (vs++kept).length+Operation.JUMPDEST.pushArity ≤ 1024+Operation.JUMPDEST.popArity by
    change (vs++kept).length+0 ≤ 1024+0; simpa [← acceptedLength fixed,argLength saved] using capacity)
  have enter : d.step (machine s env outside (.runLoop (.repeatBody prog))) =
      some (machine s env (.boundary (.repeatBody prog)::outside) (.eval prog),[]) := liveStep ready rfl
  have bind : d.step (machine s env (.boundary (.repeatBody prog)::outside) (.eval prog)) =
      some (machine s env latch (.eval (prependFee (.fixed 1) body.body)),[]) := by
    apply liveStep ready
    cases empty : p.names.isEmpty <;> simp only [prog,outerBody,latch,latchStack,empty,Bool.false_eq_true,ite_false,ite_true] <;> rfl
  have high := firstStep ready (feeStep (d := d) (env := env) (ks := latch) ready 1 body.body)
  by_cases enough : 1 ≤ s.gasAvailable
  · let next := deduct s 1
    have live : Ready src next := ready.deduct 1
    have advance : Osaka.next lo = raw next (h.pc+1) (vs++kept) := by
      apply step.trans
      change runOp .JUMPDEST lo none = _
      unfold runOp; dsimp only
      rw [dite_eq_left (show Gas.baseCost .Osaka .JUMPDEST ≤ lo.gasAvailable from enough)]; rfl
    have low := lowStep ready advance
    rw [instructionEvents ready site] at low
    change reference.step lo = some (raw next (h.pc+1) (vs++kept),[] ++ observeExit (raw next (h.pc+1) (vs++kept))) at low
    rw [observeLive (live.raw (h.pc+1) (vs++kept))] at low
    rw [ite_eq_left enough,observeLive (ready.deduct 1)] at high
    let inner := bodyScope (src := src) p body.body d outer ks (Route.project h.fixed vs) size sc active
    have good : Stable (floor (some (h.inLoop parent))) outer env := by
      apply Stable.refl.extend
      rw [keys size]
      exact fun n m => Nat.le_trans safe (p.newer n m)
    have stable := good h.saved (Port.own (h.inLoop parent))
    have full : arguments env (slotNames p.names h.fixed ++ h.saved.args) = some (vs++kept) := by
      rw [arguments_append,stable,saved]
      change (do let a ← arguments (locals p.names (Route.project h.fixed vs)++outer) (slotNames p.names h.fixed)
                 let b ← some kept
                 return a++b) = _
      rw [p.read vs outer fixed]; rfl
    have nextBody := body.closes d next env latch (vs++kept) live full inner ⟨.root,good⟩
    obtain ⟨n,resume⟩ := resumeFirst (d := d) (env := env) (ks := latch) live body.body
    exact ⟨[],_,_,⟨0,Steps.one low⟩,scopes enter (scopes bind ⟨n,Steps.cons (a := []) high resume⟩),nextBody⟩
  · have failed : Osaka.next lo = fault lo := by
      apply step.trans
      change runOp .JUMPDEST lo none = _
      unfold runOp; dsimp only
      rw [dite_eq_right (show ¬ Gas.baseCost .Osaka .JUMPDEST ≤ lo.gasAvailable from enough)]; rfl
    have low := lowStep ready failed
    rw [instructionEvents ready site] at low
    rw [ite_eq_right enough] at high
    exact ⟨_,_,_,⟨0,Steps.one low⟩,scopes enter (scopes bind ⟨0,Steps.one high⟩),
      Open.done (ready.raw h.pc (vs++kept)).faultDone ready.faultDone⟩

private def loopTypes : Option Port → List Ty
  | none => []
  | some dest => if Route.arity dest.fixed == 0 then [.unit] else List.replicate (Route.arity dest.fixed) .number

/-- The backedge yields words in parallel. At each iteration the loop reads
    these words, not the SSA names chosen in the previous iteration. -/
def wrap {src h parentPort} (p : Layout h) (site : Valid src h.pc .JUMPDEST none)
    (capacity : h.fixed.length + h.saved.args.length ≤ 1024)
    (safe : floor (some (h.inLoop parentPort)) ≤ p.start)
    (init : List Arg) (matchInit : fitsLayout h.fixed init = true)
    (body : Region src (h.pc+1) (slotNames p.names h.fixed ++ h.saved.args) (some (h.inLoop parentPort))) :
    Region src h.pc (init++h.saved.args) parentPort where
  body := let loop := Expr.loop (loopTypes parentPort) (outerBody p body.body)
          if p.names.isEmpty then loop else .bind true (p.names.map some) (yieldExpr (Route.project h.fixed init)) loop
  closes := by
    intro d s env ks stack ready all sc active
    rw [arguments_append] at all
    cases read : arguments env init <;> simp [read] at all
    cases saved : arguments env h.saved.args <;> simp [saved] at all
    rename_i vs kept
    subst stack
    let prog := outerBody p body.body
    let loop := Expr.loop (loopTypes parentPort) prog
    let localEnv := locals p.names (Route.project h.fixed vs)++env
    have fixed := fitsLayout_words matchInit read
    have size := p.size fixed
    let cut := StateAt src h p body.body env ks
    have close : ∀ a b, cut a b →
        ∃ es u v, Segment reference a es u ∧ Segment (language d) b es v ∧
          Open d (fun a b => cut a b ∨ sc.cut a b) u v := by
      rintro _ _ ⟨evm,old,new,suffix,live,oldCount,exactWords,still,rfl,rfl⟩
      have move := restart (d := d) p body.body live env ks old (Route.project h.fixed new) oldCount (p.size exactWords)
      obtain ⟨es,u,v,left,right,next⟩ := iteration p body site capacity safe d evm env ks new suffix still live exactWords sc active
      exact ⟨es,u,v,left,move.finish right,next⟩
    obtain ⟨es,u,v,l,r,linked⟩ := iteration p body site capacity safe d s env ks vs kept saved ready fixed sc active
    have before : Silent d (machine s env ks (.eval (if p.names.isEmpty then loop else
        .bind true (p.names.map some) (yieldExpr (Route.project h.fixed init)) loop)))
        (machine s localEnv (outerStack p ks) (.runLoop (.repeatBody prog))) := by
      cases empty : p.names.isEmpty with
      | true =>
        have names := List.isEmpty_iff.mp empty
        simp only [ite_true,localEnv,locals,names,List.zip_nil_left,List.nil_append,outerStack]
        exact Silent.one (liveStep ready rfl)
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        have setup : d.step (machine s env ks (.eval (.bind true (p.names.map some) (yieldExpr (Route.project h.fixed init)) loop))) =
            some (machine s env (.bind (p.names.map some) loop::ks) (.eval (yieldExpr (Route.project h.fixed init))),[]) := liveStep ready rfl
        have bind := bindWordsStep (d := d) (env := env) (ks := ks) ready p.names (Route.project h.fixed vs) loop size
        have stackEq : outerStack p ks = .pop p.names.length::ks := by simp [outerStack,empty]
        rw [stackEq]
        have out : yielded (Route.project h.fixed vs) = (Route.project h.fixed vs).map Scalar.uint := by
          cases eq : Route.project h.fixed vs with
          | nil => rw [eq] at size; have names : p.names=[] := List.length_eq_zero_iff.mp size; simp [names] at empty
          | cons => rfl
        have values := yieldWords (d := d) (env := env)
          (ks := .bind (p.names.map some) loop::ks) ready Locally.root _ _ (projected fixed read)
        rw [out] at values
        exact (Silent.one setup).then (values.then ((Silent.one bind).then (Silent.one (liveStep ready rfl))))
    exact Open.join l (before.finish r) (Open.closeBack linked close)

end Decompiler.High.Flow.Loops
