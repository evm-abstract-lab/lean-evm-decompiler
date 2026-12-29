import Decompiler.High.Flow.Compile

/-!
The prefilter in Flow.withFrames can skip construction of the physical
graph. Connect its bound to the actual SSA transfer and the complete
block and use-count scans, including incomplete or malformed inputs.

For each earlier wide PUSH, count the live references plus the references
already consumed by arithmetic. A DUP can increase this total by at most
one. A SWAP preserves it, including when the stack must supply fresh entry
parameters. All tracked totals start over at each block boundary.
-/
namespace Decompiler.High.Flow.WordNames
open EvmSemantics EVM SSA
open private Decompiler.Graph.indexUsing from Decompiler.Graph
open private sameBlock widePush duplicate arithmetic advance reachesUse withFrames
  from Decompiler.High.Flow.Compile

/-! ## Physical stack references -/

private abbrev copies (p : Nat) (xs : List Ref) := xs.count (.word p)

/-- The entries synthesized below an exhausted physical stack cannot
    equal any word definition. Counting also works on underflow. -/
private theorem splitCopies (p : Nat) (s : Stack) (n : Nat) :
    copies p ((List.range n).map s.peek) + copies p (s.drop n).words = copies p s.words := by
  induction n generalizing s with
  | zero => simp [copies,Stack.drop]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    change copies p (s.peek 0 :: (List.range n).map s.pop.2.peek) +
      copies p (s.pop.2.drop n).words = _
    rw [copies,List.count_cons,Nat.add_right_comm]
    have one : copies p s.pop.2.words + (if s.peek 0 == Ref.word p then 1 else 0) = copies p s.words := by
      rcases s with ⟨base,h,(_|⟨x,xs⟩)⟩ <;> simp [copies,Stack.peek,Stack.pop,List.count_cons]
    exact congrArg (· + _) (ih s.pop.2) |>.trans one

private theorem peekCopies (p : Nat) (s : Stack) (j : Nat) :
    copies p [s.peek j] ≤ min 1 (copies p s.words) := by
  have h := splitCopies p s (j+1)
  rw [List.range_succ,List.map_append,copies,List.count_append,List.map_singleton] at h
  apply Nat.le_min.mpr
  constructor
  · exact List.count_le_length
  · unfold copies at *
    omega

private theorem swapCopies (p : Nat) (s : Stack) (j : Nat) :
    copies p (s.peek (j+1) :: (List.range j).map (fun k => s.peek (k+1)) ++
      s.peek 0 :: (s.drop (j+2)).words) = copies p s.words := by
  have h := splitCopies p s (j+2)
  rw [List.range_succ,List.range_succ_eq_map,List.map_append,List.map_cons,List.map_map] at h
  simp only [copies,List.count_append,List.count_cons,List.count_nil,List.map_singleton,
    Function.comp_def,Nat.succ_eq_add_one] at h ⊢
  omega

private def appropriate (b : UInt8) : Option Operation → Bool
  | some (.Dup _) => duplicate (op b) && !arithmetic (op b)
  | some (.Swap _) => !arithmetic (op b)
  | _ => true

/-- Reduce the physical decoder on all 256 opcodes in the kernel. -/
private theorem appropriate_opcode (b : UInt8) : appropriate b (Decode.opcodeOf b) = true := by
  have table : ∀ j : Fin 256, appropriate (UInt8.ofNat j)
      (Decode.opcodeOf (UInt8.ofNat j)) = true := by
    decide +kernel
  simpa using table ⟨b.toNat,b.toNat_lt⟩

private def inputs (i : Instr) (args : List Ref) : List Ref :=
  if arithmetic i then args else []

private def Balance (pc : Nat) (s : Stack) (i : Instr) (out : Line × Stack) : Prop :=
  out.1.pc = pc ∧ out.1.instruction = i ∧ ∀ p,
    copies p (inputs i out.1.inputs) + copies p out.2.words ≤
      copies p s.words + (if duplicate i then min 1 (copies p s.words) else 0) +
      (if pc = p then 1 else 0)

private theorem general_balance (pc : Nat) (s : Stack) (i : Instr) (n : Nat) (writes : Bool) :
    let args := (List.range n).map s.peek
    let tail := s.drop n
    Balance pc s i (if writes then (⟨pc,i,args,some (.word pc)⟩,tail.push (.word pc))
                    else (⟨pc,i,args,none⟩,tail)) := by
  cases writes <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> refine ⟨rfl,rfl,fun p => ?_⟩
  all_goals
    have eq := splitCopies p s n
    dsimp only [Stack.push,inputs]
    split <;> simp only [copies,List.count_cons,List.count_nil,beq_iff_eq,Ref.word.injEq] at * <;> omega

/-- A producer can add its own fresh name. Only a DUP can also
    increase the supply of a previously defined word. -/
private theorem bind_balance (pc : Nat) (s : Stack) (i : Instr) :
    Balance pc s i (SSA.bind pc s i) := by
  have skip : Balance pc s i (⟨pc,i,[],none⟩,s) := by
    refine ⟨rfl,rfl,fun p => ?_⟩
    simp only [inputs,ite_self,copies,List.count_nil,Nat.zero_add]
    omega
  have kind := appropriate_opcode i.opcode
  unfold SSA.bind
  cases hd : Decode.opcodeOf i.opcode with
  | none => exact skip
  | some o =>
    rw [hd] at kind
    dsimp only
    cases ok : o.availableInFork .Osaka with
    | false => exact skip
    | true =>
      have g := general_balance pc s i o.popArity (o.pushArity == 1)
      cases o <;> try exact g
      case Dup d =>
        have du : duplicate i = true ∧ arithmetic i = false := by
          rw [appropriate,Bool.and_eq_true,Bool.not_eq_true'] at kind
          exact kind
        refine ⟨rfl,rfl,fun p => ?_⟩
        change copies p (inputs i _) + copies p (s.peek d.idx.val :: s.words) ≤ _
        rw [show copies p (s.peek d.idx.val :: s.words) =
          copies p [s.peek d.idx.val] + copies p s.words from List.count_append (l₁ := [_])]
        have bound := peekCopies p s d.idx.val
        simp only [inputs,du.1,du.2,Bool.false_eq_true,ite_false,ite_true]
        change 0 + _ ≤ _
        omega
      case Swap d =>
        have na : arithmetic i = false := by
          rw [appropriate,Bool.not_eq_true'] at kind
          exact kind
        refine ⟨rfl,rfl,fun p => ?_⟩
        change copies p (inputs i _) + copies p (s.peek (d.idx.val+1) ::
          (List.range d.idx.val).map (fun j => s.peek (j+1)) ++ s.peek 0 :: (s.drop (d.idx.val+2)).words) ≤ _
        rw [swapCopies]
        simp only [inputs,na,Bool.false_eq_true,ite_false]
        change 0 + _ ≤ _
        omega

/-! ## Relating the reference counter to the published scan -/

private abbrev Names := Std.HashSet Nat
private abbrev Uses := Std.HashMap Nat Nat
private abbrev Tally := Names × Uses

private def countOne (arg : Ref) (z : Tally) : Id (ForInStep Tally) := do
  let mut selected := z.1
  let mut uses := z.2
  let .word pc := arg | return .yield (selected,uses)
  let some count := uses[pc]? | return .yield (selected,uses)
  if count == 2 then selected := selected.insert pc
  if count ≤ 2 then uses := uses.insert pc (count+1)
  return .yield (selected,uses)

private def feed (args : List Ref) (z : Tally) : Tally :=
  forIn (m := Id) args z countOne

private def track (uses : Uses) (pc : Nat) (i : Instr) :=
  if widePush i then uses.insert pc 0 else uses

private def scanLine (z : Tally) (l : Line) : Tally :=
  feed (inputs l.instruction l.inputs) (z.1,track z.2 l.pc l.instruction)

private def scanBlock (s : Names) (b : Graph.Block) : Names :=
  if b.lines.size < 6 then s
  else if !b.lines.any (fun line => 0x70 ≤ line.instruction.opcode && line.instruction.opcode ≤ 0x7f) then s
  else (b.lines.foldl scanLine (s,{})).1

private theorem asFold {α β : Type} (xs : Array α) (z : β) (step : β → α → β)
    (body : α → β → Id (ForInStep β)) (h : ∀ a b, body a b = .yield (step b a)) :
    (forIn (m := Id) xs z body).run = xs.foldl step z := by
  have eq : body = fun a b => pure (.yield (step b a)) := funext fun a => funext (h a)
  rw [eq,Array.forIn_pure_yield_eq_foldl]
  rfl

/-- The two folds reproduce the physical scan, including both short
    block guards and the cutoff on the reference counter. -/
private theorem analyze_eq (img : Graph.Image) :
    analyze img = img.blocks.foldl scanBlock {} := by
  unfold analyze
  change (forIn (m := Id) img.blocks ({} : Names) _).run = _
  apply asFold
  intro b s
  dsimp only [scanBlock]
  split
  · rfl
  split
  · rfl
  change ForInStep.yield (forIn (m := Id) b.lines ((s,{}) : Tally) _).run.1 =
    ForInStep.yield (b.lines.foldl scanLine (s,{})).1
  apply congrArg (fun z : Tally => ForInStep.yield z.1)
  apply asFold
  intro l z
  dsimp only [scanLine,track,widePush,inputs,arithmetic]
  split <;> split <;> simp_all only [Bool.not_eq_true',Bool.not_eq_false] <;> rfl

private def Few (z : Tally) (args : List Ref) : Prop :=
  ∀ p n, z.2[p]? = some n → 0 < copies p args → n + copies p args ≤ 2

private def Increment (z out : Tally) (args : List Ref) : Prop :=
  out.1 = z.1 ∧ ∀ p n, out.2[p]? = some n →
    ∃ old, z.2[p]? = some old ∧ old + copies p args = n

private theorem count_few (a : Ref) (z : Tally) (limit : Few z [a]) :
    ∃ out, countOne a z = ForInStep.yield out ∧ Increment z out [a] := by
  cases a with
  | entry =>
    refine ⟨z,rfl,rfl,fun p n h => ⟨n,h,?_⟩⟩
    simp [copies]
  | word q =>
    cases h : z.2[q]? with
    | none =>
      refine ⟨z,by simp [countOne,h]; rfl,rfl,fun p n hit => ⟨n,hit,?_⟩⟩
      have ne : q ≠ p := by rintro rfl; simp [h] at hit
      simp [copies,ne]
    | some m =>
      have low := limit q m h (by simp [copies])
      have small : m < 2 := by simp [copies] at low; omega
      refine ⟨(z.1,z.2.insert q (m+1)),?_,rfl,?_⟩
      · simp [countOne,h,Nat.ne_of_lt small,Nat.le_of_lt small]
        rfl
      intro p n hit
      simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at hit
      split at hit
      · subst p; cases hit; exact ⟨m,h,by simp [copies]⟩
      · rename_i ne
        exact ⟨n,hit,by simp [copies,ne]⟩

/-- Each reference is counted in order, including multiple copies
    supplied to one operation. The limit prevents adding a name. -/
private theorem feed_few (args : List Ref) (z : Tally) (limit : Few z args) :
    Increment z (feed args z) args := by
  induction args generalizing z with
  | nil => exact ⟨rfl,fun _ n h => ⟨n,h,rfl⟩⟩
  | cons a args ih =>
    have add (p : Nat) : copies p (a::args) = copies p [a] + copies p args :=
      List.count_append (l₁ := [a])
    obtain ⟨out,step,one⟩ := count_few a z (by
      intro p n hit pos
      have h := limit p n hit
      rw [add] at h
      omega)
    have later := ih out (by
      intro p n hit pos
      obtain ⟨old,prior,eq⟩ := one.2 p n hit
      have h := limit p old prior
      rw [add] at h
      omega)
    unfold feed
    rw [List.forIn_cons,step]
    refine ⟨later.1.trans one.1,?_⟩
    intro p n hit
    obtain ⟨m,found,eq⟩ := later.2 p n hit
    obtain ⟨old,prior,h⟩ := one.2 p m found
    exact ⟨old,prior,by rw [add]; omega⟩

/-! ## Bounding the scan of one block -/

/-- Every tracked producer lies before the next instruction. Its
    counted uses and the copies still live on the stack together
    fit under the prefilter bound. Future definitions have no copies. -/
private def Bounded (n pc : Nat) (s : Stack) (z : Tally) : Prop :=
  z.1 = {} ∧
  (∀ p, pc ≤ p → copies p s.words = 0) ∧
  ∀ p k, z.2[p]? = some k → p < pc ∧ k + copies p s.words ≤ n

private def credit (n : Nat) (i : Instr) :=
  if n == 0 then (widePush i).toNat else if duplicate i then n+1 else n

private theorem enough (n k c : Nat) (i : Instr) (old : k+c ≤ n) :
    k + (c + (if duplicate i then min 1 c else 0)) ≤ credit n i := by
  unfold credit
  cases duplicate i <;> by_cases zero : n = 0 <;> simp [zero] <;> omega

private theorem small_credit (i : Instr) (n : Nat)
    (miss : (decide (3 ≤ n) && arithmetic i) = false) (a : arithmetic i = true) :
    credit n i ≤ 2 := by
  have no : duplicate i = false := by
    simp only [arithmetic,Bool.and_eq_true,decide_eq_true_eq] at a
    have ne : ¬ 0x80 ≤ i.opcode := fun h => (show ¬ (0x80 : UInt8) ≤ 9 by decide) (UInt8.le_trans h a.2)
    simp [duplicate,ne]
  have h : n < 3 := by simpa [a] using miss
  unfold credit
  simp only [no,Bool.false_eq_true,ite_false]
  split
  · cases widePush i <;> decide
  · omega

private theorem bounded_step {pc s i l t n z} (valid : Bounded n pc s z)
    (bal : Balance pc s i (l,t)) (miss : (decide (3 ≤ n) && arithmetic i) = false) :
    Bounded (credit n i) (pc+i.size) t (scanLine z l) := by
  obtain ⟨atPC,op,bal⟩ := bal
  dsimp only at atPC op bal
  have later : pc < pc+i.size := by unfold Instr.size; omega
  have supply (p k) (hit : (track z.2 pc i)[p]? = some k) :
      p < pc+i.size ∧ k + copies p (inputs i l.inputs) + copies p t.words ≤ credit n i := by
    have used := bal p
    unfold track at hit
    by_cases eq : pc = p
    · subst p
      split at hit
      · rename_i wide
        simp at hit
        subst k
        have pos : 1 ≤ credit n i := by
          unfold credit
          split
          · simp [wide]
          · rename_i positive
            rw [beq_iff_eq] at positive
            split <;> omega
        simp [valid.2.1 pc (Nat.le_refl _)] at used
        exact ⟨later,by omega⟩
      · exact False.elim ((Nat.lt_irrefl _) (valid.2.2 _ _ hit).1)
    have prior : z.2[p]? = some k := by
      split at hit
      · simpa [Std.HashMap.getElem?_insert,eq] using hit
      · exact hit
    obtain ⟨lower,limit⟩ := valid.2.2 _ _ prior
    have more := enough _ _ _ i limit
    rw [ite_eq_right eq] at used
    exact ⟨by omega,by omega⟩
  let start : Tally := (z.1,track z.2 pc i)
  have inc := feed_few (inputs i l.inputs) start (by
    intro p k hit pos
    have avail := (supply p k hit).2
    cases a : arithmetic i with
    | false => simp [inputs,a,copies] at pos
    | true => have bound := small_credit i n miss a; omega)
  unfold scanLine
  rw [atPC,op]
  refine ⟨inc.1.trans valid.1,?_,?_⟩
  · intro p ge
    have used := bal p
    have ne : pc ≠ p := by omega
    simp [valid.2.1 p (by omega),ne] at used
    omega
  · intro p k found
    obtain ⟨old,prior,eq⟩ := inc.2 p k found
    have h := supply p old prior
    exact ⟨h.1,by omega⟩

/-! ## The state of the actual graph construction loop -/

private abbrev Table := Std.HashMap Nat Nat

/-- The loop carries the two PC maps, completed blocks, current head,
    PC, stack, pending lines, offsets and the two label indexes. -/
private abbrev IndexState := Table × Array Graph.Block × Nat × Nat × Stack × Array Line ×
  Array Nat × Table × Names × Array Nat

private def Safe (n : Nat) : IndexState → Prop
  | (_,blocks,_,pc,s,lines,_) =>
    blocks.foldl scanBlock {} = {} ∧ Bounded n pc s (lines.foldl scanLine ({},{}))

private theorem fresh (n pc : Nat) :
    Bounded n pc ⟨pc,0,[]⟩ ((#[] : Array Line).foldl scanLine ({},{})) := by
  simp [Bounded,copies]

private theorem close {n pc s lines} {blocks : Array Graph.Block}
    (done : blocks.foldl scanBlock {} = {})
    (valid : Bounded n pc s (lines.foldl scanLine ({},{}))) (head : Nat) :
    (blocks.push ⟨head,pc,lines,s⟩).foldl scanBlock {} = {} := by
  rw [Array.foldl_push,done]
  unfold scanBlock
  split
  · rfl
  split
  · rfl
  exact valid.1

private def Step (n : Nat) (r : Id (ForInStep IndexState)) : Prop :=
  ∃ state, r = ForInStep.yield state ∧ Safe n state

/-- Instantiate both callbacks below with the body and finalizer
    extracted by unification from the unfolded Graph.indexUsing. -/
private theorem index_loop (start : Nat) {ops : List Instr}
    {body : Instr → IndexState → Id (ForInStep IndexState)} {finish : IndexState → Id Graph.Image}
    (absent : reachesUse 0 ops = false)
    (step : ∀ i z n, Safe n z → (decide (3 ≤ n) && arithmetic i) = false →
      Step (advance n i) (body i z))
    (last : ∀ z n, Safe n z → (finish z).run.blocks.foldl scanBlock {} = {}) :
    (Id.run (do
      let z ← forIn ops (({},#[],start,start,⟨start,0,[]⟩,#[],#[],{},{},#[]) : IndexState) body
      finish z)).blocks.foldl scanBlock {} = {} := by
  suffices ∀ (xs : List Instr) z n, Safe n z → reachesUse n xs = false →
      (Id.run (do let u ← forIn xs z body; finish u)).blocks.foldl scanBlock {} = {} from
    this ops _ 0 ⟨by simp,fresh 0 start⟩ absent
  intro xs
  induction xs with
  | nil => exact fun z n good _ => last z n good
  | cons i xs ih =>
    intro z n good miss
    rw [reachesUse,Bool.or_eq_false_iff] at miss
    obtain ⟨t,hit,safe⟩ := step i z n good miss.1
    rw [List.forIn_cons,hit]
    exact ih t _ safe miss.2

private theorem append_line {n pc s i} {lines : Array Line}
    (live : Bounded n pc s (lines.foldl scanLine ({},{})))
    (miss : (decide (3 ≤ n) && arithmetic i) = false) :
    Bounded (credit n i) (pc+i.size) (SSA.bind pc s i).2
      ((lines.push (SSA.bind pc s i).1).foldl scanLine ({},{})) := by
  rw [Array.foldl_push]
  exact bounded_step live (bind_balance pc s i) miss

/-- For any instruction list, a negative prefilter result forces the
    full naming pass to return the exact empty set. The source bytes
    need not decode to the supplied list. -/
theorem analyze_empty (src : ByteArray) (ops : List Instr) (absent : reachesUse 0 ops = false) :
    analyze (Graph.index src ops) = {} := by
  rw [analyze_eq,Graph.index,Graph.indexAt_eq]
  unfold Decompiler.Graph.indexUsing
  apply index_loop 0 absent
  · intro i state n valid miss
    rcases state with ⟨heads,blocks,head,pc,s,lines,offsets,positions,labels,sorted⟩
    obtain ⟨done,live⟩ := valid
    dsimp only
    split
    · -- A JUMPDEST closes the previous nonempty block before its own row.
      rename_i isLabel
      have label : i.opcode = 0x5b := eq_of_beq isLabel
      have flow : boundaryAfter i = false := by unfold boundaryAfter; rw [label]; decide
      have eq : advance n i = credit 0 i := by
        simp [advance,sameBlock,credit,widePush,label]
      simp only [flow,Bool.false_eq_true,ite_false,eq]
      split
      · exact ⟨_,rfl,close done live head,append_line (fresh 0 pc) (by simp)⟩
      · rename_i empty
        have start : Bounded 0 pc s (lines.foldl scanLine ({},{})) := by
          have h : lines = #[] := by simpa using empty
          exact ⟨live.1,live.2.1,by simp [h]⟩
        exact ⟨_,rfl,done,append_line start (by simp)⟩
    · -- A terminal closes the block after recording its row.
      rename_i notLabel
      rw [beq_iff_eq] at notLabel
      have next := append_line live miss
      split
      · exact ⟨_,rfl,close done next head,fresh _ _⟩
      · rename_i flow
        have eq : advance n i = credit n i := by
          simp [advance,sameBlock,IndexedSSA.boundaryAfter_eq,notLabel,flow,credit]
        rw [eq]
        exact ⟨_,rfl,done,next⟩
  · intro state n valid
    rcases state with ⟨heads,blocks,head,pc,s,lines,offsets,positions,labels,sorted⟩
    obtain ⟨done,live⟩ := valid
    dsimp only
    split
    · exact close done live head
    · exact done

/-- A positive result also satisfies the three cheaper opcode tests
    that precede the position-sensitive prefilter. -/
private theorem needed {n ops} (yes : reachesUse n ops = true) :
    (0 < n ∨ ops.any widePush = true) ∧ ops.any arithmetic = true ∧
    (1 < n ∨ ops.any duplicate = true) := by
  induction ops generalizing n with
  | nil => contradiction
  | cons i ops ih =>
    rw [reachesUse,Bool.or_eq_true] at yes
    simp only [List.any_cons,Bool.or_eq_true]
    rcases yes with hit | later
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
      exact ⟨.inl (by omega),.inl hit.2,.inl (by omega)⟩
    obtain ⟨first,op,last⟩ := ih later
    have lim := Bool.toNat_le (widePush i)
    have zero : widePush i = false → (widePush i).toNat = 0 := by
      intro h
      rw [h]
      rfl
    unfold advance at first last
    grind

/-- Both callers supply a fresh name set. For every such input the
    actual frame planner records exactly the result of running the full
    naming pass, including when another analysis needs the graph. -/
theorem withFrames_nameWords {src} (base : SourceInfo src) (parents : Std.HashMap Nat (List Nat))
    (clear : base.nameWords = {}) :
    (withFrames base parents).nameWords = analyze (Graph.index src (decode src.data.toList)) := by
  unfold withFrames
  generalize decode src.data.toList = ops
  cases hit : reachesUse 0 ops with
  | false =>
    have empty := analyze_empty src ops hit
    dsimp only
    split
    · split
      · simp only [empty,ite_self]; rfl
      · exact clear.trans empty.symm
    · exact clear.trans empty.symm
  | true =>
    have flags := needed hit
    simp [widePush,duplicate,arithmetic] at flags
    simp [flags.1,flags.2.1,flags.2.2,hit]

end Decompiler.High.Flow.WordNames
