import Decompiler.Memory.ValueSummary

namespace Decompiler.Proof.ValueSummary
open EvmSemantics IR Flow MemoryValue

private abbrev extend (s : Shape) (tail : List Atom) : Shape := {s with stack := s.stack ++ tail}

private theorem need {i : Instruction} {n} (h : readDepth i ≤ n) : i.required ≤ n :=
  Nat.le_trans (Nat.le_max_left ..) h

theorem rule_tail (i : Instruction) (s : Shape) (tail : List Atom) (h : readDepth i ≤ s.stack.length) :
    (extend s tail).rule i = s.rule i := by
  simp only [Frame.rule,Frame.args,List.take_append_of_le_length (need h)]

private theorem moves (i : Instruction) (xs tail : List Atom) (h : readDepth i ≤ xs.length) :
    (i.specialize (xs++tail)).parallel.getD [] = (i.specialize xs).parallel.getD [] ++ tail := by
  have req := need h
  obtain ⟨op,fee,n,k,width⟩ := i
  cases op <;> try exact List.drop_append_of_le_length req
  rename_i op
  cases op with
  | carry => exact List.drop_append_of_le_length req
  | «alias» j =>
    have small : j < xs.length := by simp [readDepth] at h; omega
    simp [Instruction.specialize,List.getElem?_append_left small,List.getElem?_eq_getElem small]
  | exchange a b =>
    have ha : a < xs.length := by simp [readDepth] at h; omega
    have hb : b < xs.length := by simp [readDepth] at h; omega
    simp [Instruction.specialize,List.exchange,List.getElem?_append_left ha,List.getElem?_append_left hb,
      List.set_append_left,ha,hb]

theorem transfer_tail (i : Instruction) (s : Shape) (tail : List Atom) (h : readDepth i ≤ s.stack.length) :
    (extend s tail).transfer i () () = extend (s.transfer i () ()) tail := by
  have args : (i.specialize (s.stack++tail)).inputs = (i.specialize s.stack).inputs :=
    List.take_append_of_le_length (need h)
  have rest : (i.specialize (s.stack++tail)).remaining = (i.specialize s.stack).remaining ++ tail :=
    List.drop_append_of_le_length (need h)
  have cells : ∀ a xs, (extend s tail).nextCells a xs = s.nextCells a xs := fun _ _ => rfl
  simp only [Frame.transfer,extend,args,cells,rest,moves i s.stack tail h]
  split <;> first | rfl | (split <;> rfl)

private theorem destinations_tail (b : Body) (pc : Nat) (i : Instruction) (s : Shape) (tail : List Atom)
    (h : readDepth i ≤ s.stack.length) :
    destinations b pc (extend s tail) i = destinations b pc s i tail.length := by
  cases op : i.action <;> simp only [destinations,List.length_append,Nat.add_zero,op] <;> try rfl
  case branch cond =>
    have both : max i.required 2 ≤ s.stack.length := by simpa only [readDepth,op] using h
    have two := Nat.le_trans (Nat.le_max_right i.required 2) both
    simp only [List.getElem?_append_left (show 0 < s.stack.length by omega),
      List.getElem?_append_left (show 1 < s.stack.length by omega)]
  case system f => cases f <;> rfl

private theorem edge_tail (b : Body) (src dst : Nat) (s : Shape) (tail : List Atom) :
    (extend s tail).edge b.image.targets src dst (fun _ => ()) =
      extend (s.edge b.image.targets src dst (fun _ => ())) (edgeTail b src dst tail) := by
  by_cases fwd : src < dst <;> simp [Frame.edge,edgeTail,extend,fwd]

private theorem mapped (b : Body) (src : Nat) (s : Shape) (tail : List Atom) (ds : List Nat) :
    (ds.filterMap fun d => if d < b.statements.size then
       some (d,(extend s tail).edge b.image.targets src d (fun _ => ())) else none) =
    (ds.filterMap fun d => if d < b.statements.size then some (d,s.edge b.image.targets src d (fun _ => ())) else none).map
      (fun d => attach d (edgeTail b src d.1 tail)) := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    by_cases inside : d < b.statements.size
    · simp only [List.filterMap_cons,ite_eq_left inside,List.map_cons]
      rw [ih]
      congr 1
      exact congrArg (d,·) (edge_tail b src d s tail)
    · simpa only [List.filterMap_cons,ite_eq_right inside] using ih

theorem outgoing_tail (b : Body) (q : MemoryValue.Point) (tail : List Atom)
    (h : readDepth (b.atPC (UInt256.ofNat q.1)) ≤ q.2.stack.length) :
    outgoing b (attach q tail) = (outgoing b q tail.length).map (fun d => attach d (edgeTail b q.1 d.1 tail)) := by
  obtain ⟨pc,s⟩ := q
  change ((destinations b pc (extend s tail) _).filterMap _) = ((destinations b pc s _ tail.length).filterMap _).map _
  rw [destinations_tail b pc _ s tail h]
  simp only [transfer_tail _ s tail h]
  apply mapped

@[simp] private theorem attach_pc (q : MemoryValue.Point) (t : List Atom) : (attach q t).1 = q.1 := rfl

private theorem next_tail (b : Body) (q : MemoryValue.Point) (t : List Atom)
    (ok : readDepth (b.atPC (UInt256.ofNat q.1)) ≤ q.2.stack.length) :
    linearNext b (attach q t) = (linearNext b q t.length).map (attach · t) := by
  unfold linearNext
  rw [attach_pc,outgoing_tail b q t ok]
  cases ds : outgoing b q t.length with
  | nil => simp
  | cons d rest =>
    cases rest with
    | nil =>
      by_cases forward : q.1 < d.1 <;> cases accepted : b.image.targets.accepts d.1 <;>
        simp [edgeTail,forward,accepted] <;> split <;> rfl
    | cons => simp

private def extendSpan (span : Span) (tail : List Atom) : Span :=
  ⟨span.interior.map (attach · tail),attach span.last tail⟩

theorem walk_tail (b : Body) (q : MemoryValue.Point) (t : List Atom) (n : Nat)
    (ok : (walk b q n t.length).independent b) :
    walk b (attach q t) n = extendSpan (walk b q n t.length) t := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    cases edge : linearNext b q t.length with
    | none =>
      have h : readDepth (b.atPC (UInt256.ofNat q.1)) ≤ q.2.stack.length := by
        simpa [Span.independent,Span.points,walk,edge] using ok
      simp [walk,edge,next_tail b q t h,extendSpan]
    | some d =>
      simp only [walk,edge,Span.independent,Span.points,List.cons_append,List.all_cons,Bool.and_eq_true,
        decide_eq_true_eq] at ok
      have next := next_tail b q t ok.1
      simp only [walk,edge,next,Option.map_some,ih d ok.2,extendSpan,List.map_cons]

/-- A reused summary yields exactly the original control successors with this
    caller's words, even if a back edge widens some of them. -/
theorem exits_exact (b : Body) (q : MemoryValue.Point) (t : List Atom) (n : Nat)
    (ok : (walk b q n t.length).independent b) :
    let local_ := walk b q n t.length
    outgoing b (walk b (attach q t) n).last =
      (outgoing b local_.last t.length).map (fun d => attach d (edgeTail b local_.last.1 d.1 t)) := by
  rw [walk_tail b q t n ok]
  apply outgoing_tail
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (by simp [Span.points]))

/-- Every per-PC operand, including all memory byte sources, is exactly
    the one obtained by rerunning the span with the complete caller stack. -/
theorem rules_exact (b : Body) (q : MemoryValue.Point) (t : List Atom) (n : Nat)
    (ok : (walk b q n t.length).independent b) :
    let fact := fun (p : MemoryValue.Point) => (p.1,p.2.rule (b.atPC (UInt256.ofNat p.1)))
    (walk b (attach q t) n).points.map fact = (walk b q n t.length).points.map fact := by
  rw [walk_tail b q t n ok]
  have seq (s : Span) : (extendSpan s t).points = s.points.map (attach · t) := by simp [extendSpan,Span.points]
  simp only [seq,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro p inside
  have h := of_decide_eq_true (List.all_eq_true.mp ok p inside)
  exact congrArg (p.1,·) (rule_tail _ _ t h)

end Decompiler.Proof.ValueSummary
