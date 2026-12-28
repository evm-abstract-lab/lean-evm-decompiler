import Decompiler.High.Track.RepeatCompare

/-! Weaken an observed unsigned comparison. Both numeric reads come from
    the earlier Boolean result. Only a literal threshold may change. -/
namespace Decompiler.High.Track.Repeat.Facts
open EvmLang EvmLang.High EvmSemantics Simplify
open private eq ne lt gt le ge from Decompiler.High.Track.RepeatCompare
open private query here Valid.tests Valid.aliases term_ok term_code from Decompiler.High.Track.RepeatFacts

private structure Signs where
  below : Bool
  equal : Bool
  above : Bool

private abbrev Signs.allows (s : Signs) (x y : Nat) : Prop :=
  (x < y ∧ s.below) ∨ (x = y ∧ s.equal) ∨ (y < x ∧ s.above)

private def Signs.subset (s t : Signs) : Bool :=
  decide ((s.below → t.below) ∧ (s.equal → t.equal) ∧ (s.above → t.above))

private theorem Signs.weaken {s t : Signs} {x y : Nat} (sub : s.subset t = true)
    (h : s.allows x y) : t.allows x y := by
  obtain ⟨l,e,r⟩ := of_decide_eq_true sub
  exact h.imp (And.imp_right l) (Or.imp (And.imp_right e) (And.imp_right r))

-- Project the three possible regions around n onto those around m.
-- The open interval between adjacent literals is empty. All successor
-- arithmetic is on Nat, including the upper endpoint of the word range.
private def Signs.shift (s : Signs) (n m : Nat) : Signs :=
  ⟨decide ((s.below ∧ 0 < n ∧ 0 < m) ∨ (s.equal ∧ n < m) ∨ (s.above ∧ n+1 < m)),
   decide (s.allows m n),
   decide ((s.below ∧ m+1 < n) ∨ (s.equal ∧ m < n) ∨
     (s.above ∧ n+1 < UInt256.size ∧ m+1 < UInt256.size))⟩

private theorem Signs.shift_ok {s : Signs} {x n m : Nat} (bound : x < UInt256.size)
    (h : s.allows x n) : (s.shift n m).allows x m := by
  rcases Nat.lt_trichotomy x m with l | rfl | r
  · refine .inl ⟨l,decide_eq_true ?_⟩
    rcases h with ⟨hn,b⟩ | ⟨hn,b⟩ | ⟨hn,b⟩
    · exact .inl ⟨b,by omega,by omega⟩
    · exact .inr (.inl ⟨b,by omega⟩)
    · exact .inr (.inr ⟨b,by omega⟩)
  · exact .inr (.inl ⟨rfl,decide_eq_true h⟩)
  · refine .inr (.inr ⟨r,decide_eq_true ?_⟩)
    rcases h with ⟨hn,b⟩ | ⟨hn,b⟩ | ⟨hn,b⟩
    · exact .inl ⟨b,by omega⟩
    · exact .inr (.inl ⟨b,by omega⟩)
    · exact .inr (.inr ⟨b,by omega,by omega⟩)

private structure Check where
  left : Expr
  right : Expr
  signs : Signs

private def Check.observed (g : Check) (m : ByteArray) (x : Locals) : Prop :=
  ∃ u v, (fetch m x g.left).bind Scalar.numeric = some u ∧
    (fetch m x g.right).bind Scalar.numeric = some v ∧ g.signs.allows u.toNat v.toNat

-- Only Boolean comparisons with unsigned word semantics. The numeric
-- projections in RepeatCompare also cover .sint and reject non-numbers.
private def signs? (op : String) (pass : Bool) : Option Signs :=
  match op with
  | "==" => some ⟨!pass,pass,!pass⟩
  | "!=" => some ⟨pass,!pass,pass⟩
  | "<"  => some ⟨pass,!pass,!pass⟩
  | ">"  => some ⟨!pass,!pass,pass⟩
  | "<=" => some ⟨pass,pass,!pass⟩
  | ">=" => some ⟨!pass,pass,pass⟩
  | _ => none

private theorem signs_ok {op pass s} (entry : signs? op pass = some s) (a b : Expr) (m x) :
    fetch m x (.apply op [] [a,b]) = some (.boolean pass) ↔
      Check.observed ⟨a,b,s⟩ m x := by
  have word (u v : UInt256) : u = v ↔ u.toNat = v.toNat :=
    ⟨fun h => congrArg UInt256.toNat h,fun h => congrArg UInt256.mk (Fin.ext h)⟩
  unfold signs? at entry
  split at entry <;> cases entry
  all_goals
    first | rw [eq] | rw [ne] | rw [lt] | rw [gt] | rw [le] | rw [ge]
    apply exists_congr
    intro u
    apply exists_congr
    intro v
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    cases pass <;> simp [Signs.allows, bne_iff_ne, Ne, word] <;> omega

private theorem negated {m x c pass} :
    fetch m x (.apply "!" [] [c]) = some (.boolean pass) ↔
      fetch m x c = some (.boolean (!pass)) := by
  unfold fetch
  rw [readTerm]
  cases h : readTerm (some (.bytes m.data.toList)) x c with
  | none => simp [readTerms,h]
  | some v =>
    simp only [readTerms,h]
    cases v <;> try (change none = some (Scalar.boolean pass) ↔ _; simp)
    case boolean b => cases b <;> cases pass <;> decide

private def view? : (c : Expr) → (pass : Bool) →
    Option {g : Check // ∀ m x, fetch m x c = some (.boolean pass) ↔ g.observed m x}
  | .apply op [] [a,b],pass => do
    let ⟨s,h⟩ ← (signs? op pass).attach
    return ⟨⟨a,b,s⟩,signs_ok h a b⟩
  | .apply "!" [] [c],pass => do
    let ⟨g,h⟩ ← view? c (!pass)
    return ⟨g,fun m x => negated.trans (h m x)⟩
  | _,_ => none
termination_by structural c => c

private def Check.swap (g : Check) : Check :=
  ⟨g.right,g.left,⟨g.signs.above,g.signs.equal,g.signs.below⟩⟩

private theorem Check.swapped {g : Check} {m x} (h : g.observed m x) : g.swap.observed m x := by
  obtain ⟨u,v,a,b,test⟩ := h
  refine ⟨v,u,b,a,?_⟩
  rcases test with l | ⟨same,e⟩ | r
  · exact .inr (.inr l)
  · exact .inr (.inl ⟨same.symm,e⟩)
  · exact .inl r

private def Check.aligned (p t : Check) : Bool :=
  decide (p.left = t.left) &&
    match p.right,t.right with
    | .literal (.uint n),.literal (.uint k) => (p.signs.shift n.toNat k.toNat).subset t.signs
    | b,d => decide (b = d) && p.signs.subset t.signs

private theorem Check.aligned_ok {p t : Check} {m x} (ok : p.aligned t = true)
    (h : p.observed m x) : t.observed m x := by
  obtain ⟨u,v,a,b,test⟩ := h
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨same,rest⟩ := ok
  rw [same] at a
  split at rest
  · rename_i n k left right
    rw [left] at b
    have eq : n = v := Option.some.inj b
    subst v
    refine ⟨u,k,a,?_,Signs.weaken rest (Signs.shift_ok u.val.isLt test)⟩
    rw [right]
    rfl
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at rest
    obtain ⟨same,sub⟩ := rest
    rw [same] at b
    exact ⟨u,v,a,b,Signs.weaken sub test⟩

-- Reversing the target adds a case only if its left threshold can change.
private def Check.implies (p t : Check) : Bool :=
  p.aligned t || p.swap.aligned t ||
    ((match t.left with | .literal (.uint _) => true | _ => false) &&
      (p.aligned t.swap || p.swap.aligned t.swap))

private theorem Check.implies_ok {p t : Check} {m x} (ok : p.implies t = true)
    (h : p.observed m x) : t.observed m x := by
  simp only [implies,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with (ok | ok) | ⟨_,ok | ok⟩
  · exact aligned_ok ok h
  · exact aligned_ok ok (swapped h)
  · exact swapped (aligned_ok ok h)
  · exact swapped (aligned_ok ok (swapped h))

private def scan (q : Context) (t : Check) : Nat → (ts : List (Expr × Bool)) → ts ⊆ q.tests →
    Option (PLift (∀ {m x}, Holds q m x → t.observed m x))
  | fuel+1,(c,b)::ts,sub =>
    (do
      let ⟨p,law⟩ ← view? c b
      if ok : p.implies t then
        return ⟨fun pre => Check.implies_ok ok ((law ..).mp
          (Valid.tests (here pre) c b (sub (List.mem_cons_self ..))))⟩
      else none) <|> scan q t fuel ts (fun _ h => sub (List.mem_cons_of_mem _ h))
  | _,_,_ => none

/-- Scan at most eight recent guards. Normalize aliases once on the
    requested operands, after rejecting unsupported comparison shapes. -/
def knownRange? (q : Context) (c : Expr) (pass : Bool) :
    Option (PLift (∀ {m x}, Holds q m x → fetch m x c = some (.boolean pass))) := do
  guard (!q.tests.isEmpty)
  let ⟨t,law⟩ ← view? c pass
  let g := {t with left := query q.aliases t.left, right := query q.aliases t.right}
  let hit ← scan q g 8 q.tests (fun _ h => h)
  -- As in knownComparison?, avoid looking up primitive signatures on misses.
  guard (comparisonOperand t.left && comparisonOperand t.right)
  return ⟨by
    intro m x pre
    have same (e : Expr) : fetch m x e = fetch m x (query q.aliases e) := by
      have h := (term_ok m (Valid.aliases (here pre)) q.used e (y := x) (fun _ _ => rfl)).2
      rw [term_code q.aliases q.used {} e] at h
      exact h
    apply (law m x).mpr
    unfold Check.observed
    rw [same t.left,same t.right]
    exact hit.down pre⟩

open private term terms Key.code from Decompiler.High.Track.RepeatFacts

private theorem recent (q : Context) {op cmp pass flag s t} {a b d : Expr}
    (old : signs? op pass = some s) (new : signs? cmp flag = some t)
    (l : comparisonOperand a = true) (r : comparisonOperand d = true)
    (step : (Check.mk (query q.aliases a) (query q.aliases b) s).aligned
      ⟨query q.aliases a,query q.aliases d,t⟩ = true) :
    (knownRange? (learn q (.apply op [] [a,b]) pass) (.apply cmp [] [a,d]) flag).isSome = true := by
  have key (ns) (e : Expr) : Key.code (term q.aliases ns e) = query q.aliases e :=
    term_code q.aliases ns {} e
  simp only [learn,term,terms]
  simp [knownRange?,key,guard,view?,Option.attach_eq_some _ ⟨s,old⟩,
    Option.attach_eq_some _ ⟨t,new⟩,l,r,scan,Check.implies,step]

/-- A lower bound excludes every smaller unsigned threshold. -/
theorem knownRange?_lower (q : Context) {a : Expr} (left : comparisonOperand a = true)
    {n k : UInt256} (less : k.toNat < n.toNat) :
    let p := learn q (.apply ">=" [] [a,.literal (.uint n)]) true
    (knownRange? p (.apply ">" [] [a,.literal (.uint k)]) true).isSome = true ∧
    (knownRange? p (.apply "!=" [] [a,.literal (.uint k)]) true).isSome = true := by
  have lit (i : UInt256) : query q.aliases (.literal (.uint i)) = .literal (.uint i) := by
    simp [query,term]
  constructor <;> refine recent q rfl rfl left rfl ?_ <;>
    simp [Check.aligned,lit,Signs.shift,Signs.subset,Signs.allows] <;> omega

/-- The same operands may be partial or compound. A hit needs no static
    proof that either one evaluates successfully. -/
theorem knownRange?_pair (q : Context) {a b : Expr} (left : comparisonOperand a = true)
    (right : comparisonOperand b = true) :
    let hit := fun op cmp =>
      (knownRange? (learn q (.apply op [] [a,b]) true) (.apply cmp [] [a,b]) true).isSome = true
    hit "<" "<=" ∧ hit "<" "!=" ∧ hit "==" ">=" := by
  refine ⟨recent q rfl rfl left right ?_,recent q rfl rfl left right ?_,
    recent q rfl rfl left right ?_⟩
  all_goals
    simp only [Check.aligned]
    split <;> simp_all [Signs.shift,Signs.subset,Signs.allows]

end Decompiler.High.Track.Repeat.Facts
