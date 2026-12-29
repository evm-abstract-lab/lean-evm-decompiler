import Decompiler.High.Track.Control
import Decompiler.High.Track.Values
import Decompiler.Memory.BytePredicate

/-!
Follow the returning edge of an empty-revert guard. A comparison may be
tested directly or contribute one word to a bitwise OR tested for zero.
The metered prefix stays in place, including the two scoped bindings.
-/
namespace Decompiler.High.Track.BoundedGuard
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open private Context.get_push from Decompiler.High.Track.Facts
open private Fact.one Fact.two from Decompiler.High.Track.Values

structure Step (q : Context) (e : EvmLang.High.Expr) where
  next : Context
  tail : EvmLang.High.Expr
  emit : EvmLang.High.Expr → EvmLang.High.Expr
  correct : ∀ {dead v}, Tail dead next.holds tail v → Tail dead q.holds e (emit v)

variable {q : Context} {m : ByteArray} {env : Locals} {n : Nat} {k : UInt256}
  {P R : Pre} {Q : Post} {e u v : EvmLang.High.Expr} {dead : Bool} {cap : Nat}

/-- The input is still the same local, so all of its memory aliases survive. -/
private def refineInput (q : Context) (n : Nat) (k : UInt256) : Context :=
  {q with defs := q.defs.insert n (.bounded 0 k.toNat)}

private theorem get_refine (q : Context) (n : Nat) (k : UInt256) (i : Nat) :
    (refineInput q n k).get i = if i = n then .bounded 0 k.toNat else q.get i :=
  Context.get_push q n i (.bounded 0 k.toNat)

private theorem refined {w : UInt256} (pre : q.holds m env)
    (found : env.lookup n = some (.uint w)) (le : w.toNat ≤ k.toNat) :
    (refineInput q n k).holds m env := by
  refine ⟨pre.contents,⟨?_,?_⟩,pre.shared,pre.initial⟩
  · intro i val hit
    rw [get_refine]
    split
    · subst i
      exact ⟨w,Option.some.inj (hit.symm.trans found),Nat.zero_le _,le⟩
    · exact pre.definitions.1 i val hit
  · intro i word hit
    rw [get_refine] at hit
    split at hit
    · contradiction
    · exact pre.definitions.2 i word hit

private theorem paid (fees : List Fee) (part : Prefix P e e Q) :
    Prefix P (.meter fees e) (.meter fees e) Q := by
  intro src d s x a b r pre resume
  simpa only [List.map_id] using
    (metered (fees := fees) (d := d) (x := x) (a := a) (b := b) (u := e) (v := e)
      id (fun _ _ => rfl) r (fun ready eq => part ready (eq.symm ▸ pre) resume))

private def check (fees reject : List Fee) (test : EvmLang.High.Expr) : EvmLang.High.Expr :=
  .meter fees (.branch test (.literal .unit)
    (.meter reject (.apply "revert" [] [.literal (.bytes [])])))

/-- Only a true Boolean result can resume the suffix. Stuck predicates,
    failed fees and the revert are handled with the original continuations. -/
private theorem guardSeq {fees reject : List Fee}
    (ok : admissible true cap e = true)
    (pass : ∀ {m x}, P m x → fetch m x e = some (.boolean true) → R m x)
    (tail : Tail dead R u v) :
    Tail dead P (.seq (check fees reject e) u) (.seq (check fees reject e) v) := by
  refine Tail.seq (Q := fun m x _ => R m x) ?_ (fun h => h) tail
  unfold check
  apply paid
  intro src d s x a b r pre resume
  apply Run.step (liveStep r rfl) (liveStep r rfl)
  apply evaluated r ok ok (fun _ hit => hit)
  intro val hit
  cases val <;> try exact Run.stuck r.live r.live (liveStep r rfl)
  rename_i flag
  cases flag
  · have stop : Tail true P (.apply "revert" [] [.literal (.bytes [])])
        (.apply "revert" [] [.literal (.bytes [])]) := Tail.revert (limit := 0) rfl
    exact Run.step (liveStep r rfl) (liveStep r rfl)
      (paid (Q := fun m x _ => R m x) reject (Prefix.never (Q := fun m x _ => R m x) stop) r pre resume)
  · exact Run.step (liveStep r rfl) (liveStep r rfl) (Prefix.unit R r (pass pre hit) resume)

/-- Keep the relation between the bound value and its defining expression
    until we learn which way the guard went. -/
private def bound (P : Pre) (name : Nat) (rhs : EvmLang.High.Expr) : Pre := fun m x =>
  ∃ env val, x = (name,val)::env ∧ P m env ∧ fetch m env rhs = some val

private theorem bindPaid {fees : List Fee} (ok : admissible true cap e = true)
    (body : Tail dead (bound P n e) u v) :
    Tail dead P (.bind false [some n] (.meter fees e) u)
      (.bind false [some n] (.meter fees e) v) := by
  refine Tail.bind (Q := fun m x vs => P m x ∧ ∃ w, vs = [w] ∧ fetch m x e = some w)
    ?_ ?_ body
  · apply paid
    apply Prefix.pure ok ok
    exact fun _ _ _ pre hit => ⟨hit,pre,_,rfl,hit⟩
  rintro m x _ ⟨pre,w,rfl,hit⟩
  exact ⟨w,rfl,x,w,rfl,pre,hit⟩

private theorem uintInput {a : Scalar} (typed : q.get n = .unsigned) (pre : q.holds m env)
    (read : fetch m env (.var n) = some a) : ∃ w, a = .uint w :=
  Info.uint (i := q.get n) (by rw [typed]; rfl) (pre.definitions.1 n a read)

private theorem direct (typed : q.get n = .unsigned) (pre : q.holds m env)
    (hit : fetch m env (.apply "<=" [] [.var n,.literal (.uint k)]) = some (.boolean true)) :
    (refineInput q n k).holds m env := by
  obtain ⟨a,b,read,lit,cmp⟩ := Fact.two hit
  cases lit
  obtain ⟨w,rfl⟩ := uintInput typed pre read
  change some (Scalar.boolean (decide (w.toNat ≤ k.toNat))) = some (.boolean true) at cmp
  exact refined pre read (of_decide_eq_true (Scalar.boolean.inj (Option.some.inj cmp)))

private def above (n : Nat) (k : UInt256) : EvmLang.High.Expr :=
  .apply "bool.word" [] [.apply ">" [] [.var n,.literal (.uint k)]]

private theorem flagZero {flag : Scalar} (typed : q.get n = .unsigned) (pre : q.holds m env)
    (hit : fetch m env (above n k) = some flag) (zero : flag.numeric = some 0) :
    flag = .uint 0 ∧ (refineInput q n k).holds m env := by
  obtain ⟨val,test,word⟩ := Fact.one hit
  obtain ⟨a,b,read,lit,cmp⟩ := Fact.two test
  cases lit
  obtain ⟨w,rfl⟩ := uintInput typed pre read
  change some (Scalar.boolean (decide (k.toNat < w.toNat))) = some val at cmp
  cases cmp
  by_cases big : k.toNat < w.toNat
  · rw [decide_eq_true big] at word
    have eq : flag = .uint 1 := (Option.some.inj word).symm
    rw [eq] at zero
    contradiction
  · rw [decide_eq_false big] at word
    exact ⟨(Option.some.inj word).symm,refined pre read (Nat.le_of_not_lt big)⟩

/-- The comparison flag can be either operand. The other local need only
    be numeric on successful evaluation and may even be a signed scalar. -/
private theorem orZero {a b result : Scalar}
    (combined : oneValue "|" [] [a,b] = some result)
    (pass : oneValue "==" [] [result,.uint 0] = some (.boolean true)) :
    result = .uint 0 ∧ a.numeric = some 0 ∧ b.numeric = some 0 := by
  have both (x y : UInt256) (out : some (Scalar.uint (x.lor y)) = some result) :
      result = .uint 0 ∧ x = 0 ∧ y = 0 := by
    cases out
    change some (Scalar.boolean (x.lor y == 0)) = some (.boolean true) at pass
    have zero := eq_of_beq (Scalar.boolean.inj (Option.some.inj pass))
    obtain ⟨left,right⟩ := MemoryBytes.BytePredicate.lor_zero x y (by rw [zero]; rfl)
    exact ⟨congrArg Scalar.uint zero,congrArg UInt256.mk (Fin.ext left),
      congrArg UInt256.mk (Fin.ext right)⟩
  cases a <;> cases b <;> try contradiction
  all_goals
    rename_i x y
    obtain ⟨r,s,t⟩ := both x y combined
    exact ⟨r,congrArg some s,congrArg some t⟩

private def joinWords (l r : Nat) : EvmLang.High.Expr :=
  .apply "|" [] [.var l,.var r]

private def isZero (out : Nat) : EvmLang.High.Expr :=
  .apply "==" [] [.var out,.literal (.uint 0)]

private def afterOr (q : Context) (n : Nat) (k : UInt256) (flag out : Nat) : Context :=
  ((refineInput q n k).push flag (.word 0)).push out (.word 0)

private theorem newest {a b : Scalar} (read : fetch m ((n,a)::env) (.var n) = some b) :
    a = b := by simpa [fetch,readTerm,List.lookup] using read

private theorem merged {flag out l r : Nat}
    (typed : q.get n = .unsigned) (uses : l = flag ∨ r = flag)
    (pre : bound (bound q.holds flag (above n k)) out (joinWords l r) m env)
    (hit : fetch m env (isZero out) = some (.boolean true)) :
    (afterOr q n k flag out).holds m env := by
  obtain ⟨_,result,rfl,⟨env,bit,rfl,old,test⟩,joined⟩ := pre
  obtain ⟨_,_,read,lit,pass⟩ := Fact.two hit
  cases lit
  cases newest read
  obtain ⟨_,_,left,right,op⟩ := Fact.two joined
  obtain ⟨rfl,zl,zr⟩ := orZero op pass
  have zero : bit.numeric = some 0 := by
    rcases uses with rfl | rfl
    · cases newest left; exact zl
    · cases newest right; exact zr
  obtain ⟨rfl,ok⟩ := flagZero typed old test zero
  exact Context.add (Context.add ok flag (i := .word 0) rfl) out (i := .word 0) rfl

private def wrap (flag out : Nat) (first second branch tail : EvmLang.High.Expr) :
    EvmLang.High.Expr :=
  .bind false [some flag] first (.bind false [some out] second (.seq branch tail))

private theorem combined {flag out l r : Nat} {a b c d : List Fee}
    (typed : q.get n = .unsigned) (uses : l = flag ∨ r = flag)
    (tail : Tail dead (afterOr q n k flag out).holds u v) :
    Tail dead q.holds
      (wrap flag out (.meter a (above n k)) (.meter b (joinWords l r)) (check c d (isZero out)) u)
      (wrap flag out (.meter a (above n k)) (.meter b (joinWords l r)) (check c d (isZero out)) v) := by
  unfold wrap
  apply bindPaid (cap := n+1)
  · simp only [above,admissible,admissibleList,Nat.lt_succ_self,decide_true]; rfl
  apply bindPaid (cap := l+r+1)
  · have hl : l < l+r+1 := by omega
    have hr : r < l+r+1 := by omega
    simp only [joinWords,admissible,admissibleList,hl,hr,decide_true]; rfl
  refine guardSeq (cap := out+1) (fees := c) (reject := d)
    (P := bound (bound q.holds flag (above n k)) out (joinWords l r)) ?_ (merged typed uses) tail
  simp only [isZero,admissible,admissibleList,Nat.lt_succ_self,decide_true]; rfl

/-- The flag and OR result are fresh with respect to the input, the other
    operand and all tracked definitions. Either OR operand can be the flag. -/
private def fresh (q : Context) (n flag out l r : Nat) : Bool :=
  (n != flag && n != out) && (l != r && l != out && r != out) &&
    (!q.defs.contains flag && !q.defs.contains out)

/-- Return the unchanged prefix as a function of the optimized suffix.
    Only an unbounded unsigned fact is eligible for replacement. -/
def step? (q : Context) : (e : EvmLang.High.Expr) → Option (Step q e)
  | .bind false [some flag] first@(.meter a (.apply "bool.word" []
      [.apply ">" [] [.var n,.literal (.uint k)]]))
      (.bind false [some out] second@(.meter b (.apply "|" [] [.var l,.var r]))
        (.seq branch@(.meter c (.branch (.apply "==" [] [.var i,.literal (.uint z)])
          (.literal .unit) (.meter d (.apply "revert" [] [.literal (.bytes [])])))) tail)) =>
    if ok : i = out ∧ z = 0 ∧ (l = flag ∨ r = flag) then
      if fresh q n flag out l r then
        match typed : q.get n with
        | .unsigned => some ⟨afterOr q n k flag out,tail,wrap flag out first second branch,by
            subst first second branch
            obtain ⟨rfl,rfl,uses⟩ := ok
            exact fun body => combined (a := a) (b := b) (c := c) (d := d) typed uses body⟩
        | _ => none
      else none
    else none
  | .seq branch@(.meter c (.branch (.apply "<=" [] [.var n,.literal (.uint k)])
      (.literal .unit) (.meter d (.apply "revert" [] [.literal (.bytes [])])))) tail =>
    match typed : q.get n with
    | .unsigned => some ⟨refineInput q n k,tail,fun v => .seq branch v,by
        subst branch
        intro dead v body
        refine guardSeq (P := q.holds) (cap := n+1) (fees := c) (reject := d) ?_ (direct typed) body
        simp only [admissible,admissibleList,Nat.lt_succ_self,decide_true]; rfl⟩
    | _ => none
  | _ => none

private theorem distinct {i j : Nat} (known : (q.get i).interval?.isSome)
    (absent : j ∉ q.defs) : i ≠ j := by
  rintro rfl
  simp [Context.get,LocalTable.get?_eq_none absent,Info.interval?] at known

private theorem keep {i : Nat} (typed : q.get n = .unsigned) (k : UInt256)
    (known : (q.get i).interval?.isSome) : (refineInput q n k).get i = q.get i := by
  rw [get_refine,ite_eq_right]
  rintro rfl
  rw [typed] at known
  contradiction

/-- Every successful match reconstructs its source and yields an inclusive
    upper bound while preserving every old interval and exact word. -/
theorem step?_result {s : Step q e} (hit : step? q e = some s) :
    s.emit s.tail = e ∧
    (∃ name hi, q.get name = .unsigned ∧ s.next.get name = .bounded 0 hi) ∧
    ∀ i, (q.get i).interval?.isSome → s.next.get i = q.get i := by
  unfold step? at hit
  split at hit <;> try contradiction
  · rename_i flag a n k out b l r c i z d tail
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    rename_i ok freshNames typed
    cases hit
    simp [fresh] at freshNames
    obtain ⟨⟨⟨first,second⟩,_⟩,newFlag,newOut⟩ := freshNames
    refine ⟨rfl,⟨n,k.toNat,typed,?_⟩,?_⟩
    · simp [afterOr,Context.get_push,second,first,get_refine]
    · intro i known
      simp only [afterOr,Context.get_push,ite_eq_right (distinct known newOut),ite_eq_right (distinct known newFlag)]
      exact keep typed _ known
  · split at hit <;> try contradiction
    rename_i c n k d tail typed
    cases hit
    exact ⟨rfl,⟨n,k.toNat,typed,by simp [get_refine]⟩,fun _ known => keep typed _ known⟩

/-- Recognition for a direct test, with its exact endpoint and suffix. -/
theorem step?_direct (typed : q.get n = .unsigned) (k : UInt256)
    (fees reject : List Fee) (tail : EvmLang.High.Expr) :
    let emit := EvmLang.High.Expr.seq (.meter fees (.branch
      (.apply "<=" [] [.var n,.literal (.uint k)]) (.literal .unit)
      (.meter reject (.apply "revert" [] [.literal (.bytes [])]))))
    ∃ s, step? q (emit tail) = some s ∧ s.tail = tail ∧ s.emit = emit ∧
      s.next.get n = .bounded 0 k.toNat := by
  dsimp only
  rw [step?]
  split <;> try contradiction
  exact ⟨_,rfl,rfl,rfl,by simp [get_refine]⟩

/-- Both operand orders expose the same bound. Emission works for every
    replacement suffix and retains the original operand order and fees. -/
theorem step?_or {flag out l r : Nat} (typed : q.get n = .unsigned)
    (uses : l = flag ∨ r = flag) (names : n ≠ flag ∧ n ≠ out ∧ l ≠ r ∧ l ≠ out ∧ r ≠ out)
    (newFlag : flag ∉ q.defs) (newOut : out ∉ q.defs) (k : UInt256)
    (a b c d : List Fee) (tail : EvmLang.High.Expr) :
    let emit := fun v => EvmLang.High.Expr.bind false [some flag]
      (.meter a (.apply "bool.word" [] [.apply ">" [] [.var n,.literal (.uint k)]]))
      (.bind false [some out] (.meter b (.apply "|" [] [.var l,.var r]))
        (.seq (.meter c (.branch (.apply "==" [] [.var out,.literal (.uint 0)])
          (.literal .unit) (.meter d (.apply "revert" [] [.literal (.bytes [])])))) v))
    ∃ s, step? q (emit tail) = some s ∧ s.tail = tail ∧ s.emit = emit ∧
      s.next.get n = .bounded 0 k.toNat ∧ s.next.get flag = .word 0 ∧ s.next.get out = .word 0 := by
  obtain ⟨nf,no,lr,lo,ro⟩ := names
  have valid : fresh q n flag out l r = true := by simp [fresh,nf,no,lr,lo,ro,newFlag,newOut]
  dsimp only
  rw [step?,dite_eq_left ⟨rfl,rfl,uses⟩,ite_eq_left valid]
  split <;> try contradiction
  refine ⟨_,rfl,rfl,rfl,?_⟩
  simp [afterOr,Context.get_push,get_refine,nf,no]

end Decompiler.High.Track.BoundedGuard
