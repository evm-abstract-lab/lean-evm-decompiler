import Std.Data.TreeSet.Lemmas
import Decompiler.High.Track.RepeatSpec

/-!
Local value numbering for a prefix of immutable bindings. The first names
for a result stay in the table. Later bindings with the same key point
directly to those names, including each component of a tuple. Keys describe
successful results only and never replace the priced expressions.

`start`, `learned` and `bind?` maintain `Holds` at fixed memory. A hit from
`known?` proves the exact Boolean `fetch` for the original guard. The caller
supplies execution witnesses for the priced bindings and handles exits.
Matching is structural after renaming and removing result meters. The
tables use linear searches intended for short prefixes.
-/
namespace Decompiler.High.Track.Repeat.Facts
open EvmLang EvmLang.High Simplify

-- A tree also reduces in kernel replays, independent of the host word size.
private abbrev Names := Std.TreeSet Nat
private abbrev Aliases := List (Nat × Nat)

structure Context where
  used : Names := {}
  aliases : Aliases := []
  values : List (Expr × List Nat) := []
  tests : List (Expr × Bool) := []

def initial : Context := {}

private def Agree (used : Names) (x y : Locals) : Prop :=
  ∀ i ∈ used, x.lookup i = y.lookup i

private def EqualNames (as : Aliases) (x : Locals) : Prop :=
  ∀ i j, (i,j) ∈ as → x.lookup i = x.lookup j

private structure Valid (q : Context) (m : ByteArray) (x : Locals) : Prop where
  aliases : EqualNames q.aliases x
  values : ∀ e ns, (e,ns) ∈ q.values →
    ∃ vs, result m x e = some vs ∧ ns.map (fun n => x.lookup n) = vs.map some
  tests : ∀ c b, (c,b) ∈ q.tests → fetch m x c = some (.boolean b)

/-- Facts depend only on protected names. A new binder can use any other
    ID, even when the allocator does not issue names in increasing order. -/
def Holds (q : Context) (m : ByteArray) (x : Locals) : Prop :=
  ∀ y, Agree q.used x y → Valid q m y

theorem start (m : ByteArray) (x : Locals) : Holds initial m x := by
  intro y _
  exact ⟨by simp [EqualNames,initial],by simp [initial],by simp [initial]⟩

variable {q : Context} {m : ByteArray} {x y : Locals} {as : Aliases}

private theorem here (pre : Holds q m x) : Valid q m x := pre x (fun _ _ => rfl)

/-- An alias proved after the binder also describes its RHS before
    installation, provided the older name is distinct. -/
theorem Holds.before {w : Scalar} {n j : Nat} (held : Holds q m ((n,w)::x))
    (old : (n,j) ∈ q.aliases) (different : j ≠ n) : x.lookup j = some w := by
  have same := (here held).aliases n j old
  simpa [List.lookup,beq_eq_false_iff_ne.mpr different] using same.symm

private def name (as : Aliases) (i : Nat) : Nat := (as.lookup i).getD i

private theorem name_eq (ok : EqualNames as x) (i : Nat) :
    x.lookup i = x.lookup (name as i) := by
  unfold name
  cases h : as.lookup i with
  | none => rfl
  | some j =>
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
    exact ok i j (by rw [eq]; simp)

private structure Key (α : Type) where
  code : α
  used : Names

mutual
private def term (as : Aliases) (s : Names) (e : Expr) (protect : Bool := true) : Key Expr :=
  match e with
  | .var i =>
    let j := name as i
    ⟨.var j,if protect then s.insert j else s⟩
  | .apply op fs es =>
    let args := terms as s es protect
    ⟨.apply op fs args.code,args.used⟩
  | e => ⟨e,s⟩
termination_by structural e

private def terms (as : Aliases) (s : Names) (es : List Expr) (protect : Bool := true) :
    Key (List Expr) :=
  match es with
  | [] => ⟨[],s⟩
  | e::es =>
    let a := term as s e protect
    let rest := terms as a.used es protect
    ⟨a.code::rest.code,rest.used⟩
termination_by structural es
end

/-- A lookup need not add names to the protection set. Without aliases
    it can also compare the incoming expression directly. -/
private def query (as : Aliases) (c : Expr) : Expr :=
  if as.isEmpty then c else (term as {} c false).code

mutual
private theorem term_code (as : Aliases) (s t : Names) (e : Expr) :
    (term as s e).code = if as.isEmpty then e else (term as t e false).code := by
  cases e <;> try exact (ite_self _).symm
  case var => cases as <;> rfl
  case apply op fs es =>
    have eq := terms_code as s t es
    simp only [term,eq]
    split <;> rfl
termination_by structural e

private theorem terms_code (as : Aliases) (s t : Names) (es : List Expr) :
    (terms as s es).code = if as.isEmpty then es else (terms as t es false).code := by
  cases es with
  | nil => exact (ite_self _).symm
  | cons e es =>
    have head := term_code as s t e
    have tail := terms_code as (term as s e).used (term as t e false).used es
    simp only [terms,head,tail]
    split <;> rfl
termination_by structural es
end

/-- Strip meters precisely where `result` skips them. A condition and the
    elements of a tuple are scalar reads, so they use `term` instead. -/
private def rhs (as : Aliases) (s : Names) : Expr → Key Expr
  | .meter _ e => rhs as s e
  | .branch c a b =>
    let test := term as s c
    let yes := rhs as test.used a
    let no := rhs as yes.used b
    ⟨.branch test.code yes.code no.code,no.used⟩
  | .tuple es =>
    let args := terms as s es
    ⟨.tuple args.code,args.used⟩
  | e => term as s e
termination_by structural e => e

mutual
private theorem term_ok (m : ByteArray) (ok : EqualNames as x) (s : Names) (e : Expr)
    (same : Agree (term as s e).used x y) :
    Agree s x y ∧ fetch m x e = fetch m y (term as s e).code := by
  cases e <;> try exact ⟨same,rfl⟩
  case var i =>
    change Agree (s.insert (name as i)) x y at same
    exact ⟨fun j h => same j (by simp [h]),(name_eq ok i).trans (same _ (by simp))⟩
  case apply op fs es =>
    obtain ⟨old,eq⟩ := terms_ok m ok s es same
    exact ⟨old,congrArg (fun vs => vs.bind (oneValue op fs)) eq⟩
termination_by structural e

private theorem terms_ok (m : ByteArray) (ok : EqualNames as x) (s : Names) (es : List Expr)
    (same : Agree (terms as s es).used x y) :
    Agree s x y ∧ readTerms (some (.bytes m.data.toList)) x es =
      readTerms (some (.bytes m.data.toList)) y (terms as s es).code := by
  cases es with
  | nil => exact ⟨same,rfl⟩
  | cons e es =>
    obtain ⟨mid,tail⟩ := terms_ok m ok (term as s e).used es same
    obtain ⟨old,head⟩ := term_ok m ok s e mid
    refine ⟨old,?_⟩
    unfold fetch at head
    simp only [terms,readTerms,head,tail]
termination_by structural es
end

private theorem rhs_ok (m : ByteArray) (ok : EqualNames as x) (s : Names) (e : Expr)
    (same : Agree (rhs as s e).used x y) :
    Agree s x y ∧ result m x e = result m y (rhs as s e).code := by
  cases e
  case meter _ e => exact rhs_ok m ok s e same
  case tuple es => exact terms_ok m ok s es same
  case branch c a b =>
    obtain ⟨mid,no⟩ := rhs_ok m ok (rhs as (term as s c).used a).used b same
    obtain ⟨first,yes⟩ := rhs_ok m ok (term as s c).used a mid
    obtain ⟨old,test⟩ := term_ok m ok s c first
    refine ⟨old,?_⟩
    simp only [rhs,result,test,yes,no]
  all_goals
    obtain ⟨old,eq⟩ := term_ok m ok s _ same
    exact ⟨old,congrArg (fun v => v.map (fun w => [w])) eq⟩
termination_by structural e

def learn (q : Context) (c : Expr) (pass : Bool) : Context :=
  let k := term q.aliases q.used c
  {q with used := k.used, tests := (k.code,pass)::q.tests}

theorem learned {q : Context} {c : Expr} {pass : Bool} {m : ByteArray} {x : Locals}
    (pre : Holds q m x) (hit : fetch m x c = some (.boolean pass)) :
    Holds (learn q c pass) m x := by
  intro y same
  obtain ⟨old,eq⟩ := term_ok m (here pre).aliases q.used c same
  have v := pre y old
  refine ⟨v.aliases,v.values,?_⟩
  intro d b mem
  rcases List.mem_cons.mp mem with h | rest
  · cases h
    exact eq.symm.trans hit
  · exact v.tests _ _ rest

def known? (q : Context) (c : Expr) (pass : Bool) :
    Option (PLift (∀ {m x}, Holds q m x → fetch m x c = some (.boolean pass))) :=
  if q.tests.isEmpty then none else
  if found : (query q.aliases c,pass) ∈ q.tests then
    some ⟨by
      intro m x pre
      have v := here pre
      have eq := (term_ok m v.aliases q.used c (y := x) (fun _ _ => rfl)).2
      rw [term_code q.aliases q.used {} c] at eq
      exact eq.trans (v.tests _ _ found)⟩
  else none

private theorem known_iff (q : Context) (c : Expr) (pass : Bool) :
    (known? q c pass).isSome = true ↔ (query q.aliases c,pass) ∈ q.tests := by
  unfold known?
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty]
  · split <;> simp_all

theorem known_learn (q : Context) (c : Expr) (pass : Bool) :
    (known? (learn q c pass) c pass).isSome = true := by
  rw [known_iff]
  have eq : (term q.aliases q.used c).code = query q.aliases c :=
    term_code q.aliases q.used {} c
  simp [learn,eq]

private theorem outside {ns : List Nat} {vs : List Scalar} {i : Nat} (miss : i ∉ ns) :
    (ns.zip vs ++ x).lookup i = x.lookup i := by
  induction ns generalizing vs with
  | nil => rfl
  | cons n ns ih =>
    have h : i ≠ n ∧ i ∉ ns := by simpa using miss
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp [List.lookup,beq_eq_false_iff_ne.mpr h.1,ih h.2]

private theorem read_zip {ns : List Nat} {vs : List Scalar} (unique : ns.Nodup)
    (len : vs.length = ns.length) :
    ns.map (fun i => (ns.zip vs ++ x).lookup i) = vs.map some := by
  induction ns generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons n ns ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp unique
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp only [List.zip_cons_cons,List.cons_append,List.map_cons]
      rw [← ih tail (Nat.succ.inj len)]
      congr 1
      · simp
      apply List.map_congr_left
      intro i mem
      have ne : i ≠ n := fun h => miss (h ▸ mem)
      simp [List.lookup,beq_eq_false_iff_ne.mpr ne]

private theorem installed {ns : List Nat} {s : Names} {vs : List Scalar}
    (unique : ns.Nodup) (fresh : ∀ i ∈ ns, i ∉ s) (len : vs.length = ns.length)
    (same : Agree (s.insertMany ns) (ns.zip vs ++ x) y) :
    Agree s x y ∧ ns.map (fun i => y.lookup i) = vs.map some := by
  constructor
  · intro i mem
    have miss : i ∉ ns := fun h => fresh i h mem
    rw [← outside (x := x) (vs := vs) miss]
    exact same i (by simp [mem])
  · rw [← read_zip (x := x) unique len]
    exact List.map_congr_left fun i h => (same i (by simp [h])).symm

private theorem zipped {ns js : List Nat}
    (eq : ns.map (fun i => x.lookup i) = js.map (fun i => x.lookup i)) :
    EqualNames (ns.zip js) x := by
  intro i j mem
  induction ns generalizing js with
  | nil => contradiction
  | cons n ns ih =>
    cases js with
    | nil => contradiction
    | cons k js =>
      have both := List.cons.inj eq
      rcases List.mem_cons.mp mem with h | rest
      · cases h
        exact both.1
      · exact ih both.2 rest

/-- A straight copy already has a representative, even the first time
    the source local is mentioned. Other keys use the first binding. -/
private def previous? (q : Context) (e : Expr) : Option (List Nat) :=
  match e with
  | .var i => some [i]
  | _ => (q.values.find? (fun p => decide (p.1 = e))).map Prod.snd

private theorem previous_reads {e : Expr} {js : List Nat} {vs : List Scalar}
    (pre : Valid q m y) (hit : result m y e = some vs) (found : previous? q e = some js) :
    js.map (fun i => y.lookup i) = vs.map some := by
  unfold previous? at found
  split at found
  · rename_i i
    cases found
    change (y.lookup i).map (fun v => [v]) = some vs at hit
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    simp [read]
  · obtain ⟨⟨d,ns⟩,get,rfl⟩ := Option.map_eq_some_iff.mp found
    have eq : d = e := by simpa using List.find?_some get
    obtain ⟨ws,value,old⟩ := pre.values d ns (List.mem_of_find?_eq_some get)
    rw [eq,hit] at value
    cases value
    exact old

private def record (q : Context) (ns : List Nat) (k : Key Expr) : Context :=
  let used := k.used.insertMany ns
  match previous? q k.code with
  | some js => {q with used, aliases := ns.zip js ++ q.aliases}
  | none => {q with used, values := (k.code,ns)::q.values}

private theorem record_used (q : Context) (ns : List Nat) (k : Key Expr) :
    (record q ns k).used = k.used.insertMany ns := by
  unfold record
  split <;> rfl

private theorem record_ok {ns : List Nat} {k : Key Expr} {vs : List Scalar}
    (pre : Valid q m y) (hit : result m y k.code = some vs)
    (reads : ns.map (fun i => y.lookup i) = vs.map some) : Valid (record q ns k) m y := by
  unfold record
  split
  · rename_i js found
    have old := previous_reads pre hit found
    refine ⟨?_,pre.values,pre.tests⟩
    intro i j mem
    rcases List.mem_append.mp mem with new | rest
    · exact zipped (reads.trans old.symm) _ _ new
    · exact pre.aliases _ _ rest
  · refine ⟨pre.aliases,?_,pre.tests⟩
    intro e js mem
    rcases List.mem_cons.mp mem with h | rest
    · cases h
      exact ⟨_,hit,reads⟩
    · exact pre.values _ _ rest

/-- The caller supplies a successful pure result and unchanged memory.
    Reject duplicate binders and shadows of the prefix or the new key. -/
def bind? (q : Context) (ns : List Nat) (e : Expr) :
    Option {r : Context // ∀ {m x vs}, Holds q m x → result m x e = some vs →
      vs.length = ns.length → Holds r m (ns.zip vs ++ x)} :=
  let k := rhs q.aliases q.used e
  if ok : ns.Nodup ∧ ∀ i ∈ ns, i ∉ k.used then
    some ⟨record q ns k,by
      intro m x vs pre hit len y same
      rw [record_used] at same
      obtain ⟨untouched,reads⟩ := installed ok.1 ok.2 len same
      obtain ⟨old,eq⟩ := rhs_ok m (here pre).aliases q.used e untouched
      exact record_ok (pre y old) (eq.symm.trans hit) reads⟩
  else none

/-- Repeating a value under fresh names succeeds and recognizes every
    guard whose operands map back to the earlier key. -/
private theorem known_reuse {ns js : List Nat} {e c d : Expr} {pass : Bool}
    (fresh : ns.Nodup ∧ ∀ i ∈ ns, i ∉ (rhs q.aliases q.used e).used)
    (earlier : previous? q (rhs q.aliases q.used e).code = some js)
    (known : (known? q c pass).isSome = true)
    (same : query (ns.zip js ++ q.aliases) d = query q.aliases c) :
    ∃ r, bind? q ns e = some r ∧ (known? r.val d pass).isSome = true := by
  unfold bind?
  dsimp only
  rw [dite_eq_left fresh]
  refine ⟨_,rfl,?_⟩
  rw [known_iff] at known ⊢
  simpa only [record,earlier,same] using known

end Decompiler.High.Track.Repeat.Facts
