import Decompiler.High.Simplify.Code
import Decompiler.High.Simplify.Alignment
import Decompiler.High.Simplify.Offsets
import Decompiler.High.Simplify.Narrow

/-!
Reduce pure scalar operations only after substitution. Distinguish an
invalid scalar read from a false condition. The rewriter checks purity
of the original expression as well as the replacement, and the reduction
law must hold for all target environments.
-/
namespace Decompiler.High.Simplify.Reduction
open EvmLang EvmLang.High EvmSemantics EVM

private def test (name : String) (x : Expr) : Expr :=
  .apply name [] [.apply "bool.word" [] [x],.literal (.uint 0)]

private def check (op : String) (v : Scalar) :=
  (oneValue "bool.word" [] [v]).bind fun w => oneValue op [] [w,.uint 0]

private theorem test_eq (name : String) (env : Locals) (x : Expr) :
    compute env (test name x) = (compute env x).bind (check name) := by
  simp only [test,compute,readTerm,readTerms]
  cases readTerm none env x with
  | none => rfl
  | some v =>
    cases v <;> rfl

private theorem negative (env : Locals) (x : Expr) :
    compute env (test "==" x) = compute env (.apply "!" [] [x]) := by
  rw [test_eq,compute,readTerm,readTerms,readTerms]
  cases readTerm none env x with
  | none => rfl
  | some v => cases v <;> first | rfl | (rename_i b; cases b <;> rfl)

private theorem boolean {op : String} {fs : List Field} {vs v}
    (signature : (pureTypes op fs).map Prod.snd = some [.boolean])
    (ok : oneValue op fs vs = some v) : ∃ b, v = .boolean b := by
  unfold pureTypes valueSignature at signature
  unfold oneValue pureValues valueEval at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨values,⟨item,found,_,_,_,_,_,kind,eq⟩,result⟩ := ok
  rw [found] at signature
  simp only [Option.map_some,Option.some.injEq] at signature
  cases eq
  simp [guard,signature] at kind
  cases values with
  | nil => contradiction
  | cons a rest =>
    simp [eq_comm] at kind
    obtain ⟨same,rfl⟩ := kind
    cases a <;> try contradiction
    simp at result
    exact ⟨_,result.symm⟩

private theorem positive (env : Locals) (op : String) (fs : List Field) (xs : List Expr)
    (kind : (pureTypes op fs).map Prod.snd = some [.boolean]) :
    compute env (test "!=" (.apply op fs xs)) = compute env (.apply op fs xs) := by
  rw [test_eq,compute,readTerm]
  cases readTerms none env xs with
  | none => rfl
  | some vs =>
    simp only [Option.bind_some]
    cases value : oneValue op fs vs with
    | none => rfl
    | some val =>
      obtain ⟨b,rfl⟩ := boolean kind value
      cases b <;> rfl

private def inverted (op alt : String) : Prop :=
  ∀ a b, (oneValue op [] [a,b]).bind (check "==") = oneValue alt [] [a,b]

private theorem bit (b : Bool) : check "==" (.boolean b) = some (.boolean (!b)) := by
  cases b <;> rfl

private def numbers (name : String) :=
  (pureTypes name []).map Prod.fst = some [.number,.number]

private theorem badPair {name : String} (typed : numbers name) (a b : Scalar)
    (bad : ¬ (Pure.ScalarKind a = .number ∧ Pure.ScalarKind b = .number)) :
    oneValue name [] [a,b] = none := by
  cases h : oneValue name [] [a,b] with
  | none => rfl
  | some _ =>
    unfold numbers pureTypes valueSignature at typed
    unfold oneValue pureValues valueEval at h
    simp only [bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,⟨_,found,_,input,_⟩,_⟩ := h
    rw [found] at typed
    simp only [Option.map_some,Option.some.injEq] at typed
    simp [guard,typed] at input
    exact False.elim (bad ⟨input.1.symm,input.2.symm⟩)

private theorem asNumber {v : Scalar} (valid : Pure.ScalarKind v = .number) :
    ∃ n, v = .uint n ∨ v = .sint n := by
  cases v <;> first | contradiction | (exact ⟨_,Or.inl rfl⟩) | (exact ⟨_,Or.inr rfl⟩)

private def yields (op : String) (f : UInt256 → UInt256 → Bool) : Prop :=
  ∀ a b, let result := some (Scalar.boolean (f a b))
         oneValue op [] [.uint a,.uint b] = result ∧
         oneValue op [] [.uint a,.sint b] = result ∧
         oneValue op [] [.sint a,.uint b] = result ∧
         oneValue op [] [.sint a,.sint b] = result

private theorem against {op alt} (left : numbers op) (right : numbers alt)
    (f g : UInt256 → UInt256 → Bool)
    (a : yields op f) (b : yields alt g) (flip : ∀ x y, (!f x y) = g x y) :
    inverted op alt := by
  intro x y
  by_cases both : Pure.ScalarKind x = .number ∧ Pure.ScalarKind y = .number
  · obtain ⟨u,rfl|rfl⟩ := asNumber both.1 <;>
      obtain ⟨v,rfl|rfl⟩ := asNumber both.2
    all_goals
      obtain ⟨aa,ab,ac,ad⟩ := a u v
      obtain ⟨ba,bb,bc,bd⟩ := b u v
      simp only [aa,ab,ac,ad,ba,bb,bc,bd,Option.bind_some,bit,flip]
  · rw [badPair left _ _ both,badPair right _ _ both]; rfl

private theorem ge (x y : UInt256) : (!decide (x < y)) = decide (y ≤ x) := by
  change (!decide (x.toNat < y.toNat)) = decide (y.toNat ≤ x.toNat)
  rw [← decide_not]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Nat.not_lt]

private theorem swap {b c : Bool} (h : (!b) = c) : (!c) = b := by simp [← h]

private theorem eq : yields "==" (· == ·) := by intro x y; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem ne : yields "!=" (· != ·) := by intro x y; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem lt : yields "<" (fun x y => decide (x < y)) := by intro x y; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem gt : yields ">" (fun x y => decide (y < x)) := by intro x y; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem le : yields "<=" (fun x y => decide (x ≤ y)) := by intro x y; exact ⟨rfl,rfl,rfl,rfl⟩
private theorem atLeast : yields ">=" (fun x y => decide (y ≤ x)) := by intro x y; exact ⟨rfl,rfl,rfl,rfl⟩

private def inverse? : (name : String) → Option {alt // inverted name alt}
  | "==" => some ⟨"!=",against rfl rfl _ _ eq ne (fun _ _ => rfl)⟩
  | "!=" => some ⟨"==",against rfl rfl _ _ ne eq (fun _ _ => swap rfl)⟩
  | "<" => some ⟨">=",against rfl rfl _ _ lt atLeast ge⟩
  | ">" => some ⟨"<=",against rfl rfl _ _ gt le (fun x y => ge y x)⟩
  | "<=" => some ⟨">",against rfl rfl _ _ le gt (fun x y => swap (ge y x))⟩
  | ">=" => some ⟨"<",against rfl rfl _ _ atLeast lt (fun x y => swap (ge x y))⟩
  | _ => none

private theorem opposite (env : Locals) (a b : Expr) {op alt} (proof : inverted op alt) :
    compute env (test "==" (.apply op [] [a,b])) = compute env (.apply alt [] [a,b]) := by
  rw [test_eq]
  simp only [compute,readTerm,readTerms]
  cases readTerm none env a <;> cases readTerm none env b <;>
    first | rfl | exact proof _ _

/-- When a comparison is inverted in place the two operand paths
    survive. A remaining logical negation wraps the old predicate. -/
inductive Projection where
  | predicate
  | negation
  | narrow
  | aligned (sumFirst inputFirst : Bool)
  | offset (outerFirst innerFirst resultFirst : Bool)

abbrev Sites := Std.HashMap (Nat × Nat) Projection

private structure Form (e : Expr) where
  name : String
  fields : List Field
  args : List Expr
  shape : Projection
  law : ∀ env, compute env e = compute env (.apply name fields args)

private def repeatedCast? :
    (name : String) → (fs : List Field) → (xs : List Expr) → Option (Form (.apply name fs xs))
  | "cast", [f], [.apply "cast" [g] [x]] =>
    if ok : f = g ∧ Narrow.supported f = true then
      some ⟨"cast",[f],[x],.narrow,by
        intro env
        rw [← ok.1]
        exact Narrow.repeated ok.2 env x⟩
    else none
  | _,_,_ => none

private def rejected (e : Expr) : Form (test "==" e) :=
  ⟨"!",[],[e],.negation,fun env => negative env e⟩

private def atZero : (op : String) → (e : Expr) → Option (Form (test op e))
  | "==", .apply name [] [a,b] =>
    match inverse? name with
    | some ⟨alt,law⟩ => some ⟨alt,[],[a,b],.predicate,fun env => opposite env a b law⟩
    | none => some (rejected _)
  | "==", e => some (rejected e)
  | "!=", .apply name fs args =>
    if ok : (pureTypes name fs).map Prod.snd = some [.boolean] then
      some ⟨name,fs,args,.predicate,fun env => positive env name fs args ok⟩
    else none
  | _,_ => none

/-- A comparison of a materialized flag with zero yields the same
    result in either operand order, including failed reads. -/
private theorem zero_left {name : String} (op : name = "==" ∨ name = "!=")
    (env : Locals) (x : Expr) :
    compute env (.apply name [] [.literal (.uint 0),.apply "bool.word" [] [x]]) =
      compute env (test name x) := by
  rw [test_eq]
  simp only [compute,readTerm,readTerms]
  rcases op with rfl|rfl <;> cases readTerm none env x with
  | none => rfl
  | some v => cases v <;> first | rfl | (rename_i b; cases b <;> rfl)

private def reflected (name : String) (x : Expr) :
    Option (Form (.apply name [] [.literal (.uint 0),.apply "bool.word" [] [x]])) := do
  if op : name = "==" ∨ name = "!=" then
    let t ← atZero name x
    return ⟨t.name,t.fields,t.args,t.shape,fun env => (zero_left op env x).trans (t.law env)⟩
  else none

private def form? (name : String) :
    (fs : List Field) → (es : List Expr) → Option (Form (.apply name fs es))
  | [], [.apply "bool.word" [] [x],.literal (.uint n)] =>
    if zero : n = 0 then zero.symm ▸ atZero name x else none
  | [], [.literal (.uint n),.apply "bool.word" [] [x]] =>
    if zero : n = 0 then zero.symm ▸ reflected name x else none
  | _,_ => none

/-- The usage census can budget the exact predicate that would replace
    a comparison with zero. Ask the rewriter itself, so the supported
    operators, arities and treatment of failed scalar reads cannot drift. -/
def zeroPredicate? (op : String) (value : Expr) :
    Option {p : Expr // ∀ env,
      compute env (.apply op [] [value,.literal (.uint 0)]) = compute env p ∧
      compute env (.apply op [] [.literal (.uint 0),value]) = compute env p} := do
  if ok : op = "==" ∨ op = "!=" then
    match (dependent := true) value with
    | .apply "bool.word" [] [x] =>
      let r ← atZero op x
      let .predicate := r.shape | none
      return ⟨.apply r.name r.fields r.args,fun env =>
        ⟨r.law env,(zero_left ok env x).trans (r.law env)⟩⟩
    | _ => none
  else none

structure Result (q : Scope) (e : Expr) where
  value : Expr
  source : Nat
  shape : Projection
  valid : Code q e value

/-- A successful substitution installed an actual word in the old
    environment. A missing or non-Boolean input would instead have
    failed, so the current target still contains the original flag. -/
private theorem savedFlag {q : Scope} {x y : Locals} {n flag : Nat} (ok : q.agree x y)
    (hit : q.subst.get? n = some (flagWord flag)) :
    ∃ b, y.lookup flag = some (.boolean b) ∧
      x.lookup n = some (.uint (if b then 1 else 0)) := by
  have known := ok n
  rw [hit] at known
  obtain ⟨_,_,read,present⟩ := known
  simp only [compute,flagWord,readTerm,readTerms] at read
  cases found : y.lookup flag with
  | none => rw [found] at read; exact False.elim (present read)
  | some v =>
    rw [found] at read
    cases v <;> try exact False.elim (present read)
    rename_i bit
    exact ⟨bit,rfl,by cases bit <;> exact read⟩

private def flagAt (q : Scope) (n : Nat) :
    Option {flag // q.subst.get? n = some (flagWord flag)} :=
  match q.subst.get? n with
  | some (.apply "bool.word" [] [.var k]) => some ⟨k,rfl⟩
  | _ => none

private def flagTest? (q : Scope) :
    (op : String) → (fs : List Field) → (es : List Expr) → Option (Result q (.apply op fs es))
  | "!=", [], [.var n,.literal (.uint z)] => do
    let ⟨flag,hit⟩ ← flagAt q n
    if zero : z = 0 then
      return ⟨.var flag,n,.predicate,.flagTest (limit := n+1)
        (by simp [simple,admissible,admissibleList,show unaryOutput "!=" [] = true from rfl]) (by
          intro x y agree
          obtain ⟨b,actual,word⟩ := savedFlag agree hit
          refine ⟨b,?_,actual⟩
          simp only [compute,readTerm,readTerms,word,zero]
          cases b <;> rfl)⟩
    else none
  | "!=", [], [.literal (.uint z),.var n] => do
    let ⟨flag,hit⟩ ← flagAt q n
    if zero : z = 0 then
      return ⟨.var flag,n,.predicate,.flagTest (limit := n+1)
        (by simp [simple,admissible,admissibleList,show unaryOutput "!=" [] = true from rfl]) (by
          intro x y agree
          obtain ⟨b,actual,word⟩ := savedFlag agree hit
          refine ⟨b,?_,actual⟩
          simp only [compute,readTerm,readTerms,word,zero]
          cases b <;> rfl)⟩
    else none
  | _,_,_ => none

/-- A complemented mask can be a very large word even when the
    enclosing expression has a short literal result. Do not first
    materialize the complement in the visible program. -/
private def numberOrMask : Expr → Bool
  | .literal (.uint _) | .apply "evm.not" [] [.literal (.uint _)] => true
  | _ => false

/-- Bound host evaluation by construction. Even a closed byte expression
    could ask for an enormous allocation. Only fixed-width word operations
    enter this evaluator. The language checks their arity and value kinds. -/
private def scalarCandidate (name : String) (xs : List Expr) : Bool :=
  match xs with
  | [.literal (.uint _)] =>
    name == "abi.ceil32" || name == "abi.dynamic_size" || name == "storage.bytes_length"
  | [a,b] =>
    numberOrMask a && numberOrMask b && match name with
      | "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>"
      | "evm.sdiv" | "evm.smod" | "evm.sar" | "evm.byte" | "evm.signextend" => true
      | _ => false
  | _ => false

/-- A closed operation needs no caller locals. Its successful evaluation
    therefore describes every environment in the simulation. -/
theorem closed_result {q : Scope} {fs : List Field} {es xs : List Expr}
    {limit : Nat} {op : String} {value : Scalar} (args : Codes q es xs)
    (safe : simple limit (.apply op fs es) = true)
    (closed : simple 0 (.apply op fs xs) = true)
    (folded : compute [] (.apply op fs xs) = some value) :
    Code q (.apply op fs es) (.literal value) := by
  apply Code.constant safe
  intro x y agree
  apply ((Code.apply (name := op) (fs := fs) args).compute_eq agree safe).trans
  exact (compute_congr (env := y) (other := []) (fun n h => (Nat.not_lt_zero n h).elim)
    _ closed).trans folded

/-- Substituted sums and products expose new address relations early.
    When a large body can share whole computations, keep less common
    operations intact until the helper boundaries have been chosen. -/
private def addressArithmetic (op : String) (es xs : List Expr) : Bool :=
  (op == "+" || op == "-" || op == "*") &&
    (match es with | [.var _,_] | [_,.var _] => true | _ => false) &&
    (xs matches [.literal (.uint _),.literal (.uint _)])

def constant? {q : Scope} {fs : List Field} {es xs : List Expr}
    (name : String) (args : Codes q es xs) (allWords : Bool) :
    Option {v : Expr // Code q (.apply name fs es) v} := do
  guard (fs.isEmpty && (if allWords then scalarCandidate name xs else addressArithmetic name es xs))
  if safe : simple 1048576 (.apply name fs es) ∧ simple 0 (.apply name fs xs) then
    match folded : compute [] (.apply name fs xs) with
    | some (.uint n) => do
      guard (n.toNat < 65536)
      return ⟨.literal (.uint n),closed_result args safe.1 safe.2 folded⟩
    | _ => none
  else none

/-- Restrict the edit to a consumed local. The origin map can then
    recover the original word, its determining predicate and the zero
    test from one replacement occurrence. -/
def apply? {q : Scope} {name : String} {fs : List Field} {es xs : List Expr}
    (args : Codes q es xs) : Option (Result q (.apply name fs es)) := do
  if name == "+" || name == "-" then
    let [a,b] := es | none
    let t ← Offsets.form? name xs
    let (.var i,.literal _) := if t.outerFirst then (b,a) else (a,b) | none
    let limit := 1048576
    if safe : fs = [] ∧ simple limit (.apply name fs es) = true ∧
        simple limit (.apply t.name [] t.args) = true then
      return ⟨.apply t.name [] t.args,i,.offset t.outerFirst t.innerFirst t.resultFirst,
        .reduce safe.2.1 safe.2.2 (by
          intro x y h
          apply ((Code.apply (name := name) (fs := fs) args).compute_eq h safe.2.1).trans
          rw [safe.1]
          exact t.law y)⟩
    return ← none
  if op : name = "&" ∧ fs = [] then
    let [a,b] := es | none
    let t ← Alignment.form? xs
    let .var i := if t.sumFirst then a else b | none
    let limit := 1048576
    if safe : simple limit (.apply name fs es) = true ∧
        simple limit (.apply t.name [] [t.arg]) = true then
      return ⟨.apply t.name [] [t.arg],i,.aligned t.sumFirst t.inputFirst,
        .reduce safe.1 safe.2 (by
          intro x y h
          apply ((Code.apply (name := name) (fs := fs) args).compute_eq h safe.1).trans
          rw [op.1,op.2]
          exact t.equal y)⟩
    return ← none
  let some i := (match es with
    | [.var i] | [.var i,.literal _] | [.literal _,.var i] => some i
    | _ => none) | none
  if let some flag := flagTest? q name fs es then return flag
  let t ← if name == "cast" then repeatedCast? name fs xs else form? name fs xs
  let limit := 1048576
  if safe : simple limit (.apply name fs es) = true ∧
      simple limit (.apply t.name t.fields t.args) = true then
    return ⟨.apply t.name t.fields t.args,i,t.shape,
      .reduce safe.1 safe.2 (by
        intro x y h
        exact ((Code.apply (name := name) (fs := fs) args).compute_eq h safe.1).trans (t.law y))⟩
  else none

end Decompiler.High.Simplify.Reduction
