import Decompiler.High.Flow.Primitive

namespace Decompiler.High.Flow.Loops
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

private def fitsWord (a : Arg) : Parameter → Bool
  | .any => true
  | .exactWord v => a == .literal v
  | .choices labels => match a with
    | .literal v => labels.contains v.toNat
    | .choices _ known => known.all labels.contains
    | _ => false
  | .bounded lo hi =>
    let r := Bounds.interval a
    lo ≤ r.1 && r.2 ≤ hi

private theorem fitsWord_value {f a env x} (ok : fitsWord a f = true)
    (read : Arg.word env a = some x) : f.accepts x := by
  cases f with
  | any => trivial
  | exactWord v =>
    have same : a = .literal v := by simpa [fitsWord] using ok
    subst a; cases read; rfl
  | choices labels =>
    cases a <;> try contradiction
    case literal v =>
      cases read
      exact List.contains_iff_mem.mp ok
    case choices id known =>
      have mem := (Arg.choices_word.mp read).2
      exact List.contains_iff_mem.mp ((List.all_eq_true.mp (show known.all labels.contains = true from ok)) _ mem)
  | bounded lo hi =>
    have inside := Bounds.within read
    simp only [fitsWord,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨Nat.le_trans ok.1 inside.1,Nat.lt_of_lt_of_le inside.2 ok.2⟩

def fitsLayout : List Parameter → List Arg → Bool
  | [],[] => true
  | f::fs,a::xs => fitsWord a f && fitsLayout fs xs
  | _,_ => false

theorem fitsLayout_words {fs args} (yes : fitsLayout fs args = true) {env xs}
    (read : arguments env args = some xs) : Port.accepts fs xs := by
  induction fs generalizing args xs with
  | nil =>
    cases args with
    | nil => cases read; trivial
    | cons => contradiction
  | cons f fs ih =>
    cases args with
    | nil => contradiction
    | cons a args =>
      rw [arguments_cons] at read
      cases av : a.word env <;> simp [av] at read
      cases tail : arguments env args <;> simp [tail] at read
      subst xs
      rw [fitsLayout,Bool.and_eq_true] at yes
      exact ⟨fitsWord_value yes.1 av,ih yes.2 tail⟩

theorem acceptedLength {fs xs} (ok : Port.accepts fs xs) : fs.length = xs.length := by
  induction fs generalizing xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons f fs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact congrArg Nat.succ (ih ok.2)

def locals (ns : List Nat) (values : List UInt256) : Locals := ns.zip (values.map Scalar.uint)

theorem locals_length {ns ws} (sizes : ns.length = ws.length) : (locals ns ws).length = ns.length := by
  simp [locals,sizes]

private theorem zipNames (ns : List Nat) (vs : List Scalar) :
    (((ns.map some).zip vs).filterMap fun (n,v) => n.map (·,v)) = ns.zip vs := by
  induction ns generalizing vs with
  | nil => rfl
  | cons n ns ih => cases vs with
    | nil => rfl
    | cons v vs => simp [ih]

theorem bindWordsStep {d : Document} {src s env ks} (r : Ready src s) (ns : List Nat) (vals : List UInt256)
    (body : Expr) (sizes : ns.length = vals.length) :
    d.step (machine s env (.bind (ns.map some) body::ks) (.values (vals.map Scalar.uint))) =
    some (machine s (locals ns vals ++ env) (.pop ns.length::ks) (.eval body),[]) := by
  apply liveStep r
  have shape : (match ns.map some,vals.map Scalar.uint with
    | [_],[.boolean ok,.bytes bs] => [Scalar.reply ok bs]
    | _,_ => vals.map Scalar.uint) = vals.map Scalar.uint := by
    rcases ns with _|⟨n,_|⟨m,ns⟩⟩ <;> rcases vals with _|⟨v,_|⟨u,vs⟩⟩ <;> rfl
  simp only [transition]
  change (do
    let vs := (match ns.map some,vals.map Scalar.uint with | [_],[.boolean ok,.bytes bs] => [Scalar.reply ok bs] | _,_ => vals.map Scalar.uint)
    guard ((ns.map some).length == vs.length)
    let vs' : Locals := (((ns.map some).zip vs).filterMap fun (k,v) => Option.map (·,v) k)
    some (machine s (vs'++env) (.pop vs'.length::ks) (.eval body),[])) = _
  simp [shape,zipNames,locals,sizes,guard]

theorem tuple_eval {d src s env ks args vs} (r : Ready src s) (vals : arguments env args = some vs) :
    Silent d (machine s env ks (.eval (.tuple (args.map Arg.expr)))) (machine s env ks (.values (vs.map Scalar.uint))) := by
  have enter : d.step (machine s env ks (.eval (.tuple (args.map Arg.expr)))) =
      some (machine s env ks (.args .tuple [] (args.map Arg.expr)),[]) := liveStep r rfl
  have get := args_eval (d := d) (ks := ks) r .tuple args vs [] vals
  simp only [List.append_nil] at get
  have done : d.step (machine s env ks (.args .tuple (vs.map Scalar.uint).reverse [])) =
      some (machine s env ks (.values (vs.map Scalar.uint)),[]) := by
    apply liveStep r
    change some (machine s env ks (.values (vs.map Scalar.uint).reverse.reverse),[]) = _
    rw [List.reverse_reverse]
  exact (Silent.one enter).then (get.then (Silent.one done))

/-- These are precisely the immutable bindings pushed above the nearest
    structured loop while translating the straight-line body. -/
inductive Locally (base : Locals) (boundary : List Kont) : Locals → List Kont → Prop where
  | root : Locally base boundary base boundary
  | extend {env ks} (added : Locals) (old : Locally base boundary env ks) :
    Locally base boundary (added++env) (.pop added.length::ks)

theorem Locally.dropValues {d src s env ks base boundary} (r : Ready src s)
    (inside : Locally base boundary env ks) (result : List Scalar) :
    Silent d (machine s env ks (.values result)) (machine s base boundary (.values result)) := by
  induction inside with
  | root => exact ⟨0,.nil _⟩
  | @extend before stack added old ih =>
    have step : d.step (machine s (added++before) (.pop added.length::stack) (.values result)) =
        some (machine s before stack (.values result),[]) := by
      apply liveStep r
      change some (machine s ((added++before).drop added.length) stack (.values result),[]) = _
      rw [List.drop_left]
    exact (Silent.one step).then ih

theorem yieldWords {d src s env ks base tail} (r : Ready src s)
    (localScope : Locally base tail env ks) (args : List Arg) (vs : List UInt256)
    (vals : arguments env args = some vs) :
    Silent d (machine s env ks (.eval (yieldExpr args))) (machine s base tail (.values (yielded vs))) := by
  cases args with
  | nil =>
    cases vals
    have emit : d.step (machine s env ks (.eval (.literal .unit))) = some (machine s env ks (.values [.unit]),[]) := liveStep r rfl
    exact (Silent.one emit).then (localScope.dropValues r _)
  | cons a rest =>
    cases vs with
    | nil => have impossible := argLength vals; simp at impossible
    | cons v tailWords =>
      cases rest with
      | nil =>
        rw [arguments_cons] at vals
        cases value : a.word env <;> simp [value,arguments] at vals
        obtain ⟨rfl,rfl⟩ := vals
        exact (Silent.one (arg_eval r value)).then (localScope.dropValues r _)
      | cons => exact (tuple_eval r vals).then (localScope.dropValues r _)

theorem Locally.dropTransfer {d src s env ks base tail} (ready : Ready src s)
    (inside : Locally base tail env ks) (result : List Scalar) :
    Silent d (machine s env ks (.transfer (some result))) (machine s base tail (.transfer (some result))) := by
  induction inside with
  | root => exact ⟨0,Steps.nil _⟩
  | @extend before stack added previous ih =>
    have step : d.step (machine s (added++before) (.pop added.length::stack) (.transfer (some result))) =
        some (machine s before stack (.transfer (some result)),[]) := by
      apply liveStep ready
      change some (machine s ((added++before).drop added.length) stack (.transfer (some result)),[]) = _
      rw [List.drop_left]
    exact (Silent.one step).then ih

theorem prepend {d : Document} {cut x y z} (live : State.isDone x = false)
    (silent : Silent d y z) (tail : Open d cut x z) : Open d cut x y := by
  rcases Open.aligned x z tail with (⟨n,last,steps,atEnd⟩|done)|⟨es,a,b,l,r,more⟩
  · obtain ⟨m,before⟩ := silent
    exact Open.boundary ⟨n+m,last,before.append steps,atEnd⟩
  · simp_all
  · exact Open.join l (silent.finish r) more

/-- Binding new results never changes the meaning of a captured operand. -/
theorem saved_extend {env : Locals} (saved : Saved) (added : Locals)
    (safe : ∀ n ∈ added.map Prod.fst, saved.limit ≤ n) :
    arguments (added++env) saved.args = arguments env saved.args := by
  induction added with
  | nil => rfl
  | cons x xs ih =>
    have free : Fresh x.1 saved.args := by
      intro h
      obtain ⟨a,mem,bind⟩ := List.mem_map.mp h
      exact (Nat.not_lt.mpr (safe x.1 (by simp))) (saved.below a mem x.1 bind)
    rw [List.cons_append,arguments_extend free]
    exact ih (fun n m => safe n (List.mem_cons_of_mem _ m))

/-- A captured suffix has the same interpretation while evaluating either
    edge of a branch and across the lexical frames of a loop iteration. -/
def Stable (limit : Nat) (base current : Locals) : Prop :=
  ∀ saved : Saved, saved.limit ≤ limit → arguments current saved.args = arguments base saved.args

theorem Stable.refl {limit env} : Stable limit env env := fun _ _ => rfl

theorem Stable.extend {limit base env} (s : Stable limit base env) (added : Locals)
    (safe : ∀ n ∈ added.map Prod.fst, limit ≤ n) : Stable limit base (added++env) :=
  fun saved h => (saved_extend saved added (fun n m => Nat.le_trans h (safe n m))).trans (s saved h)

theorem projected_length {fs vs} (ok : Port.accepts fs vs) :
    (Route.project fs vs).length = Route.arity fs := by
  induction fs generalizing vs with
  | nil => cases vs <;> rfl
  | cons f fs ih =>
    cases vs with
    | nil => contradiction
    | cons x vs =>
      have rest := ih ok.2
      cases f <;> simp only [Route.project,Route.arity,List.length_cons,rest]

theorem projected {env fs args xs} (ok : Port.accepts fs xs)
    (read : arguments env args = some xs) :
    arguments env (Route.project fs args) = some (Route.project fs xs) := by
  induction fs generalizing args xs with
  | nil => cases args <;> cases xs <;> rfl
  | cons f fs ih =>
    cases args with
    | nil => cases read; contradiction
    | cons a args =>
      rw [arguments_cons] at read
      cases av : a.word env <;> simp [av] at read
      cases tail : arguments env args <;> simp [tail] at read
      subst xs
      have rest := ih ok.2 tail
      cases f <;> simp only [Route.project,arguments_cons,av,rest] <;> rfl

/-- Send only the changing components of the active prefix. Each arrival has to exhibit the very
    same captured operands. Matching a stack height alone is insufficient. -/
def back {src} (h : Port) (ordinary : h.routes = []) (slots : List Arg)
    (matchOK : fitsLayout h.fixed slots = true) :
    Region src h.pc (slots++h.saved.args) (some h) where
  body := yieldExpr (Route.project h.fixed slots)
  closes := by
    intro d s env ks xs ready vals sc inside
    rw [arguments_append] at vals
    cases prefixOK : arguments env slots <;> simp [prefixOK] at vals
    cases suffixOK : arguments env h.saved.args <;> simp [suffixOK] at vals
    subst xs
    exact prepend (ready.raw h.pc _).live (yieldWords ready Locally.root _ _ (projected (fitsLayout_words matchOK prefixOK) prefixOK))
      (sc.arrive h rfl ordinary s env ks _ _ ready (fitsLayout_words matchOK prefixOK) suffixOK inside)

private def input : Arg → Arg
  | .literal v => .literal v
  | .local n | .signed n _ | .bounded n .. | .fragment n .. | .choices n _ => .local n

private theorem inputWord {env a v} (ok : Arg.word env a = some v) :
    Arg.word env (input a) = some v := by
  cases a with
  | literal | «local» => exact ok
  | signed => simp [input,Arg.word,(Arg.signed_word.mp ok).1]
  | bounded => simp [input,Arg.word,(Arg.bounded_word.mp ok).1]
  | fragment => simp [input,Arg.word,(Arg.fragment_word.mp ok).1]
  | choices => simp [input,Arg.word,(Arg.choices_word.mp ok).1]

private theorem reverseInputs {env args xs} (vals : arguments env args = some xs) :
    arguments env args.reverse = some xs.reverse := by
  induction args generalizing xs with
  | nil => cases vals; rfl
  | cons a args ih =>
    rw [arguments_cons] at vals
    cases hit : a.word env <;> cases more : arguments env args <;> simp [hit,more] at vals
    subst xs
    rw [List.reverse_cons,arguments_append,ih more,arguments_cons,hit,List.reverse_cons]
    rfl

private theorem divideInputs {env args xs} (vals : arguments env args = some xs) (n : Nat) :
    arguments env ((args.take n).map input) = some (xs.take n) ∧
    arguments env (args.drop n) = some (xs.drop n) := by
  induction n generalizing args xs with
  | zero => exact ⟨rfl,vals⟩
  | succ n ih =>
    cases args with
    | nil => cases vals; exact ⟨rfl,rfl⟩
    | cons a args =>
      rw [arguments_cons] at vals
      cases hit : a.word env <;> cases more : arguments env args <;> simp [hit,more] at vals
      subst xs
      obtain ⟨one,two⟩ := ih more
      rw [List.take_succ_cons,List.map_cons,arguments_cons,inputWord hit,one]
      exact ⟨rfl,two⟩

/-- Omit only registers read back from their exact incoming names.
    Require the prefix match at every arrival, after removing the
    destination's own fixed constants. Retained range facts do not
    license replacing a word with another word of the same width. -/
def forwardCells? {src} (h : Port) (r : Route) (chosen : r ∈ h.routes)
    (slots : List Arg) (matchOK : fitsLayout r.fixed slots = true) :
    Option (Framed src r.pc slots (some h) r.cells) :=
  let words := r.ordered slots
  let n := h.saved.args.length
  if keep : (words.take n).map input = h.saved.args then
    some {
      body := yieldExpr (.literal r.tag::(words.drop n ++ List.replicate r.padding (.literal 0)))
      closes := by
        intro d s env ks xs ready vals cells sc inside
        have zeros (m : Nat) : arguments env (List.replicate m (.literal 0)) =
            some (List.replicate m 0) := by
          induction m with
          | zero => rfl
          | succ m ih => rw [List.replicate_succ,arguments_cons,ih,List.replicate_succ]; rfl
        have ok := fitsLayout_words matchOK vals
        have read : arguments env words = some (r.ordered xs) := reverseInputs (projected ok vals)
        obtain ⟨same,after⟩ := divideInputs read n
        rw [keep] at same
        have send : arguments env (.literal r.tag::(words.drop n ++ List.replicate r.padding (.literal 0))) =
            some (r.send xs n) := by
          rw [arguments_cons,arguments_append,after,zeros]; rfl
        exact prepend (ready.raw r.pc xs).live (yieldWords ready Locally.root _ _ send)
          (sc.forward h rfl r chosen s env ks xs ready ok cells same inside) }
  else none

/-- The stack-only builder cannot transfer into a region with
    undischarged memory requirements. -/
def forward? {src} (h : Port) (r : Route) (chosen : r ∈ h.routes)
    (slots : List Arg) (matchOK : fitsLayout r.fixed slots = true) :
    Option (Region src r.pc slots (some h)) := do
  if empty : r.cells = [] then
    let result ← forwardCells? (src := src) h r chosen slots matchOK
    return Framed.region (empty ▸ result)
  none

def leaveLoop {src} {h : Port} {q} (known : h.exit = some q) (slots : List Arg)
    (matchOK : fitsLayout q.fixed slots = true) :
    Region src q.pc (slots++q.saved.args) (some h) where
  body := .exitLoop (yieldExpr (Route.project q.fixed slots))
  closes := by
    intro d s env ks xs ready vals sc inside
    rw [arguments_append] at vals
    cases prefixOK : arguments env slots <;> simp [prefixOK] at vals
    cases suffixOK : arguments env q.saved.args <;> simp [suffixOK] at vals
    rename_i sent kept
    subst xs
    have enter : d.step (machine s env ks (.eval (.exitLoop (yieldExpr (Route.project q.fixed slots))))) =
        some (machine s env (.leave::ks) (.eval (yieldExpr (Route.project q.fixed slots))),[]) := liveStep ready rfl
    have give : d.step (machine s env (.leave::ks) (.values (yielded (Route.project q.fixed sent)))) =
        some (machine s env ks (.transfer (some (yielded (Route.project q.fixed sent)))),[]) := liveStep ready rfl
    apply prepend (ready.raw q.pc _).live ((Silent.one enter).then
      ((yieldWords ready Locally.root _ _ (projected (fitsLayout_words matchOK prefixOK) prefixOK)).then (Silent.one give)))
    exact sc.leave q known s env ks sent kept ready (fitsLayout_words matchOK prefixOK) suffixOK inside

end Decompiler.High.Flow.Loops
