import Decompiler.High.Flow.Primitive

namespace Decompiler.High.Flow.Loops
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

def fitsLayout : List (Option UInt256) → List Arg → Bool
  | [],[] => true
  | none::fs,_::xs => fitsLayout fs xs
  | some v::fs,.literal w::xs => v == w && fitsLayout fs xs
  | _,_ => false

theorem fitsLayout_words {fs args} (yes : fitsLayout fs args = true) {env xs}
    (read : arguments env args = some xs) : Port.accepts fs xs := by
  induction fs generalizing args xs with
  | nil =>
    cases args with
    | nil => cases read; trivial
    | cons => contradiction
  | cons fix fs ih =>
    cases args with
    | nil => cases fix <;> contradiction
    | cons a args =>
      rw [arguments_cons] at read
      cases av : a.word env <;> simp [av] at read
      cases tail : arguments env args <;> simp [tail] at read
      subst xs
      cases fix with
      | none => exact ih yes tail
      | some v =>
        cases a with
        | «local» | signed => contradiction
        | literal w =>
          have ok : v=w ∧ fitsLayout fs args = true := by simpa [fitsLayout] using yes
          cases av
          exact ⟨ok.1,ih ok.2 tail⟩

theorem acceptedLength {fs xs} (ok : Port.accepts fs xs) : fs.length = xs.length := by
  induction fs generalizing xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons f fs ih =>
    cases xs with
    | nil => cases f <;> contradiction
    | cons x xs => cases f <;> first | exact congrArg Nat.succ (ih ok) | exact congrArg Nat.succ (ih ok.2)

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
      exact (tuple_eval r vals).then (localScope.dropValues r _)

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

def back {src} (h : Port) (slots : List Arg) (matchOK : fitsLayout h.fixed slots = true) : Region src h.pc slots (some h) where
  body := yieldExpr slots
  closes := fun _ s env ks xs ready vals sc inside =>
    prepend (ready.raw h.pc xs).live (yieldWords ready Locally.root slots xs vals)
      (sc.arrive h rfl s env ks xs ready (fitsLayout_words matchOK vals) inside)

def leaveLoop {src} {h : Port} {pc fixed} (known : h.exit = some (pc,fixed)) (slots : List Arg)
    (matchOK : fitsLayout fixed slots = true) : Region src pc slots (some h) where
  body := .exitLoop (yieldExpr slots)
  closes := by
    intro d s env ks xs ready vals sc inside
    have enter : d.step (machine s env ks (.eval (.exitLoop (yieldExpr slots)))) =
        some (machine s env (.leave::ks) (.eval (yieldExpr slots)),[]) := liveStep ready rfl
    have give : d.step (machine s env (.leave::ks) (.values (yielded xs))) =
        some (machine s env ks (.transfer (some (yielded xs))),[]) := liveStep ready rfl
    apply prepend (ready.raw pc xs).live ((Silent.one enter).then ((yieldWords ready Locally.root slots xs vals).then (Silent.one give)))
    exact sc.leave pc fixed known s env ks xs ready (fitsLayout_words matchOK vals) inside

end Decompiler.High.Flow.Loops
