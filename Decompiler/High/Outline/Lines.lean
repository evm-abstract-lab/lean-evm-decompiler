import Decompiler.High.Outline.EndOperand

/-!
Move linear, private computations to an explicit function body. Every
store becomes a fresh byte value. The old frame may have changed its
memory while the function is still computing the next byte image.
The two machines agree on all other state after every payment.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

/-- The absence of a name represents assignment to the frame buffer. -/
structure Line where
  name : Option Nat
  fees : List Fee
  value : Expr

def Line.wrap (line : Line) (tail : Expr) : Expr :=
  match line.name with
  | some n => .bind false [some n] (Meters line.fees line.value) tail
  | none => .seq (Meters line.fees (.setBuffer line.value)) tail

def block (lines : List Line) (tail : Expr) := lines.foldr Line.wrap tail

private def Line.expanded (line : Line) (slot : Option EndOperand.Binding) (last : Bool) : Line :=
  {line with value := EndOperand.expand slot last line.value}

/-- Only the last scalar expression may consume a captured end pointer.
    In particular, a coinciding constant in a preceding fee is untouched. -/
def blockWithEnd (slot : Option EndOperand.Binding) : List Line → Expr → Expr
  | [],tail => tail
  | line::ls,tail => (line.expanded slot ls.isEmpty).wrap (blockWithEnd slot ls tail)

private theorem blockWithEnd_none (ls : List Line) (e : Expr) :
    blockWithEnd none ls e = block ls e := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [blockWithEnd,ih]
    rfl

def Line.after (ρ : Names) (line : Line) : Names :=
  match line.name with
  | some n => ρ.save n
  | none => ρ.write

structure Translation (ρ : Names) (line : Line) where
  value : Value ρ line.value
  fees : List Fee
  prices : Prices ρ line.fees fees

def translate (ρ : Names) (line : Line) : Option (Translation ρ line) := do
  let value ← liftValue ρ line.value
  let ⟨fees,prices⟩ ← liftPrices ρ line.fees
  return ⟨value,fees,prices⟩

def Translation.localLine {ρ line} (t : Translation ρ line) : Line :=
  ⟨some ρ.next,t.fees,t.value.term⟩

/-- The helper saves exactly the same local at the same position.
    After a buffer write, forget the preceding scalar expression. -/
private def Translation.previous {ρ line} (t : Translation ρ line) : Option Expr :=
  line.name.map (fun _ => t.value.term)

private def free (next : Nat) (rest : List Line) (_ : Unit) : Bool :=
  rest.all (fun line => OffsetChain.independent (next-1) line.value)

private def Translation.afterLocal {ρ line} (t : Translation ρ line) (prev : Option Expr)
    (rest : List Line) : Line :=
  match line.name with
  | none => t.localLine
  | some _ => {t.localLine with value := OffsetChain.advance prev ρ.next t.fees t.value.term (free ρ.next rest)}

variable {d d' : Document} {s : State} {ρ : Names} {x y : Locals} {m : ByteArray}
    {slot : Option EndOperand.Binding}
    {resume : Machine → Machine → Prop} {a b : List Kont} {u v e : Expr}

/-- A moved pure computation returns the same scalar or the original
    machine gets stuck after a finite, event-free prefix. -/
private theorem termValueAs {image} (live : s.isDone = false) (reads : Reads ρ x y)
    (buf : image = true → y.lookup ρ.current = some (contents m))
    (t : Term image ρ e) (out : Expr) (pure : simple ρ.next out = true)
    (same : compute y out = compute y t.term)
    (after : ∀ val, compute y t.term = some val → Pair d d' resume
      (machine (withMemory s m) x a (.values [val])) (machine s y b (.values [val]))) :
    Pair d d' resume (machine (withMemory s m) x a (.eval e)) (machine s y b (.eval out)) := by
  have left := evaluateWith (d := d) true x a
    (show (withMemory s m).isDone = false from live) e t.source
  have right := evaluate (d := d') y b live out pure
  rw [same] at right
  change Arrives _ _ ((readTerm (some (contents m)) x e).map _) at left
  rw [t.equal reads buf] at left
  cases result : compute y t.term with
  | none =>
    rw [result] at left
    obtain ⟨u,path,active,bad⟩ := left
    exact ⟨u,_,path,⟨0,.nil _⟩,active,live,.stuck bad⟩
  | some val =>
    rw [result] at left right
    exact before left right (after val result)

theorem termValue {image} (live : s.isDone = false) (reads : Reads ρ x y)
    (buf : image = true → y.lookup ρ.current = some (contents m))
    (t : Term image ρ e) (after : ∀ val, Pair d d' resume
      (machine (withMemory s m) x a (.values [val])) (machine s y b (.values [val]))) :
    Pair d d' resume (machine (withMemory s m) x a (.eval e)) (machine s y b (.eval t.term)) :=
  termValueAs live reads buf t t.term t.pure rfl (fun val _ => after val)

theorem value (live : s.isDone = false) (agreement : Matches ρ x y m)
    (t : Value ρ e) (after : ∀ val, Pair d d' resume
      (machine (withMemory s m) x a (.values [val])) (machine s y b (.values [val]))) :
    Pair d d' resume (machine (withMemory s m) x a (.eval e)) (machine s y b (.eval t.term)) :=
  termValue live agreement.lookup agreement.buffer t after

theorem letStep {n : Nat} (live : s.isDone = false) (val : Scalar) :
    d.step (machine s x (.bind [some n] v::a) (.values [val])) =
      some (machine s ((n,val)::x) (.pop 1::a) (.eval v),[]) := by
  rw [step_live live]; cases val <;> rfl

private theorem enter (live : s.isDone = false) (env : Locals) (ks : List Kont) (e : Expr) (pre : Bool) :
    Silent d (Prepared s env ks e pre)
      (machine s env (feeStack e ks) (.eval (feeOperand e))) := by
  cases pre with
  | true => exact ⟨0,.nil _⟩
  | false =>
    simp only [Prepared,Bool.false_eq_true,ite_false]
    cases e <;> first | exact ⟨0,.nil _⟩ | (apply Silent.one; rw [step_live live]; rfl)

private theorem save {n fs prev} (rest : List Line) (t : Translation ρ ⟨some n,fs,e⟩)
    (seen : OffsetChain.Available prev ρ.next y)
    (known : EndOperand.Known slot ρ.next y)
    (live : s.isDone = false) (agreement : Matches ρ x y m) (pre : Bool)
    (after : ∀ z : State, z.isDone = false → z.memory = s.memory → ∀ val, compute y t.value.term = some val →
      Pair d d' resume
      (machine (withMemory z m) ((n,val)::x) (.pop 1::a) (.eval u))
      (machine z ((ρ.next,val)::y) (.pop 1::b) (.eval v))) :
    Pair d d' resume (Prepared (withMemory s m) x a (Line.wrap ⟨some n,fs,e⟩ u) pre)
      (machine s y b (.eval (((t.afterLocal prev rest).expanded slot rest.isEmpty).wrap v))) := by
  apply before (enter (show (withMemory s m).isDone = false from live) _ _ _ pre)
    (enter live y b (((t.afterLocal prev rest).expanded slot rest.isEmpty).wrap v) false)
  change Pair _ _ _ (machine _ x (.bind [some n] u::a) (.eval (Meters fs e)))
      (machine _ y (.bind [some ρ.next] v::b) (.eval (Meters t.fees
        (EndOperand.expand slot rest.isEmpty
          (OffsetChain.advance prev ρ.next t.fees t.value.term (free ρ.next rest))))))
  apply t.prices.run agreement.lookup live
  intro z active preserved
  obtain ⟨pure,same⟩ := OffsetChain.advance_eq seen t.fees t.value.pure (free ρ.next rest)
  obtain ⟨ready,equal⟩ := EndOperand.expand_eq known rest.isEmpty pure
  apply termValueAs active agreement.lookup agreement.buffer t.value _ ready (equal.trans same)
  intro val hit
  exact before (.one (letStep (s := withMemory z m) active val)) (.one (letStep active val)) (after z active preserved val hit)

private theorem store {fs} (last : Bool) (t : Translation ρ ⟨none,fs,e⟩)
    (known : EndOperand.Known slot ρ.next y)
    (live : s.isDone = false) (agreement : Matches ρ x y m) (pre : Bool)
    (after : ∀ z : State, z.isDone = false → z.memory = s.memory → ∀ bytes : Octets, Pair d d' resume
      (machine (withMemory z ⟨bytes.toArray⟩) x a (.eval u))
      (machine z ((ρ.next,.bytes bytes)::y) (.pop 1::b) (.eval v))) :
    Pair d d' resume (Prepared (withMemory s m) x a (Line.wrap ⟨none,fs,e⟩ u) pre)
      (machine s y b (.eval ((t.localLine.expanded slot last).wrap v))) := by
  apply before (enter (show (withMemory s m).isDone = false from live) _ _ _ pre)
    (enter live y b ((t.localLine.expanded slot last).wrap v) false)
  change Pair _ _ _ (machine _ x (.next u::a) (.eval (Meters fs (.setBuffer e))))
      (machine _ y (.bind [some ρ.next] v::b) (.eval (Meters t.fees (EndOperand.expand slot last t.value.term))))
  apply t.prices.run agreement.lookup live
  intro z active preserved
  have begin : d.step (machine (withMemory z m) x (.next u::a) (.eval (.setBuffer e))) =
      some (machine (withMemory z m) x (.setBuffer::.next u::a) (.eval e),[]) := by
    rw [step_live (show (withMemory z m).isDone = false from active)]; rfl
  apply before (.one begin) ⟨0,.nil _⟩
  obtain ⟨ready,equal⟩ := EndOperand.expand_eq known last t.value.pure
  apply termValueAs active agreement.lookup agreement.buffer t.value _ ready equal
  intro val _read
  cases val <;> try
    apply stuck
    · exact active
    · exact active
    · rw [step_live (show (withMemory z m).isDone = false from active)]; rfl
  rename_i bytes
  let next := withMemory z ⟨bytes.toArray⟩
  have put : d.step (machine (withMemory z m) x (.setBuffer::.next u::a) (.values [.bytes bytes])) =
      some (machine next x (.next u::a) (.values [.unit]),[]) := by
    rw [step_live (show (withMemory z m).isDone = false from active)]; rfl
  have follow : d.step (machine next x (.next u::a) (.values [.unit])) =
      some (machine next x a (.eval u),[]) := by rw [step_live (show next.isDone = false from active)]; rfl
  exact before ((Silent.one put).then (.one follow)) (.one (letStep active (.bytes bytes))) (after z active preserved bytes)


inductive Lowering : Option Expr → Names → List Line → Names → List Line → Prop where
  | nil {prev ρ} : Lowering prev ρ [] ρ []
  | cons {prev ρ out line ls rs} (t : Translation ρ line) :
      Lowering t.previous (Line.after ρ line) ls out rs →
      Lowering prev ρ (line::ls) out (t.afterLocal prev rs::rs)

abbrev Lowers (ρ : Names) (ls : List Line) (out : Names) (rs : List Line)
    (prev : Option Expr := none) := Lowering prev ρ ls out rs

structure Body (ρ : Names) (input : List Line) (prev : Option Expr := none) where
  finalNames : Names
  lines : List Line
  lowered : Lowers ρ input finalNames lines prev

private def lowerAfter (prev : Option Expr) (ρ : Names) :
    (ls : List Line) → Option (Body ρ ls prev)
  | [] => some ⟨ρ,[],.nil⟩
  | a::as => do
    let line ← translate ρ a
    let rest ← lowerAfter line.previous (a.after ρ) as
    return ⟨rest.finalNames,line.afterLocal prev rest.lines::rest.lines,.cons line rest.lowered⟩

def lower (ρ : Names) (ls : List Line) : Option (Body ρ ls) :=
  lowerAfter none ρ ls

def boundNames (ls : List Line) := (ls.filterMap Line.name).reverse
def writes (ls : List Line) := ls.any (fun l => l.name.isNone)

private theorem popStep (n : Nat) (ks : List Kont) :
    List.replicate n (.pop 1) ++ .pop 1::ks = List.replicate (n+1) (.pop 1) ++ ks := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,ih]; rfl

private theorem popCons (n : Nat) (v : Scalar) (xs : Locals) (ks : List Kont) :
    popMany xs (.pop 1::ks) = popMany (xs++[(n,v)]) ks := by
  simp [popMany,popStep]

/-- Local bindings made by this block cannot hide either loop register.
    The caller may update those registers before popping the bindings. -/
def FreshSlots (first count : Nat) (after before : Locals) : Prop :=
  ∃ more : Locals, after = more ++ before ∧ more.length = count ∧
    ∀ item ∈ more, first ≤ item.1

private theorem FreshSlots.push {n k : Nat} {z y : Locals} {w : Scalar}
    (ok : FreshSlots (n+1) k z ((n,w)::y)) : FreshSlots n (k+1) z y := by
  obtain ⟨more,rfl,rfl,fresh⟩ := ok
  refine ⟨more ++ [(n,w)],by simp,by simp,?_⟩
  intro p mem
  rcases List.mem_append.mp mem with l | r
  · exact Nat.le_trans (Nat.le_succ _) (fresh p l)
  · obtain rfl := List.mem_singleton.mp r
    exact Nat.le_refl _

private theorem FreshSlots.drop {n k : Nat} {z y : Locals} (ok : FreshSlots n k z y) :
    z.drop k = y := by
  obtain ⟨_,rfl,rfl,_⟩ := ok
  exact List.drop_left

/-- Returning to a loop also requires the previous local environment.
    Each translated line contributes exactly one slot, including a
    line that replaced the byte image and bound no source name. -/
private theorem framesAfter {ls rs out prev} (code : Lowering prev ρ ls out rs)
    (seen : OffsetChain.Available prev ρ.next y)
    (known : EndOperand.Known slot ρ.next y)
    (live : s.isDone = false) (h : Matches ρ x y m)
    (pre : Bool) (canEnter : pre = true → ls ≠ [])
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory → ∀ (xs z : Locals) (mem : ByteArray),
      FreshSlots ρ.next rs.length z y → xs.map Prod.fst = boundNames ls → (writes ls = false → mem = m) → Matches out (xs++x) z mem →
      Pair d d' resume (machine (withMemory t mem) (xs++x) (popMany xs a) (.eval u))
        (machine t z (List.replicate rs.length (.pop 1) ++ b) (.eval v))) :
    Pair d d' resume (Prepared (withMemory s m) x a (block ls u) pre)
      (machine s y b (.eval (blockWithEnd slot rs v))) := by
  induction code generalizing s x y m a b pre with
  | nil =>
    cases pre with
    | true => exact (canEnter rfl rfl).elim
    | false => exact done s live rfl [] y m ⟨[],rfl,rfl,by simp⟩ rfl (fun _ => rfl) h
  | @cons prior names finalNames line ls rs t _ ih =>
    obtain ⟨name,fees,e⟩ := line
    cases name with
    | some n =>
      apply save rs t seen known live h pre
      intro z active preserved val hit
      apply ih (OffsetChain.saved t.value.pure hit) (known.save val) active (h.save n val) false (by simp)
      intro w active' kept xs zs mem restore bound same matched
      have add : (xs++[(n,val)]).map Prod.fst = boundNames (⟨some n,fees,e⟩::ls) := by
        simp [boundNames,show xs.map Prod.fst = (ls.filterMap Line.name).reverse from bound]
      have unchanged : writes (⟨some n,fees,e⟩::ls) = false → mem = m := fun eq =>
        same (by simpa [writes] using eq)
      have next := done w active' (kept.trans preserved) (xs++[(n,val)]) zs mem
        (FreshSlots.push restore) add unchanged (by simpa using matched)
      rw [popCons n val,popStep]
      simpa using next
    | none =>
      apply store rs.isEmpty t known live h pre
      intro z active preserved bytes
      apply ih (OffsetChain.empty _ _) (known.save (.bytes bytes)) active (h.write bytes) false (by simp)
      intro w active' kept xs zs mem restore bound same matched
      have add : xs.map Prod.fst = boundNames (⟨none,fees,e⟩::ls) := bound
      have next := done w active' (kept.trans preserved) xs zs mem
        (FreshSlots.push restore) add (by simp [writes]) matched
      rw [popStep]
      exact next

theorem Lowers.freshFrames {ls rs out} (code : Lowers ρ ls out rs)
    (live : s.isDone = false) (h : Matches ρ x y m)
    (pre : Bool) (canEnter : pre = true → ls ≠ [])
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory → ∀ (xs z : Locals) (mem : ByteArray),
      FreshSlots ρ.next rs.length z y → xs.map Prod.fst = boundNames ls → (writes ls = false → mem = m) → Matches out (xs++x) z mem →
      Pair d d' resume (machine (withMemory t mem) (xs++x) (popMany xs a) (.eval u))
        (machine t z (List.replicate rs.length (.pop 1) ++ b) (.eval v))) :
    Pair d d' resume (Prepared (withMemory s m) x a (block ls u) pre)
      (machine s y b (.eval (block rs v))) := by
  simpa only [blockWithEnd_none] using
    framesAfter code (OffsetChain.empty _ _) EndOperand.absent live h pre canEnter done

theorem Lowers.frames {ls rs out} (code : Lowers ρ ls out rs)
    (live : s.isDone = false) (h : Matches ρ x y m)
    (pre : Bool) (canEnter : pre = true → ls ≠ [])
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory → ∀ (xs z : Locals) (mem : ByteArray),
      z.drop rs.length = y → xs.map Prod.fst = boundNames ls → (writes ls = false → mem = m) → Matches out (xs++x) z mem →
      Pair d d' resume (machine (withMemory t mem) (xs++x) (popMany xs a) (.eval u))
        (machine t z (List.replicate rs.length (.pop 1) ++ b) (.eval v))) :
    Pair d d' resume (Prepared (withMemory s m) x a (block ls u) pre)
      (machine s y b (.eval (block rs v))) := by
  apply code.freshFrames live h pre canEnter
  intro t active mem xs z buf fresh
  exact done t active mem xs z buf fresh.drop

/-- The caller's continuation receives just the results that were
    bound, in reverse execution order. All function-local bindings are
    released on return. A read-only region leaves the buffer unchanged. -/
theorem Lowers.run {ls rs out} (code : Lowers ρ ls out rs)
    (live : s.isDone = false) (h : Matches ρ x y m)
    (pre : Bool) (canEnter : pre = true → ls ≠ [])
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory → ∀ (xs z : Locals) (mem : ByteArray),
      xs.map Prod.fst = boundNames ls → (writes ls = false → mem = m) → Matches out (xs++x) z mem →
      Pair d d' resume (machine (withMemory t mem) (xs++x) (popMany xs a) (.eval u))
        (machine t z (List.replicate rs.length (.pop 1) ++ b) (.eval v))) :
    Pair d d' resume (Prepared (withMemory s m) x a (block ls u) pre)
      (machine s y b (.eval (block rs v))) := by
  exact code.frames live h pre canEnter fun t active mem xs z buf _ => done t active mem xs z buf

theorem Lowers.runWithEnd {ls rs out} (code : Lowers ρ ls out rs)
    (known : EndOperand.Known slot ρ.next y)
    (live : s.isDone = false) (h : Matches ρ x y m)
    (pre : Bool) (canEnter : pre = true → ls ≠ [])
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory → ∀ (xs z : Locals) (mem : ByteArray),
      xs.map Prod.fst = boundNames ls → (writes ls = false → mem = m) → Matches out (xs++x) z mem →
      Pair d d' resume (machine (withMemory t mem) (xs++x) (popMany xs a) (.eval u))
        (machine t z (List.replicate rs.length (.pop 1) ++ b) (.eval v))) :
    Pair d d' resume (Prepared (withMemory s m) x a (block ls u) pre)
      (machine s y b (.eval (blockWithEnd slot rs v))) := by
  exact framesAfter code (OffsetChain.empty _ _) known live h pre canEnter fun t active mem xs z buf _ => done t active mem xs z buf

end Decompiler.High.Outline
