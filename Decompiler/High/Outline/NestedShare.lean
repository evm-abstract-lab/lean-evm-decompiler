import Decompiler.High.Outline.NestedArgs

namespace Decompiler.High.Outline.Nested
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open private Decompiler.High.Outline.start from Decompiler.High.Outline.Verified
open private returned from Decompiler.High.Outline.Return

variable {p : Site} {q : Scope} {d d' : Document} {s initialState : State}
  {x y z env xs ys : Locals} {a b : List Kont} {u v : Expr} {m : ByteArray}

private theorem pops (xs ys : Locals) (a : List Kont) :
    popMany xs (popMany ys a) = popMany (xs++ys) a := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [popMany,List.length_cons,List.cons_append,List.replicate_succ] at ih ⊢
    rw [ih]

private theorem Compiled.done (c : Compiled p) (r : Results q p.lines c.last.finalNames)
    (live : s.isDone = false) (front : xs.map Prod.fst = boundNames p.front)
    (back : ys.map Prod.fst = boundNames p.tail)
    (matched : Matches c.last.finalNames (ys++(xs++x)) z m) :
    Pair d d' (Resume q r.next x y a b u v)
      (machine (withMemory s m) (ys++(xs++x)) (popMany ys (popMany xs a)) (.eval u))
      (machine s z (List.replicate c.last.lines.length (.pop 1) ++ .pop 2::.restore y::
        continuation r v::b) (.eval (yieldValues r.selected))) := by
  have keys : (ys++xs).map Prod.fst = boundNames p.lines := by
    rw [List.map_append,front,back]
    simp [Site.lines,boundNames]
  have writesBuffer : writes p.lines = true := by
    rw [Site.lines,writes,List.any_append,show p.front.any _ = true from c.stores]
    rfl
  rw [← List.append_assoc] at matched
  rw [← List.append_assoc,pops]
  exact finishWith r live keys (fun no => by rw [writesBuffer] at no; contradiction) matched
    c.last.lines.length [2] (fun _ ext => .nextExpr (.frame ext))

private def inner (c : Compiled p) (r : Results q p.lines c.last.finalNames) :=
  Kont.bind p.slots (block c.last.lines (yieldValues r.selected))

private theorem Compiled.commit (c : Compiled p) (r : Results q p.lines c.last.finalNames)
    (live : s.isDone = false) (actual : Matches (initial p.inputs) x env initialState.memory)
    (bound : xs.map Prod.fst = boundNames p.front)
    (matched : Matches c.first.finalNames (xs++x) z m) :
    Pair d d' (Resume q r.next x y a b u v)
      (machine (withMemory s m) (xs++x) (popMany xs a) (.eval (block p.tail u)))
      (machine s z (List.replicate c.first.lines.length (.pop 1) ++ .restore env::inner c r::
        .restore y::continuation r v::b) (.eval (yieldValues [c.key,c.first.finalNames.current]))) := by
  obtain ⟨_,w,got,read⟩ := matched.lookup p.word c.key c.lookup
  let vals := [w,contents m]
  let rest := Kont.restore y::continuation r v::b
  have selected : select z [c.key,c.first.finalNames.current] = some vals := by
    simp [select,List.mapM_cons,read,matched.buffer c.image,vals]
  have resume : d'.step (machine s env (inner c r::rest) (.values vals)) =
      some (machine s (passed p w m env) (.pop 2::rest)
        (.eval (block c.last.lines (yieldValues r.selected))),[]) := by
    rw [step_live live]; rfl
  apply before ⟨0,.nil _⟩ ((returned live selected).then
    ((returnFrom live vals c.first.lines.length).then (.one resume)))
  refine c.last.lowered.run (u := u) (v := yieldValues r.selected)
    live (c.matchesAfter actual bound got) false (by simp) ?_
  intro _ active _ _ _ _ back _ reached
  exact c.done r active bound back reached

private theorem Compiled.run {vs : List Scalar} {id : Nat}
    (c : Compiled p) (r : Results q p.lines c.last.finalNames)
    (live : s.isDone = false) (read : select x p.inputs = some vs)
    (found : d'.functions.find? (·.name == id) = some (c.producer id)) :
    Pair d d' (Resume q r.next x y a b u v)
      (Prepared s x a (block p.front (block p.tail u)) true)
      (machine s (capturedEnv p.inputs vs s.memory) (.restore y::continuation r v::b)
        (.eval (c.body id r.selected))) := by
  let args := capturedEnv p.inputs vs s.memory
  let rest := Kont.restore y::continuation r v::b
  have begin : d'.step (machine s args rest (.eval (c.body id r.selected))) =
      some (machine s args (inner c r::rest) (.eval (p.invoke id)),[]) := by
    rw [step_live live]; rfl
  obtain ⟨_,matched,steps⟩ := c.enter (a := inner c r::rest) live read found
  apply before ⟨0,.nil _⟩ ((Silent.one begin).then steps)
  refine c.first.lowered.run (u := block p.tail u)
    (v := yieldValues [c.key,c.first.finalNames.current]) live matched true
    (by simp [Site.front,stripped]) ?_
  intro _ active _ _ _ _ bound _ reached
  exact c.commit r active (initialState := s) (initial_matches _ read) bound reached

/-- The body of the inner declaration is checked at every source
    occurrence. Its returned bytes are the consumer's only byte image.
    All leading costs of the consumer stay after the nested return. -/
theorem Compiled.share {fn : Func} {id : Nat} (c : Compiled p) (r : Results q p.lines c.last.finalNames)
    (known : ∀ n ∈ p.inputs, q.visible n = true) (bill : p.first.fees.all q.keepFee = true)
    (present : q.table.find? (·.name == id) = some (c.producer id))
    (found : q.table.find? (·.name == fn.name) = some fn)
    (params : fn.params.map Prod.fst = 0 :: List.range' 1 p.inputs.length)
    (body : fn.body = c.body id r.selected) (u v : Expr) :
    Fragment q r.next (p.source u) (use p r fn.name v) u v where
  statement := by
    obtain ⟨⟨kind,_,_⟩,_,_,_,_,_⟩ := p
    cases kind <;> rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    obtain ⟨_,original,actual⟩ := capture r.active r.clean agree known
    let entry := block p.front (block p.tail u)
    let left := machine s x (feeStack entry a) (.eval (Meters p.first.fees (feeOperand entry)))
    let right := machine s y (gather fn.name p.inputs (continuation r v::b)) (.eval (Meters p.first.fees .buffer))
    have begin : d.step (machine s x a (.eval (p.source u))) = some (left,[]) := Decompiler.High.Outline.start live
    have path : Segment (language d') (Prepared s y b (use p r fn.name v) pre) [] right :=
      Outline.enter live pre
    have paired : Pair d d' (Resume q r.next x y a b u v) left right := by
      apply firstPrices live agree bill
      intro t ready
      have entered := invoke (d := d') (b := continuation r v::b) ready actual params
        (by rw [← table]; exact found)
      rw [body] at entered
      exact before ⟨0,.nil _⟩ entered (c.run r ready original (by rw [← table]; exact present))
    obtain ⟨l,t,⟨_,ls⟩,⟨n,rs⟩,result⟩ := paired
    obtain ⟨m,steps⟩ := path
    exact ⟨l,t,⟨_,Steps.cons begin ls⟩,⟨n+m,by simpa only [Nat.add_succ,List.nil_append] using steps.append rs⟩,result⟩

end Decompiler.High.Outline.Nested
