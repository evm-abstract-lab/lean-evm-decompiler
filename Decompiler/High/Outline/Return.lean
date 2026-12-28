import Decompiler.High.Outline.Outputs

namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {q : Scope} {ls : List Line} {ρ : Names} {x y : Locals} {m : ByteArray}
  {d d' : Document} {s : State} {a b : List Kont} {u v : Expr}

theorem inputs {ns vs} (live : s.isDone = false) (t : Target) (acc : List Scalar)
    (read : select y ns = some vs) :
    Silent d (machine s y a (.args t acc (ns.map Expr.var)))
      (machine s y a (.args t (vs.reverse++acc) [])) := by
  induction ns generalizing acc vs with
  | nil => cases read; exact ⟨0,.nil _⟩
  | cons n ns ih =>
    rw [select_cons] at read
    cases get : y.lookup n <;> cases more : select y ns <;> simp [get,more] at read
    rename_i val rest
    subst vs
    let k := Kont.collect t acc (ns.map Expr.var)
    have begin : d.step (machine s y a (.args t acc ((n::ns).map Expr.var))) =
        some (machine s y (k::a) (.eval (.var n)),[]) := by rw [step_live live]; rfl
    have word : d.step (machine s y (k::a) (.eval (.var n))) =
        some (machine s y (k::a) (.values [val]),[]) := by
      rw [step_live live]
      change (do let w ← y.lookup n
                 some (machine s y (k::a) (.values [w]),[])) = _
      rw [get]; rfl
    have collect : d.step (machine s y (k::a) (.values [val])) =
        some (machine s y a (.args t (val::acc) (ns.map Expr.var)),[]) := by rw [step_live live]; rfl
    apply (Silent.one begin).then
    apply (Silent.one word).then
    apply (Silent.one collect).then
    simpa using ih (val::acc) more

def yieldValues : List Nat → Expr
  | [n] => .var n
  | ns => .tuple (ns.map Expr.var)

private theorem returned {ns vs} (live : s.isDone = false) (read : select y ns = some vs) :
    Silent d (machine s y a (.eval (yieldValues ns))) (machine s y a (.values vs)) := by
  have tuple : Silent d (machine s y a (.eval (.tuple (ns.map Expr.var)))) (machine s y a (.values vs)) := by
    have begin : d.step (machine s y a (.eval (.tuple (ns.map Expr.var)))) =
        some (machine s y a (.args .tuple [] (ns.map Expr.var)),[]) := by rw [step_live live]; rfl
    have arrive : d.step (machine s y a (.args .tuple (vs.reverse++[]) [])) =
        some (machine s y a (.values vs),[]) := by
      rw [step_live live]
      simp only [transition,List.append_nil,List.reverse_reverse]
      rfl
    exact (Silent.one begin).then ((inputs live .tuple [] read).then (.one arrive))
  rcases ns with _|⟨n,_|⟨k,ns⟩⟩
  · exact tuple
  · cases hit : y.lookup n <;> simp [select,List.mapM_cons,hit] at read
    subst vs
    apply Silent.one
    rw [step_live live]
    change (do let w ← y.lookup n
               some (machine s y a (.values [w]),[])) = _
    rw [hit]; rfl
  · exact tuple

theorem returnFromWith (live : s.isDone = false) (vs : List Scalar) (count : Nat) (blocks : List Nat) :
    Silent d (machine s x (List.replicate count (.pop 1) ++ (blocks.map Kont.pop ++ .restore y::a)) (.values vs))
      (machine s y a (.values vs)) := by
  have unwind (widths : List Nat) :
      Silent d (machine s x (widths.map Kont.pop ++ .restore y::a) (.values vs))
        (machine s y a (.values vs)) := by
    induction widths generalizing x with
    | nil => apply Silent.one; rw [step_live live]; rfl
    | cons n ns ih =>
      refine (Silent.one (b := machine s (x.drop n) (ns.map Kont.pop ++ .restore y::a) (.values vs)) ?_).then ih
      rw [step_live live]; rfl
  have path := unwind (List.replicate count 1 ++ blocks)
  rw [List.map_append,List.map_replicate,List.append_assoc] at path
  exact path

theorem returnFrom (live : s.isDone = false) (vs : List Scalar) (count : Nat) :
    Silent d (machine s x (List.replicate count (.pop 1) ++ .restore y::a) (.values vs))
      (machine s y a (.values vs)) :=
  returnFromWith live vs count []

private theorem bindResult {ids : List Nat} {vs : List Scalar} (live : s.isDone = false)
    (same : ids.length = vs.length) (produced : ids ≠ []) :
    d.step (machine s y (.bind (ids.map some) v::b) (.values vs)) =
      some (machine s (ids.zip vs ++ y) (popBlock (ids.zip vs) b) (.eval v),[]) := by
  have normal : (match (generalizing := false) ids.map some,vs with
      | [_],[.boolean flag,.bytes bytes] => [Scalar.reply flag bytes]
      | _,_ => vs) = vs := by
    rcases ids with _|⟨n,_|⟨k,ns⟩⟩ <;> rcases vs with _|⟨w,_|⟨z,vs⟩⟩ <;>
      first | contradiction | rfl | (simp only [List.length_cons,List.length_nil] at same; omega) | cases w <;> rfl
  have names : (((ids.map some).zip vs).filterMap fun (a : Option Nat × Scalar) => a.1.map (·,a.2)) = ids.zip vs := by
    clear normal produced same
    induction ids generalizing vs with
    | nil => rfl
    | cons head tail ih => cases vs <;> simp [ih]
  have issued : (ids.zip vs).isEmpty = false := by
    have keys := zip_keys ids vs same
    rw [List.isEmpty_eq_false_iff]
    intro eq
    rw [eq] at keys
    exact produced keys.symm
  rw [step_live live]
  change (do
    let values := (match (generalizing := false) ids.map some,vs with
      | [_],[.boolean flag,.bytes bytes] => [Scalar.reply flag bytes]
      | _,_ => vs)
    guard ((ids.map some).length == values.length)
    let locals : Locals := ((ids.map some).zip values).filterMap fun (a : Option Nat × Scalar) => a.1.map (·,a.2)
    some (machine s (locals ++ y) (.pop locals.length::b) (.eval v),[])) = _
  simp [normal,names,same,popBlock,issued,guard]

private theorem storeImage {name : Nat} (live : s.isDone = false)
    (bound : y.lookup name = some (contents m)) :
    Silent d (machine s y b (.eval (.seq (.setBuffer (.var name)) v)))
      (machine (withMemory s m) y b (.eval v)) := by
  let k := Kont.next v::b
  have get : d.step (machine s y (.setBuffer::k) (.eval (.var name))) =
      some (machine s y (.setBuffer::k) (.values [contents m]),[]) := by
    rw [step_live live]
    change (do let w ← y.lookup name
               some (machine s y (.setBuffer::k) (.values [w]),[])) = _
    rw [bound]; rfl
  have put : d.step (machine s y (.setBuffer::k) (.values [contents m])) =
      some (machine (withMemory s m) y k (.values [.unit]),[]) := by
    rw [step_live live]
    change some (machine (withMemory s ⟨m.data.toList.toArray⟩) y k (.values [.unit]),[]) = _
    simp
  refine (Silent.one (b := machine s y k (.eval (.setBuffer (.var name)))) ?_).then
    ((Silent.one ?_).then ((Silent.one get).then ((Silent.one put).then (.one ?_))))
  · rw [step_live live]; rfl
  · rw [step_live live]; rfl
  · rw [step_live (show (withMemory s m).isDone = false from live)]; rfl

def continuation (r : Results q ls ρ) (v : Expr) : Kont :=
  .bind (r.locals.map some) (r.finish v)

theorem finishWith {xs z : Locals} {R : Machine → Machine → Prop} (r : Results q ls ρ) (live : s.isDone = false)
    (bound : xs.map Prod.fst = boundNames ls) (unchanged : writes ls = false → m = s.memory)
    (reached : Matches ρ (xs++x) z m) (count : Nat) (blocks : List Nat)
    (done : ∀ ys, Extension q r.next xs ys →
      R (machine (withMemory s m) (xs++x) (popMany xs a) (.eval u))
        (machine (withMemory s m) (ys++y) (popBlock ys b) (.eval v))) :
    Pair d d' R
      (machine (withMemory s m) (xs++x) (popMany xs a) (.eval u))
      (machine s z (List.replicate count (.pop 1) ++ (blocks.map Kont.pop ++ .restore y::continuation r v::b))
        (.eval (yieldValues r.selected))) := by
  obtain ⟨out⟩ := results r bound reached
  let add := r.locals.zip out.values
  let ks := popBlock add b
  have commit : Silent d' (machine s (add++y) ks (.eval (r.finish v)))
      (machine (withMemory s m) (add++y) ks (.eval v)) := by
    unfold Results.finish
    cases h : r.update with
    | none =>
      have noWrites : writes ls = false := r.writesBuffer.symm.trans (by rw [h]; rfl)
      rw [unchanged noWrites]
      exact ⟨0,.nil _⟩
    | some n =>
      have present : (add++y).lookup n = some (contents m) := by
        rw [List.lookup_append]; simp [add,out.updated n h]
      exact storeImage live present
  refine ⟨_,machine (withMemory s m) (add++y) ks (.eval v),⟨0,.nil _⟩,?_,live,live,
    .success (done add out.restored)⟩
  apply (returned live out.selected).then
  apply (returnFromWith live out.values count blocks).then
  exact (Silent.one (bindResult live out.shape r.produced)).then commit

theorem finish {xs z : Locals} (r : Results q ls ρ) (live : s.isDone = false)
    (bound : xs.map Prod.fst = boundNames ls) (unchanged : writes ls = false → m = s.memory)
    (reached : Matches ρ (xs++x) z m) (count : Nat) :
    Pair d d' (Resume q r.next x y a b u v)
      (machine (withMemory s m) (xs++x) (popMany xs a) (.eval u))
      (machine s z (List.replicate count (.pop 1) ++ .restore y::continuation r v::b)
        (.eval (yieldValues r.selected))) :=
  finishWith r live bound unchanged reached count [] (fun _ ext => Resume.nextExpr (.frame ext))

/-- If a shared computation returns only the new buffer, its caller
    installs the byte value directly. Source temporaries disappear from
    the successor scope. A writes-only block need not generate any. -/
def afterImage (q : Scope) (ls : List Line) : Scope :=
  if (boundNames ls).isEmpty then q else ScopeAfter q (boundNames ls) []

theorem imageCompletion {xs : Locals} (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (bound : xs.map Prod.fst = boundNames ls) :
    Completion q (afterImage q ls) xs [] := by
  unfold afterImage
  split
  · rename_i empty
    have absent := List.isEmpty_iff.mp empty
    have nil : xs = [] := List.map_eq_nil_iff.mp (bound.trans absent)
    subst xs
    exact .same _
  · rename_i nonempty
    exact .frame (restored (Scope.tracks_table active) clean bound (by simp) (by simp)
      (fun eq => nonempty (by simp [eq])))

theorem returnImage {xs z : Locals} (ready : ρ.image = true) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (live : s.isDone = false) (bound : xs.map Prod.fst = boundNames ls)
    (reached : Matches ρ (xs++x) z m) (count : Nat) :
    Pair d d' (Resume q (afterImage q ls) x y a b u v)
      (machine (withMemory s m) (xs++x) (popMany xs a) (.eval u))
      (machine s z (List.replicate count (.pop 1) ++ .restore y::.setBuffer::.next v::b)
        (.eval (yieldValues [ρ.current]))) := by
  have selected : select z [ρ.current] = some [contents m] := by
    rw [select_cons,reached.buffer ready]; rfl
  have store : d'.step (machine s y (.setBuffer::.next v::b) (.values [contents m])) =
      some (machine (withMemory s m) y (.next v::b) (.values [.unit]),[]) := by
    rw [step_live live]
    change some (machine (withMemory s ⟨m.data.toList.toArray⟩) y (.next v::b) (.values [.unit]),[]) = _
    simp
  have go : d'.step (machine (withMemory s m) y (.next v::b) (.values [.unit])) =
      some (machine (withMemory s m) y b (.eval v),[]) := by
    rw [step_live (show (withMemory s m).isDone = false from live)]; rfl
  refine ⟨_,machine (withMemory s m) y b (.eval v),⟨0,.nil _⟩,?_,live,live,
    .success (.nextExpr (imageCompletion active clean bound))⟩
  exact (returned live selected).then ((returnFrom live _ count).then
    ((Silent.one store).then (.one go)))

end Decompiler.High.Outline
