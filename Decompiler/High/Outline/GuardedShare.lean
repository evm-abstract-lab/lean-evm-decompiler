import Decompiler.High.Outline.GuardedAfter

namespace Decompiler.High.Outline.Guarded
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

open private termValueAs from Decompiler.High.Outline.Lines

variable {d d' : Document} {s : State} {q : Scope} {x y z : Locals}
  {ks ls : List Kont} {u v : Expr} {p : Site} {ns : List Nat} {err : Nat}

private theorem install (c : Compiled p ns) (live : s.isDone = false)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (stable : Chooses p y false) (found : d'.functions.find? (·.name == err) = some (c.errors err)) (vs : List Scalar) :
    Pair d d' (Resume q (p.slots.next q) x y ks ls u v)
      (machine s x (.bind p.slots.names (p.resume u)::ks) (.values vs))
      (machine s z (.bind (outNames ns.length) c.last::.restore y::p.bind err v::ls)
        (.values vs)) := by
  rcases vs with _|⟨a,_|⟨b,_|⟨flag,_|⟨_,_⟩⟩⟩⟩ <;>
    try exact stuck (by exact live) (by exact live) (by rw [step_live live]; rfl)
  have second : d'.step (machine s z (.bind (outNames ns.length) c.last::.restore y::
        p.bind err v::ls) (.values [a,b,flag])) =
      some (machine s (localWords ns.length a b flag ++ z)
        (.pop 3::.restore y::p.bind err v::ls) (.eval c.last),[]) := by rw [step_live live]; rfl
  exact before (.one (p.slots.install live a b flag)) (.one second)
    (c.after live active clean stable found a b flag)

private theorem middle (c : Compiled p ns) (live : s.isDone = false)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (stable : Chooses p y false) (found : d'.functions.find? (·.name == err) = some (c.errors err))
    (matched : Reads (scalarNames ns) x z) :
    Pair d d' (Resume q (p.slots.next q) x y ks ls u v)
      (machine s x (.next (p.middle u)::ks) (.eval (.literal .unit)))
      (machine s z (.restore y::p.bind err v::ls) (.eval c.decide)) := by
  let left := Kont.bind p.slots.names (p.resume u)::ks
  let right := Kont.restore y::p.bind err v::ls
  have one : d.step (machine s x (.next (p.middle u)::ks) (.eval (.literal .unit))) =
      some (machine s x (.next (p.middle u)::ks) (.values [.unit]),[]) := by rw [step_live live]; rfl
  have two : d.step (machine s x (.next (p.middle u)::ks) (.values [.unit])) =
      some (machine s x ks (.eval (p.middle u)),[]) := by rw [step_live live]; rfl
  have go : d.step (machine s x ks (.eval (p.middle u))) =
      some (machine s x left (.eval p.decision),[]) := by rw [step_live live]; rfl
  have next : d'.step (machine s z right (.eval c.decide)) =
      some (machine s z (.bind (outNames ns.length) c.last::right) (.eval c.middle),[]) := by
    rw [step_live live]; rfl
  apply before ((Silent.one one).then ((Silent.one two).then (.one go))) (.one next)
  exact c.chosen.run ⟨matched,by simp,by simp⟩ live
    (fun _ ready _ vs => install c ready active clean stable found vs)

private theorem guard (c : Compiled p ns) (live : s.isDone = false)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (found : d'.functions.find? (·.name == err) = some (c.errors err))
    (known : ∀ i ∈ ns, q.visible i = true) (kept : Unchanged p.slots ns)
    (agree : q.agree x y) (matched : Reads (scalarNames ns) x z) :
    Pair d d' (Resume q (p.slots.next q) x y ks ls u v)
      (machine s x (.next (p.middle u)::ks) (.eval p.left))
      (machine s z (.restore y::p.bind err v::ls) (.eval (.branch c.front.term c.decide fallback))) := by
  let left := Kont.next (p.middle u)::ks
  let right := Kont.restore y::p.bind err v::ls
  have test : d.step (machine s x left (.eval p.left)) =
      some (machine s x (.choose (.literal .unit) p.first.source::left) (.eval p.before),[]) := by
    rw [step_live live]; rfl
  have select : d'.step (machine s z right (.eval (.branch c.front.term c.decide fallback))) =
      some (machine s z (.choose c.decide fallback::right) (.eval c.front.term),[]) := by
    rw [step_live live]; rfl
  apply before (.one test) (.one select)
  apply termValueAs (m := s.memory) live matched (by simp) c.front c.front.term c.front.pure rfl
  intro w hit
  rw [show withMemory s s.memory = s from rfl]
  cases w <;> try exact stuck (by exact live) (by exact live) (by rw [step_live live]; rfl)
  case boolean flag =>
    cases flag
    · have fail : d.step (machine s x (.choose (.literal .unit) p.first.source::left)
          (.values [.boolean false])) =
        some (machine s x left (.eval p.first.source),[]) := by rw [step_live live]; rfl
      have early : d'.step (machine s z (.choose c.decide fallback::right)
          (.values [.boolean false])) =
        some (machine s z right (.eval fallback),[]) := by rw [step_live live]; rfl
      let vs := [Scalar.uint 0,.uint 0,.boolean false]
      have tuple : Silent d' (machine s z right (.eval fallback)) (machine s z right (.values vs)) :=
        ReplyBuffer.tupleValues (limit := 0) live rfl rfl
      exact before (.one fail) ((Silent.one early).then (tuple.then (returnFrom live vs 0)))
        (c.reject true live (c.replay active clean known kept agree matched true hit) found
          (.uint 0) (.uint 0) (.boolean false) (c.zero s))
    · apply before _ _ (middle c live active clean (c.replay active clean known kept agree matched false hit) found matched) <;>
        apply Silent.one <;> rw [step_live live] <;> rfl

/-- The first failing test alone selects a byte payload. The original
    decision bit is returned intact on success, including to later fees.
    Every call looks up both real declarations in the active table. -/
theorem Compiled.share {n gate : Nat} (c : Compiled p (n::ns))
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (kept : Unchanged p.slots (n::ns)) (known : ∀ i ∈ n::ns, q.visible i = true) (bill : p.prefixFees.all q.keepFee = true)
    (present : q.table.find? (·.name == gate) = some (c.gate gate))
    (found : q.table.find? (·.name == err) = some (c.errors err)) (u v : Expr) :
    Fragment q (p.slots.next q) (p.source u) (p.use gate err n ns v) u v where
  statement := by rfl
  runs := by
    intro d d' table s live x y agree ks ls pre _
    obtain ⟨words,original,actual⟩ := capture active clean agree known
    let left := machine s x (.next (p.middle u)::ks) (.eval p.front)
    let right := machine s y (gather gate ns (p.bind err v::ls)) (.eval (Meters p.prefixFees (.var n)))
    have begin : d.step (machine s x ks (.eval (p.source u))) = some (left,[]) := by
      rw [step_live live]; rfl
    have path : Segment (language d') (Prepared s y ls (p.use gate err n ns v) pre) [] right :=
      enter live pre
    have paired : Pair d d' (Resume q (p.slots.next q) x y ks ls u v) left right := by
      apply firstPrices live agree bill
      intro t running
      have params : (c.gate gate).params.map Prod.fst = (Parameters.words n ns).indices := by
        simp [Compiled.gate,Parameters.indices,Parameters.others,List.range'_succ,List.map_map,Function.comp_def]
      obtain ⟨env,matchEnv,path⟩ := (Parameters.words n ns).run (d := d') (b := p.bind err v::ls)
        running original actual params (by rw [← table]; exact present)
      exact before ⟨0,.nil _⟩ path (guard c running active clean (by rw [← table]; exact found) known kept agree matchEnv.lookup)
    obtain ⟨l,r,⟨_,ls⟩,⟨n,rs⟩,result⟩ := paired
    obtain ⟨m,path⟩ := path
    exact ⟨l,r,⟨_,Steps.cons begin ls⟩,⟨n+m,by simpa only [Nat.add_succ,List.nil_append] using path.append rs⟩,result⟩

end Decompiler.High.Outline.Guarded
