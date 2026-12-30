import Decompiler.High.Outline.Guarded

namespace Decompiler.High.Outline.Guarded
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

variable {d d' : Document} {s : State} {q : Scope} {x y z : Locals}
  {ks ls : List Kont} {u v : Expr} {p : Slots} {err : Nat}

theorem Slots.keys (p : Slots) (a b c : Scalar) : (p.values a b c).map Prod.fst = p.ids := by
  cases p with | mk a b k => cases k <;> rfl

theorem Slots.install (p : Slots) (live : s.isDone = false) (a b c : Scalar) :
    d.step (machine s x (.bind p.names u::ks) (.values [a,b,c])) =
      some (machine s (p.values a b c ++ x) (.pop (p.values a b c).length::ks) (.eval u),[]) := by
  rw [step_live live]
  cases p with | mk u v w => cases w <;> rfl

/-- Inputs used in the first test must remain unshadowed when that
    pure test is evaluated again on a failure path. -/
def Unchanged (slots : Slots) (ns : List Nat) : Prop :=
  ∀ i ∈ ns, i ∉ slots.ids

def Chooses (p : Site) (y : Locals) (first : Bool) : Prop :=
  ∀ (a b c : Scalar) (m : ByteArray),
    readTerm (some (contents m)) (p.slots.values a b c ++ y) p.before =
      some (.boolean (!first))

theorem Compiled.replay {site : Site} {args : List Nat} (c : Compiled site args)
    (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (known : ∀ i ∈ args, q.visible i = true) (kept : Unchanged site.slots args)
    (agree : q.agree x y) (matched : Reads (scalarNames args) x z) (first : Bool)
    (result : compute z c.front.term = some (.boolean (!first))) :
    Chooses site y first := by
  intro a b flag m
  let fields := site.slots.values a b flag
  have reads : Reads (scalarNames args) (fields++y) z := by
    intro i k hit
    have mem : i ∈ args := by
      by_contra missing
      have absent : (scalarNames args).refs.lookup i = none := by
        apply List.lookup_eq_none_iff.mpr
        intro item member
        have fromArg : item.1 ∈ args := (List.of_mem_zip member).1
        exact bne_iff_ne.mpr (fun eq => missing (eq.symm ▸ fromArg))
      rw [absent] at hit
      contradiction
    have notBound := kept i mem
    have clear : i ∉ fields.map Prod.fst := by simp [fields,Slots.keys,notBound]
    obtain ⟨bound,w,old,read⟩ := matched i k hit
    obtain ⟨v,l,r⟩ := captured (Scope.tracks_table active) clean agree (known i mem)
    exact ⟨bound,w,(outside clear y).trans (r.trans (l.symm.trans old)),read⟩
  exact (c.front.equal reads (by simp)).trans result

variable {site : Site} {ns : List Nat}

theorem Compiled.choose (c : Compiled site ns) (live : s.isDone = false)
    (a b flag : Scalar) (ok : Bool)
    (hit : readTerm (image s true) (site.slots.values a b flag ++ y) site.after = some (.boolean ok)) :
    let xs := site.slots.values a b flag
    Silent d (machine s y (site.bind err v::ls) (.values [a,b,flag]))
      (machine s (xs++y) (.next v::.pop xs.length::ls)
        (.eval (if ok then .literal (.boolean true) else site.reject err))) := by
  intro xs
  let env := xs++y
  let k := Kont.pop xs.length::ls
  let test := Kont.choose (.literal (.boolean true)) (site.reject err)::.next v::k
  apply (Silent.one (site.slots.install (u := site.check err v) live a b flag)).then
  refine (Silent.one (b := machine s env (.next v::k)
    (.eval (.orElse site.after (site.reject err)))) ?_).then ?_
  · rw [step_live live]; rfl
  have read := evaluateWith (d := d) true env test live site.after c.back.source
  change readTerm (image s true) env site.after = _ at hit
  rw [hit] at read
  refine (Silent.one (b := machine s env test (.eval site.after)) ?_).then
    (Silent.then read (.one ?_)) <;> rw [step_live live] <;> rfl

theorem Compiled.pass (c : Compiled site ns) (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (live : s.isDone = false) (a b flag : Scalar)
    (hit : readTerm (image s true) (site.slots.values a b flag ++ y) site.after = some (.boolean true)) :
    let xs := site.slots.values a b flag
    Pair d d' (Resume q (site.slots.next q) x y ks ls u v)
      (machine s (xs++x) (.next u::.pop xs.length::ks) (.eval (.literal .unit)))
      (machine s y (site.bind err v::ls) (.values [a,b,flag])) := by
  intro xs
  let ka := Kont.pop xs.length::ks
  let kb := Kont.pop xs.length::ls
  have keys : xs.map Prod.fst = site.slots.ids := site.slots.keys a b flag
  have ext : Extension q (site.slots.next q) xs xs := by
    refine restored (Scope.tracks_table active) clean keys (fun _ h => keys ▸ h) ?_ (by simp [Slots.ids])
    intro n mem
    rw [← keys] at mem
    obtain ⟨item,found,rfl⟩ := List.mem_map.mp mem
    cases val : xs.lookup item.1 with
    | none => simpa using List.lookup_eq_none_iff.mp val item found
    | some w => exact ⟨w,rfl,rfl⟩
  refine ⟨machine s (xs++x) ka (.eval u),machine s (xs++y) kb (.eval v),?_,?_,live,live,
    .success (.grouped ext)⟩
  · refine (Silent.one (b := machine s (xs++x) (.next u::ka) (.values [.unit])) ?_).then (.one ?_)
      <;> rw [step_live live] <;> rfl
  · apply (c.choose live a b flag true hit).then
    refine (Silent.one (b := machine s (xs++y) (.next v::kb) (.values [.boolean true])) ?_).then (.one ?_)
      <;> rw [step_live live] <;> rfl

end Decompiler.High.Outline.Guarded
