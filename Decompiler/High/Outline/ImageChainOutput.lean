import Decompiler.High.Outline.ImageChain

namespace Decompiler.High.Outline.ImageChain
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open private covered mem_hide from Decompiler.High.Outline.Results
open private corresponding selected suffix addLast from Decompiler.High.Outline.Outputs
open private returned bindResult storeImage from Decompiler.High.Outline.Return

variable {p : Site} {ns : List Nat} {q : Scope} {ρ : Names}
  {x y z xs ys front hidden : Locals} {d d' : Document} {s : State}
  {a b : List Kont} {u v : Expr} {m : ByteArray}

private theorem Results.frame (r : Results q p ρ)
    (bound : xs.map Prod.fst = boundNames p.tail)
    (right : ys.map Prod.fst = r.live ++ [p.a])
    (equal : ∀ n ∈ r.live, ∃ w, xs.lookup n = some w ∧ ys.lookup n = some w) :
    Extension (p.inner q) r.next xs ys := by
  let tmp := p.a::boundNames p.tail
  have left (n) (mem : n ∈ xs.map Prod.fst) : n ∈ tmp :=
    List.mem_cons_of_mem _ (bound ▸ mem)
  have other (n) (mem : n ∈ ys.map Prod.fst) : n ∈ tmp := by
    rw [right] at mem
    rcases List.mem_append.mp mem with h|h
    · exact List.mem_cons_of_mem _ (r.available n h)
    · simp at h
      exact List.mem_cons.mpr (.inl h)
  have nonempty : xs ≠ [] := by
    obtain ⟨n,mem⟩ := List.exists_mem_of_ne_nil _ r.nonempty
    have h := r.available n mem
    rw [← bound] at h
    intro no
    simp [no] at h
  refine ⟨rfl,Nat.le_max_left ..,fun n h => covered _ (left n h),
    fun n h => covered _ (other n h),nonempty,?_⟩
  intro old new prior n
  simp only [Results.next,ScopeAfter,LocalTable.get?_empty]
  intro ok
  have active : (p.inner q).tracks = true := Scope.tracks_table r.active
  have live : (n ∈ (p.inner q).names ∧ n ∉ tmp) ∨ n ∈ r.live := by
    change (ScopeAfter (p.inner q) tmp r.live).visible n = true at ok
    simp only [Scope.visible] at ok
    change (if (p.inner q).tracks then _ else _) = true at ok
    simpa [active,mem_hide,ScopeAfter] using ok
  rcases live with ⟨known,miss⟩|mem
  · have free : (p.inner q).visible n = true := by simp [Scope.visible,active,known]
    have clean : (p.inner q).subst.isEmpty = true := rfl
    have before := prior n
    rw [LocalTable.get?_of_isEmpty _ n clean] at before
    rw [outside (fun h => miss (left n h)),outside (fun h => miss (other n h))]
    exact before free
  · obtain ⟨w,l,h⟩ := equal n mem
    simp [List.lookup_append,l,h]

theorem Results.finish (c : Compiled p ns) (r : Results q p c.join.tail.finalNames)
    (live : s.isDone = false) (pre : Extension q (p.outer q) front [])
    (middle : Extension (p.outer q) (p.inner q) hidden [])
    (bound : xs.map Prod.fst = boundNames p.tail)
    (reached : Matches c.join.tail.finalNames (xs++(hidden++(front++x))) z m) :
    Pair d d' (Resume q r.next x y a b u v)
      (machine (withMemory s m) (xs++(hidden++(front++x)))
        (popMany xs (.pop hidden.length::popMany front a)) (.eval u))
      (machine s z (List.replicate c.join.tail.lines.length (.pop 1) ++ .pop (count p c.join.drop)::
        (List.replicate c.head.lines.length (.pop 1) ++ .restore y::r.cont v::b))
        (.eval (yieldValues (r.ids ++ [c.join.tail.finalNames.current])))) := by
  obtain ⟨ws,left,right⟩ := corresponding reached r.reads
  let ids := r.live ++ [p.a]
  let values := ws ++ [contents m]
  let add := ids.zip values
  have length := select_length left
  have width : ids.length = values.length := by simp [ids,values,length]
  have separate : p.a ∉ r.live := fun mem =>
    (List.nodup_append.mp r.distinct).2.2 p.a mem p.a (by simp) rfl
  have writes : add.lookup p.a = some (contents m) := by
    have free : p.a ∉ (r.live.zip ws).map Prod.fst := by rw [zip_keys _ _ length]; exact separate
    unfold add ids values
    rw [List.zip_append length,outside free]
    simp
  have same (i : Nat) (mem : i ∈ r.live) :
      ∃ w, xs.lookup i = some w ∧ add.lookup i = some w := by
    have has : i ∈ xs.map Prod.fst := by rw [bound]; exact r.available i mem
    obtain ⟨ok,yes⟩ := selected left i mem
    have seen : i ∈ (r.live.zip ws).map Prod.fst := by rw [zip_keys _ _ length]; exact mem
    rw [suffix has] at ok yes
    unfold add ids values
    rw [List.zip_append length,suffix seen,ok]
    obtain ⟨w,read⟩ := Option.ne_none_iff_exists'.mp yes
    exact ⟨_,read,read⟩
  have ext := r.frame bound (ys := add) (zip_keys ids values width) same
  have commit : Silent d' (machine s (add++y) (popBlock add b) (.eval (r.resume v)))
      (machine (withMemory s m) (add++y) (popBlock add b) (.eval v)) :=
    storeImage live (by rw [List.lookup_append]; simp [writes])
  refine ⟨_,machine (withMemory s m) (add++y) (popBlock add b) (.eval v),⟨0,.nil _⟩,?_,live,live,.success (.aroundTuple pre middle ext)⟩
  apply (returned live (addLast right (reached.buffer c.join.image))).then
  have done := returnFromWith (d := d') (x := z) (y := y) (a := r.cont v::b) live
    values c.join.tail.lines.length (count p c.join.drop::List.replicate c.head.lines.length 1)
  rw [List.map_cons,List.map_replicate,List.cons_append] at done
  exact done.then ((Silent.one (bindResult live width (by simp [ids]))).then commit)

end Decompiler.High.Outline.ImageChain
