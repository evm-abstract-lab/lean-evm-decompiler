import Decompiler.High.Outline.Results

namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

variable {q : Scope} {ls : List Line} {ρ : Names} {x y : Locals} {m : ByteArray}

def select (env : Locals) (ns : List Nat) := ns.mapM (fun n => env.lookup n)

theorem select_cons {env : Locals} {n ns} :
    select env (n::ns) = (do return (← env.lookup n)::(← select env ns)) := by
  simp [select,List.mapM_cons]

theorem select_length {env : Locals} {ns vs} (ok : select env ns = some vs) :
    ns.length = vs.length := by
  induction ns generalizing vs with
  | nil => cases ok; rfl
  | cons n ns ih =>
    rw [select_cons] at ok
    cases h : env.lookup n <;> cases g : select env ns <;> simp [h,g] at ok
    subst vs
    exact congrArg Nat.succ (ih g)

private theorem corresponding {ns js} (matched : Matches ρ x y m)
    (read : ns.mapM (fun n => ρ.refs.lookup n) = some js) :
    ∃ vs, select x ns = some vs ∧ select y js = some vs := by
  induction ns generalizing js with
  | nil => cases read; exact ⟨[],rfl,rfl⟩
  | cons n ns ih =>
    cases h : ρ.refs.lookup n <;> cases g : ns.mapM (fun i => ρ.refs.lookup i) <;>
      simp [List.mapM_cons,h,g] at read
    rename_i j tail
    subst js
    obtain ⟨_,v,first,second⟩ := matched.lookup n j h
    obtain ⟨vs,left,right⟩ := ih g
    exact ⟨v::vs,by rw [select_cons,first,left]; rfl,by rw [select_cons,second,right]; rfl⟩

private theorem selected {env : Locals} {ns vs} (read : select env ns = some vs)
    (n) (mem : n ∈ ns) :
    (ns.zip vs).lookup n = env.lookup n ∧ env.lookup n ≠ none := by
  induction ns generalizing vs with
  | nil => contradiction
  | cons i ns ih =>
    rw [select_cons] at read
    cases h : env.lookup i <;> cases g : select env ns <;> simp [h,g] at read
    subst vs
    by_cases eq : n = i
    · subst n; simp [h]
    · have found := ih g ((List.mem_cons.mp mem).resolve_left eq)
      simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using found

private theorem addLast {env : Locals} {ns vs n v}
    (read : select env ns = some vs) (extra : env.lookup n = some v) :
    select env (ns++[n]) = some (vs++[v]) := by
  induction ns generalizing vs with
  | nil => cases read; simp [select,extra]
  | cons i ns ih =>
    rw [select_cons] at read
    cases h : env.lookup i <;> cases g : select env ns <;> simp [h,g] at read
    subst vs
    rw [List.cons_append,select_cons,h,ih g]; rfl

theorem zip_keys {α β : Type} (ns : List α) (vs : List β) (same : ns.length = vs.length) :
    (ns.zip vs).map Prod.fst = ns := by
  induction ns generalizing vs with
  | nil => rfl
  | cons n ns ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact congrArg (n :: ·) (ih vs (Nat.succ.inj same))

private theorem suffix {n : Nat} {xs : Locals} (mem : n ∈ xs.map Prod.fst) (tail : Locals) :
    (xs++tail).lookup n = xs.lookup n := by
  have present : xs.lookup n ≠ none := by
    intro h
    obtain ⟨item,found,rfl⟩ := List.mem_map.mp mem
    simpa using List.lookup_eq_none_iff.mp h item found
  rw [List.lookup_append]
  cases h : xs.lookup n <;> first | contradiction | rfl

structure Actual (r : Results q ls ρ) (xs z : Locals) (mem : ByteArray) where
  values : List Scalar
  selected : select z r.selected = some values
  shape : r.locals.length = values.length
  restored : Extension q r.next xs (r.locals.zip values)
  updated : ∀ tmp, r.update = some tmp → (r.locals.zip values).lookup tmp = some (contents mem)

theorem results (r : Results q ls ρ) {xs : Locals} (bound : xs.map Prod.fst = boundNames ls)
    (reached : Matches ρ (xs++x) y m) : Nonempty (Actual r xs y m) := by
  obtain ⟨ws,left,right⟩ := corresponding reached r.read
  let bs := r.update.toList.map (fun _ => contents m)
  let result := ws ++ bs
  have width := select_length left
  have sizes : r.locals.length = result.length := by simp [Results.locals,result,bs,width]
  have separate (tmp : Nat) (hit : r.update = some tmp) : tmp ∉ r.live := by
    have ok := r.unique
    exact fun mem => (List.nodup_append.mp ok).2.2 tmp mem tmp (by simp [hit]) rfl
  have writes : ∀ tmp, r.update = some tmp → (r.locals.zip result).lookup tmp = some (contents m) := by
    intro tmp hit
    have miss : tmp ∉ (r.live.zip ws).map Prod.fst := by rw [zip_keys _ _ width]; exact separate tmp hit
    simp only [Results.locals,hit,result,bs,Option.toList_some,List.map_cons,List.map_nil]
    rw [List.zip_append width,outside miss]
    simp
  have agree (n : Nat) (mem : n ∈ r.live) :
      ∃ v, xs.lookup n = some v ∧ (r.locals.zip result).lookup n = some v := by
    have has : n ∈ xs.map Prod.fst := by rw [bound]; exact r.available _ (List.mem_append_left _ mem)
    obtain ⟨ok,yes⟩ := selected left n mem
    have seen : n ∈ (r.live.zip ws).map Prod.fst := by rw [zip_keys _ _ width]; exact mem
    rw [suffix has] at ok yes
    unfold Results.locals result
    rw [List.zip_append width,suffix seen,ok]
    obtain ⟨v,read⟩ := Option.ne_none_iff_exists'.mp yes
    exact ⟨_,read,read⟩
  refine ⟨result,?_,sizes,restored (Scope.tracks_table r.active) r.clean bound (by rw [zip_keys _ _ sizes]; exact r.available)
    agree r.nonempty,writes⟩
  unfold Results.selected result bs
  cases step : r.update with
  | none => simpa using right
  | some tmp => exact addLast right (reached.buffer (r.published (by rw [step]; rfl)))

end Decompiler.High.Outline
