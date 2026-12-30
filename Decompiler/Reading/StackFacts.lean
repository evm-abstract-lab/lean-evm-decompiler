import Decompiler.Reading.Operand

namespace Decompiler.Reading.Operand

open EvmSemantics EVM

abbrev Facts := Array (Option UInt256)

def lookup {α : Type} (a : Array (Option α)) (d : Nat) := a[d]?.join

def Models (a : Facts) (stack : List UInt256) : Prop :=
  ∀ d w, lookup a d = some w → stack[d]? = some w

theorem models_empty (s : List UInt256) : Models #[] s := by simp [Models, lookup]

def relay {α : Type} (literal : UInt256 → α) (e : Effect) (get : Nat → Option α) (d : Nat) : Option α :=
  match e with
  | .literal w => if d == 0 then some (literal w) else get (d-1)
  | .dup n => get (if d == 0 then n else d-1)
  | .swap n => get (if d == 0 then n else if d == n then 0 else d)
  | .binary _ => if d == 0 then none else get (d+1)
  | .shift p q => if d < q then none else get (p+(d-q))
  | .unknown => none

def width (limit : Nat) (e : Effect) (n : Nat) : Nat :=
  min limit (match e with
    | .literal _ => n+1
    | .dup _ => if n == 0 then 0 else n+1
    | .swap k => if n == 0 then 0 else max n (k+1)
    | .binary _ => n-1
    | .shift p q => if p < n then n-p+q else 0
    | .unknown => 0)

def advance (e : Effect) (a : Facts) : Facts :=
  (Array.range (width 32 e a.size)).map (relay id e (lookup a))

theorem read_sound {s t : List UInt256} {get : Nat → Option UInt256} {e : Effect} (ok : e.Describes s t)
    (h : ∀ d w, get d = some w → s[d]? = some w) (d : Nat) (w : UInt256) (k : relay id e get d = some w) : t[d]? = some w := by
  cases e with
  | unknown => simp [relay] at k
  | literal v =>
    change t = v :: s at ok
    subst t
    cases d with
    | zero => simpa [relay] using k
    | succ n => exact h n w (by simpa [relay] using k)
  | dup n =>
    obtain ⟨v,atDepth,rfl⟩ := ok
    cases d with
    | zero =>
      have vEq := h n w (by simpa [relay] using k)
      simpa using atDepth.symm.trans vEq
    | succ d => exact h d w (by simpa [relay] using k)
  | swap n =>
    change s.exchange 0 n = some t at ok
    cases top : s[0]? with
    | none => simp [List.exchange,top] at ok
    | some x =>
      cases atN : s[n]? with
      | none => simp [List.exchange,top,atN] at ok
      | some y =>
        obtain rfl : (s.set 0 y).set n x = t := by simpa [List.exchange,top,atN] using ok
        have nz := (List.getElem?_eq_some_iff.mp top).1
        have nn := (List.getElem?_eq_some_iff.mp atN).1
        by_cases z : d = 0
        · subst d
          by_cases same : n = 0
          · subst n
            simpa [List.getElem?_set_self,nz,top,relay] using top.symm.trans (h 0 w (by simpa [relay] using k))
          · rw [List.getElem?_set_ne same,List.getElem?_set_self nz]
            exact atN.symm.trans (h n w (by simpa [relay] using k))
        · by_cases same : n = d
          · subst n
            rw [List.getElem?_set_self (by simpa using nn)]
            exact top.symm.trans (h 0 w (by simpa [relay,z] using k))
          · rw [List.getElem?_set_ne same,List.getElem?_set_ne (Ne.symm z)]
            exact h d w (by simpa [relay,z,Ne.symm same] using k)
  | binary f =>
    cases d with
    | zero => simp [relay] at k
    | succ n =>
      have same := congrArg (fun (xs : List UInt256) => xs[n]?) ok.1
      simp only [List.getElem?_drop] at same
      have wanted : get (2+n) = some w := by
        rw [show 2+n = n.succ+1 by omega]
        simpa [relay] using k
      simpa only [Nat.one_add] using same.trans (h _ _ wanted)
  | shift p q =>
    change t.drop q = s.drop p ∧ _ at ok
    by_cases before : d < q
    · simp [relay,before] at k
    · have x := congrArg (fun (xs : List UInt256) => xs[d-q]?) ok.1
      simp only [List.getElem?_drop] at x
      rw [show q+(d-q) = d by omega] at x
      exact x.trans (h _ w (by simpa [relay,before] using k))

theorem advance_sound {a : Facts} {s t : List UInt256} {e : Effect}
    (h : Models a s) (ok : e.Describes s t) : Models (advance e a) t := by
  intro d w v
  simp only [lookup,advance,Array.getElem?_map,Array.getElem?_range] at v
  split at v <;> simp_all [read_sound ok h]

def meet {α : Type} [BEq α] (a b : Array (Option α)) : Array (Option α) := (Array.range (min a.size b.size)).map fun d =>
  let x := lookup a d
  if x == lookup b d then x else none

theorem meet_sound {a b : Facts} {s : List UInt256} (h : Models a s ∨ Models b s) :
    Models (meet a b) s := by
  intro d w v
  by_cases bound : d < min a.size b.size
  · have value : (if lookup a d == lookup b d then lookup a d else none) = some w := by
      simpa only [lookup,meet,Array.getElem?_map,Array.getElem?_range,ite_eq_left bound,Option.map_some,Option.join_some] using v
    by_cases eq : lookup a d = lookup b d
    · have left : lookup a d = some w := by simpa only [beq_iff_eq.mpr eq,ite_true] using value
      exact h.elim (fun ok => ok d w left) (fun ok => ok d w (eq ▸ left))
    · simp [eq] at value
  · simp [lookup,meet,bound] at v

def covers {α : Type} [BEq α] (strong weak : Array (Option α)) : Bool :=
  (Array.range weak.size).all fun d => (lookup weak d).all fun w => lookup strong d == some w

theorem covers_empty {α : Type} [BEq α] (a : Array (Option α)) : covers a #[] = true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro d mem
  exact False.elim (Nat.not_lt_zero d (Array.mem_range.mp mem))

theorem covers_sound {strong weak : Facts} (ok : covers strong weak = true) {s : List UInt256}
    (h : Models strong s) : Models weak s := by
  intro d w v
  have bound : d < weak.size := by
    by_cases inside : d < weak.size
    · exact inside
    · simp [lookup,Array.getElem?_eq_none (Nat.le_of_not_gt inside)] at v
  have hit := Array.all_eq_true_iff_forall_mem.mp ok d (Array.mem_range.mpr bound)
  exact h d w (by simpa [v] using hit)

def target? (f : Facts) : Option Nat := (lookup f 0).map UInt256.toNat

theorem target_sound {f : Facts} {s : List UInt256} {d : Nat} (h : Models f s)
    (known : target? f = some d) : ∃ w, s[0]? = some w ∧ w.toNat = d := by
  obtain ⟨w,atZero,eq⟩ := Option.map_eq_some_iff.mp known
  exact ⟨w,h 0 w atZero,eq⟩

end Decompiler.Reading.Operand
