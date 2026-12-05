import Decompiler.SSA

namespace Decompiler.SSA

/-- Simultaneous edge arguments for demanded block parameters. -/
def Stack.arguments (s : Stack) (depths : List Nat) : List (Nat × Ref) :=
  depths.map fun d => (d,s.peek d)

theorem Stack.argument_live (s : Stack) {d : Nat} {ds : List Nat} (h : d ∈ ds) :
    (s.arguments ds).lookup d = some (s.peek d) := by
  induction ds with
  | nil => simp at h
  | cons x xs ih =>
    by_cases same : d = x
    · subst x; simp [arguments]
    · simpa only [arguments, List.map_cons, List.lookup, beq_eq_false_iff_ne.mpr same] using
        ih (List.mem_cons.mp h |>.resolve_left same)

/-- Physical predecessors of one printed continuation. Unknown includes every
    predecessor. When a union grows too large it stays open. -/
inductive Origins where
  | known (pcs : List Nat)
  | unknown
  deriving BEq, Inhabited, Repr

def Origins.admits (pc : Nat) : Origins → Prop
  | .known pcs => pc ∈ pcs
  | .unknown => True

def Origins.join : Origins → Origins → Origins
  | .known a, .known b =>
    let pcs := (a ++ b).eraseDups
    if pcs.length ≤ 16 then .known pcs else .unknown
  | _, _ => .unknown

theorem Origins.join_covers {a b : Origins} {pc : Nat}
    (h : a.admits pc ∨ b.admits pc) : (a.join b).admits pc := by
  cases a with
  | unknown => trivial
  | known xs =>
    cases b with
    | unknown => trivial
    | known ys =>
      change (if (xs ++ ys).eraseDups.length ≤ 16
        then Origins.known (xs ++ ys).eraseDups else .unknown).admits pc
      split
      · exact List.mem_eraseDups.mpr (List.mem_append.mpr h)
      · trivial

/-- A replacement for a join parameter must equal the expression on every
    admitted predecessor. The proof is erased from the executable. -/
def common? {α : Type} [DecidableEq α] (values : List α) :
    Option {value : α // ∀ x ∈ values, x = value} :=
  match values with
  | [] => none
  | first::rest =>
    if h : ∀ x ∈ rest, x = first then
      some ⟨first, by
        intro x mem
        exact (List.mem_cons.mp mem).elim id (h x)⟩
    else none

/-- Projecting several arguments is a simultaneous read in the predecessor's
    valuation, even when two loop-carried variables exchange slots. -/
theorem Stack.parallel_argument {α : Type} (s : Stack) (read : Ref → α)
    {d : Nat} {ds : List Nat} (h : d ∈ ds) :
    ((s.arguments ds).lookup d).map read = some (read (s.peek d)) := by
  rw [s.argument_live h, Option.map_some]

abbrev PhiGroup := List Nat × Ref

def choose : List PhiGroup → Nat → Option Ref
  | [], _ => none
  | (pcs,r) :: tail, pc => if pcs.contains pc then some r else choose tail pc

private def insert (pc : Nat) (r : Ref) : List PhiGroup → List PhiGroup
  | [] => [([pc],r)]
  | (pcs,s) :: rest => if r = s then (pc::pcs,s) :: rest else
    ([pc],r) :: (pcs,s) :: rest

def group : List (Nat × Ref) → List PhiGroup
  | [] => []
  | (pc,r) :: rest => insert pc r (group rest)

private theorem choose_insert (pc t : Nat) (r : Ref) (cs : List PhiGroup) :
    choose (insert pc r cs) t = if t == pc then some r else choose cs t := by
  cases cs with
  | nil => simp [insert,choose]
  | cons c rest =>
    obtain ⟨pcs,s⟩ := c
    by_cases eq : r = s <;> by_cases atPC : t = pc <;> simp [insert,choose,eq,atPC]

/-- Coalescing equal alternatives preserves priority even if a predecessor occurs
    twice. An unlisted predecessor selects the incoming stack fallback. -/
theorem choose_group (args : List (Nat × Ref)) (pc : Nat) :
    choose (group args) pc = args.lookup pc := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨source,r⟩ := a
    simp only [group,choose_insert,ih,List.lookup]
    cases h : pc == source <;> rfl

end Decompiler.SSA
