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
