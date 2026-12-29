import EvmSemantics.EVM.Step
import Decompiler.IR.DefUse

namespace Decompiler.IR.Optimized

open EvmSemantics

/- Implementation-owned value representation. The fixed language continues
    to use `IR.Values`; these compact values are related by their observed stack. -/

/-- A dynamic use either names a materialized definition, receives a sampled
    predecessor definition, or embeds the result captured for its sole consumer.
    Two visits to the same source PC retain their own immutable word. -/
inductive ValueId (n : Nat) where
  | reg (id : Fin n) (origin : Option Nat)
  | incoming (origin : Option Nat) (word : UInt256)
  | literal (word : UInt256)
  | shared (producer : Nat) (word : UInt256)
  | inlineAt (producer consumer : Nat) (word : UInt256)
  deriving DecidableEq, Inhabited, Repr

def ValueId.origin? {n} : ValueId n → Option Nat
  | .reg _ p | .incoming p _ => p
  | .literal _ => none
  | .shared p _ | .inlineAt p _ _ => some p

def ValueId.map {n k} (f : Fin n → Fin k) : ValueId n → ValueId k
  | .reg i p => .reg (f i) p
  | .incoming p w => .incoming p w
  | .literal w => .literal w
  | .shared p w => .shared p w
  | .inlineAt p u w => .inlineAt p u w

structure Values where
  definitions : Array UInt256 := #[]
  names : List (ValueId definitions.size) := []
  entry : Option (Nat × List (ValueId 0)) := none
  available : Std.HashMap Nat (ValueId 0) := {}

def ValueId.get (definitions : Array UInt256) : ValueId definitions.size → UInt256
  | .reg i _ => definitions[i]
  | .literal w | .shared _ w | .incoming _ w | .inlineAt _ _ w => w

namespace Values

abbrev word (v : Values) := ValueId.get v.definitions

def read (v : Values) (names : List (ValueId v.definitions.size)) := names.map v.word

def observe (v : Values) := v.read v.names

def pass (v : Values) (names : List (ValueId v.definitions.size)) : Values := {v with names}

/-- Obtain the slot before appending the value. Keeping the old array
    live across the push would copy the accumulated definitions. -/
@[noinline] private def appendDefinition (v : Values) (names : List (ValueId v.definitions.size))
    (w : UInt256) (site : Option Nat) (slot : Nat) (current : slot = v.definitions.size) : Values :=
  let old (i : Fin v.definitions.size) : Fin (v.definitions.push w).size := ⟨i,by simp; omega⟩
  let fresh : Fin (v.definitions.push w).size := ⟨slot,by simp [current]⟩
  ⟨v.definitions.push w,.reg fresh site :: names.map (ValueId.map old),v.entry,v.available⟩

def bind (v : Values) (names : List (ValueId v.definitions.size)) (w : UInt256) (site : Option Nat := none) : Values :=
  appendDefinition v names w site v.definitions.size rfl

theorem bind_eq (v : Values) (names : List (ValueId v.definitions.size)) (w : UInt256) (site : Option Nat) :
    v.bind names w site =
    let old (i : Fin v.definitions.size) : Fin (v.definitions.push w).size := ⟨i,by simp; omega⟩
    let fresh : Fin (v.definitions.push w).size := ⟨v.definitions.size,by simp⟩
    (⟨v.definitions.push w,.reg fresh site :: names.map (ValueId.map old),v.entry,v.available⟩ : Values) := rfl

def capture (v : Values) : ValueId v.definitions.size → ValueId 0
  | .reg i p => .incoming p v.definitions[i]
  | .incoming p w => .incoming p w
  | .literal w => .literal w
  | .shared p w => .shared p w
  | .inlineAt p u w => .inlineAt p u w

def resolve (v : Values) : SSA.Ref → Option (ValueId v.definitions.size)
  | .word p => v.available[p]?.map (ValueId.map Fin.elim0)
  | .entry b d => do
    let (head,args) ← v.entry
    guard (b == head)
    return (← args[d]?).map Fin.elim0

private def choose (v : Values) (flow : DefUse) (pc : Nat) (inputs rest : List (ValueId v.definitions.size))
    (w : UInt256) : Values := Id.run do
  if let some x := flow.copies[pc]?.bind v.resolve then
    if v.word x == w then return v.pass (x :: rest)
  if let some m := flow.masks[pc]? then
    if let some x := inputs[m.argument]? then
      if let some bound := x.origin?.bind flow.resultMask then
        if bound == m.bits && v.word x == w then return v.pass (x :: rest)
  if let some use := flow.single[pc]? then return v.pass (.inlineAt pc use w :: rest)
  return v.bind rest w (some pc)

/-- Capture once at the original metered site. Only definitions with a
    compiled copy user need a lookup entry after they leave the live prefix. -/
def bindAt (v : Values) (flow : DefUse) (pc : Nat) (inputs rest : List (ValueId v.definitions.size))
    (w : UInt256) : Values :=
  let bound := v.choose flow pc inputs rest w
  if flow.captured.contains pc then
    match bound.names with
    | x :: _ => {bound with available := bound.available.insert pc (bound.capture x)}
    | [] => bound
  else bound

def parameters (words : List UInt256) : Values := {names := words.map (.incoming none)}

/-- Parallel edge substitution retains the sampled identities of all formals.
    The local definition table can be released, including on loop backedges. -/
private def argument (v : Values) (x : ValueId v.definitions.size) : Option Reading.Operand.WordSource → ValueId 0
  | some (.literal w) => if v.word x == w then .literal w else v.capture x
  | some (.producer p) => if x.origin? == some p then .shared p (v.word x) else v.capture x
  | none => v.capture x

def enter (v : Values) (pc : Nat := 0) (facts : Reading.Operand.WordSources := #[]) : Values :=
  let args := if facts.isEmpty then v.names.map v.capture else
    v.names.zipIdx.map fun (x,d) => v.argument x (Reading.Operand.lookup facts d)
  {definitions := #[],names := args,entry := some (pc,args)}

@[simp] theorem observe_parameters (xs : List UInt256) : (parameters xs).observe = xs := by
  simp [parameters,observe,read,List.map_map,Function.comp_def,word,ValueId.get]

@[simp] theorem observe_pass (v : Values) (names : List (ValueId v.definitions.size)) :
    (v.pass names).observe = v.read names := rfl

@[simp] theorem observe_bind (v : Values) (names : List (ValueId v.definitions.size)) (w : UInt256) (site : Option Nat := none) :
    (v.bind names w site).observe = w :: v.read names := by
  simp only [bind_eq, observe, read, List.map_cons, List.map_map,word,ValueId.get]
  congr 1
  · simp [Array.getElem_push]
  apply List.map_congr_left
  intro x _
  cases x <;> simp [ValueId.map,ValueId.get,Array.getElem_push]

private theorem observe_choose (v : Values) (flow : DefUse) (pc : Nat) (inputs rest) (w : UInt256) :
    (v.choose flow pc inputs rest w).observe = w :: v.read rest := by
  unfold choose
  dsimp only
  repeat' split
  all_goals first | rfl | apply observe_bind | (simp_all [observe_pass,read,word])

@[simp] theorem observe_bindAt (v : Values) (flow : DefUse) (pc : Nat) (inputs rest) (w : UInt256) :
    (v.bindAt flow pc inputs rest w).observe = w :: v.read rest := by
  unfold bindAt
  dsimp only
  split
  · split <;> exact observe_choose ..
  · exact observe_choose ..

private theorem captured (v : Values) (x : ValueId v.definitions.size) : ValueId.get #[] (v.capture x) = v.word x := by
  cases x <;> rfl

private theorem argument_word (v : Values) (x : ValueId v.definitions.size) (fact) :
    ValueId.get #[] (v.argument x fact) = v.word x := by
  cases fact with
  | none => exact captured ..
  | some f =>
    cases f <;> simp only [argument] <;> split <;>
      first | rfl | apply captured | (rename_i h; exact (beq_iff_eq.mp h).symm)

@[simp] theorem observe_enter (v : Values) (pc := 0) (facts : Reading.Operand.WordSources := #[]) :
    (v.enter pc facts).observe = v.observe := by
  unfold enter
  split
  · simp only [observe,read,List.map_map]
    exact List.map_congr_left (fun x _ => captured v x)
  · simp only [observe,read,List.map_map]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi : i < v.names.length := by simpa using h₂
      simpa [Function.comp_def,List.getElem_zipIdx] using argument_word v (v.names[i]'hi)
        (Reading.Operand.lookup facts i)

@[simp] theorem read_drop (v : Values) (n : Nat) : v.read (v.names.drop n) = v.observe.drop n :=
  List.map_drop ..

@[simp] theorem read_take (v : Values) (n : Nat) : v.read (v.names.take n) = v.observe.take n :=
  List.map_take ..

theorem exchange_map {α β : Type} (f : α → β) (xs : List α) (a b : Nat) :
    (xs.exchange a b).map (List.map f) = (xs.map f).exchange a b := by
  simp only [List.exchange, List.getElem?_map]
  cases xs[a]? <;> cases xs[b]? <;> simp [List.map_set]

end Values
end Decompiler.IR.Optimized
