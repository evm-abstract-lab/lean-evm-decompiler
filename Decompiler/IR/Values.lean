import EvmSemantics.EVM.Step

namespace Decompiler.IR

open EvmSemantics

/-- Register identifiers in a specialized block. Each value-producing
    statement allocates a fresh SSA definition. The checkpoint map names
    values for full-trace observation and parallel edge arguments. -/
structure Values where
  definitions : Array UInt256 := #[]
  names : List (Fin definitions.size) := []

namespace Values

def read (v : Values) (names : List (Fin v.definitions.size)) : List UInt256 :=
  names.map fun id => v.definitions[id]

def observe (v : Values) := v.read v.names

def pass (v : Values) (names : List (Fin v.definitions.size)) : Values := ⟨v.definitions,names⟩

def bind (v : Values) (names : List (Fin v.definitions.size)) (word : UInt256) : Values :=
  let old (i : Fin v.definitions.size) : Fin (v.definitions.push word).size := ⟨i,by simp; omega⟩
  let fresh : Fin (v.definitions.push word).size := ⟨v.definitions.size,by simp⟩
  ⟨v.definitions.push word, fresh :: names.map old⟩

/-- Bind the successor's formals in parallel. This is the only point at
    which dead definitions can be discarded. -/
def parameters (words : List UInt256) : Values :=
  let args := words.toArray
  ⟨args,List.finRange args.size⟩

def enter (v : Values) : Values := parameters v.observe

@[simp] theorem observe_parameters (xs : List UInt256) : (parameters xs).observe = xs := by
  apply List.ext_getElem <;> simp [parameters, observe, read]

@[simp] theorem observe_pass (v : Values) (names : List (Fin v.definitions.size)) :
    (v.pass names).observe = v.read names := rfl

@[simp] theorem observe_bind (v : Values) (names : List (Fin v.definitions.size)) (word : UInt256) :
    (v.bind names word).observe = word :: v.read names := by
  simp [bind, observe, read, List.map_map, Function.comp_def, Array.getElem_push]

@[simp] theorem observe_enter (v : Values) : v.enter.observe = v.observe := by
  exact observe_parameters _

@[simp] theorem read_drop (v : Values) (n : Nat) : v.read (v.names.drop n) = v.observe.drop n :=
  List.map_drop ..

@[simp] theorem read_take (v : Values) (n : Nat) : v.read (v.names.take n) = v.observe.take n :=
  List.map_take ..

theorem exchange_map {α β : Type} (f : α → β) (xs : List α) (a b : Nat) :
    (xs.exchange a b).map (List.map f) = (xs.map f).exchange a b := by
  simp only [List.exchange, List.getElem?_map]
  cases xs[a]? <;> cases xs[b]? <;> simp [List.map_set]

end Values
end Decompiler.IR
