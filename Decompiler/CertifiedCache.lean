namespace Decompiler.CertifiedCache

/-- One result of a pure computation, tied to its complete input. The
    computation itself is a type parameter: the certificate cannot be reused
    with a different source, range table, or analysis configuration. -/
structure Entry {α β : Type} (compute : α → β) where
  input : α
  result : β
  correct : result = compute input

def capture {α β : Type} (compute : α → β) (input : α) : Entry compute :=
  ⟨input,compute input,rfl⟩

/-- A hit requires full input equality. A stale entry is harmless: it takes
    the original computation path, so reuse cannot hide a changed predecessor
    state or an accidentally missed worklist re-enqueue. -/
def resolve {α β : Type} [DecidableEq α] (compute : α → β)
    (input : α) (previous : Option (Entry compute)) : Entry compute :=
  match previous with
  | none => capture compute input
  | some cached =>
      if same : cached.input = input then
        ⟨input,cached.result,cached.correct.trans (congrArg compute same)⟩
      else capture compute input

theorem resolve_input {α β : Type} [DecidableEq α] (compute : α → β)
    (input : α) (previous : Option (Entry compute)) :
    (resolve compute input previous).input = input := by
  cases previous with
  | none => rfl
  | some cached => simp only [resolve]; split <;> rfl

/-- Equality covers the entire result, including failure flags, diagnostics
    and intermediate claims. The cache changes runtime work, not the logical
    computation or the caller's resource-accounting policy. -/
theorem resolve_result {α β : Type} [DecidableEq α] (compute : α → β)
    (input : α) (previous : Option (Entry compute)) :
    (resolve compute input previous).result = compute input := by
  have correct := (resolve compute input previous).correct
  simpa only [resolve_input] using correct

theorem resolve_hit {α β : Type} [DecidableEq α] (compute : α → β)
    (input : α) (cached : Entry compute) (same : cached.input = input) :
    (resolve compute input (some cached)).result = cached.result := by
  simp only [resolve,same,↓reduceDIte]

theorem resolve_miss {α β : Type} [DecidableEq α] (compute : α → β)
    (input : α) (cached : Entry compute) (different : cached.input ≠ input) :
    resolve compute input (some cached) = capture compute input := by
  simp only [resolve,different,↓reduceDIte]

end Decompiler.CertifiedCache
