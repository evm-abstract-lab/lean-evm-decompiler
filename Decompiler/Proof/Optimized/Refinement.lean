import Decompiler.Proof.Optimized.Return

namespace Decompiler.Proof.Optimized

open EvmSemantics EVM IR

private theorem invoke_shape {a : IR.Optimized.Runtime} {b : IR.Runtime}
    (h : Related a b) (av : IR.Optimized.Values) (bv : IR.Values)
    (world : World) (request : CallRequest) :
    (a.invoke av world request).body = (b.invoke bv world request).body ∧
      (a.invoke av world request).callers.map (·.body) =
        (b.invoke bv world request).callers.map (·.body) := by
  unfold IR.Optimized.Runtime.invoke IR.Runtime.invoke
  rw [h.pc]
  dsimp only
  cases frames : (request.launch (world.carrier b.pc) []).callStack with
  | nil => simpa only [frames] using And.intro h.body h.frames
  | cons frame tail =>
    simp only [List.map_cons]
    exact ⟨True.intro,by rw [h.body,h.frames]⟩

private theorem commit_shape {a : IR.Optimized.Runtime} {b : IR.Runtime}
    (h : Related a b) (next : UInt256)
    (ap : Plan (IR.Optimized.ValueId a.values.definitions.size))
    (bp : Plan (Fin b.values.definitions.size)) (update : Update) :
    (a.commit next ap update).body = (b.commit next bp update).body ∧
      (a.commit next ap update).callers.map (·.body) =
        (b.commit next bp update).callers.map (·.body) := by
  cases update with
  | advance world value => cases value <;> exact ⟨h.body,h.frames⟩
  | parallel => exact ⟨h.body,h.frames⟩
  | enter => exact ⟨h.body,h.frames⟩
  | halt => exact ⟨h.body,h.frames⟩
  | invoke world request => exact invoke_shape h _ _ world request

/-- Both register representations feed exactly the same concrete operands to
the fixed instruction semantics. Their schedules may differ, but each selected
plan carries the same specialization certificate. -/
theorem execute_related {a : IR.Optimized.Runtime} {b : IR.Runtime}
    (h : Related a b) (i : Instruction) : Related (a.execute i) (b.execute i) := by
  have state : (a.execute i).observe = (b.execute i).observe := by
    rw [execute_observe, Decompiler.Proof.execute_observe, h.body, h.state]
  have plans : mapPlan a.values.word (i.specialize a.values.names) =
      mapPlan (fun n => b.values.definitions[n]) (i.specialize b.values.names) := by
    rw [← specialize_map, ← specialize_map]
    change i.specialize a.values.observe = i.specialize b.values.observe
    rw [h.values]
  have inputs : a.values.read (i.specialize a.values.names).inputs =
      b.values.read (i.specialize b.values.names).inputs := congrArg (·.inputs) plans
  have arity : a.values.names.length = b.values.names.length := by
    have sizes := congrArg List.length h.values
    simpa only [IR.Optimized.Values.observe, IR.Optimized.Values.read,
      IR.Values.observe, IR.Values.read, List.length_map] using sizes
  have shape : (a.execute i).body = (b.execute i).body ∧
      (a.execute i).callers.map (·.body) = (b.execute i).callers.map (·.body) := by
    unfold IR.Optimized.Runtime.execute IR.Runtime.execute
    simp only [IR.Optimized.Selection.agrees, IR.Selection.agrees]
    rw [h.body, h.pc, h.world, arity, inputs]
    cases outcome : i.eval b.body.image.targets b.pc b.world b.values.names.length
        (b.values.read (i.specialize b.values.names).inputs) with
    | error error => exact ⟨rfl,h.frames⟩
    | ok update =>
      apply commit_shape
      exact ⟨rfl,by simpa only [IR.Optimized.Runtime.observe,IR.Runtime.observe,h.world,h.pc] using h.state,h.frames⟩
  exact ⟨shape.1,state,shape.2⟩

private theorem replace_world_halt {a : IR.Optimized.Runtime} {b : IR.Runtime}
    (h : Related a b) (world : World) (halt : HaltKind) :
    Related {a with world, halt} {b with world, halt} := by
  refine ⟨h.body,?_,h.frames⟩
  exact congrArg (fun s : State => {s with toSharedState := world, halt}) h.state

/-- One semantic checkpoint, including precompiles and suspended callers,
preserves the relation independently of the analysis plan. -/
theorem rawStep_related {a : IR.Optimized.Runtime} {b : IR.Runtime}
    (h : Related a b) : Related a.rawStep b.rawStep := by
  unfold IR.Optimized.Runtime.rawStep IR.Runtime.rawStep
  dsimp only [Id.run,pure]
  rw [h.running,h.world]
  cases live : b.running with
  | false =>
    simp only [Bool.not_false,↓reduceIte]
    cases ha : a.callers with
    | nil =>
      cases hb : b.callers with
      | nil => exact h
      | cons p ps => have impossible := h.callers_length; simp [ha,hb] at impossible
    | cons p ps =>
      cases hb : b.callers with
      | nil => have impossible := h.callers_length; simp [ha,hb] at impossible
      | cons q qs => exact resume_related h ha hb
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    by_cases pre : Precompile.isPrecompileWithConfig b.world.executionEnv.precompileConfig
        b.world.executionEnv.fork b.world.executionEnv.codeAddr = true
    · simp only [dite_eq_left pre]
      cases result : Precompile.runWithConfig b.world.executionEnv.precompileConfig
          b.world.executionEnv.fork b.world.executionEnv.codeAddr b.world.executionEnv.calldata
          b.world.gasAvailable pre with
      | outOfGas => exact replace_world_halt h _ _
      | success out used => exact replace_world_halt h _ _
    · simp only [dite_eq_right pre]
      have ready : Related {a with body := a.active, flow := a.activeFlow}
          {b with body := b.active} := ⟨h.active,h.state,h.frames⟩
      simpa only [h.active,h.pc,h.world] using execute_related ready (b.active.atPC b.pc)

theorem Related.step {a : IR.Optimized.Runtime} {b : IR.Runtime}
    (h : Related a b) : Related a.step b.step :=
  pad_related h (rawStep_related h)

end Decompiler.Proof.Optimized
