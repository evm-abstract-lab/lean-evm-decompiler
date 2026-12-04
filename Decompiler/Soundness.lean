import Decompiler.Pass

namespace Decompiler

/-- 对同一初始状态，原始 Osaka 程序能观察到的每个结果，反编译后的 DSL 都允许。 -/
theorem decompile_sound {α : Type} (observe : List EvmSemantics.EVM.State → Option α)
    (runtime : ByteArray) (passes : List (Pass observe) := []) (strategy : Structure.Strategy := .dispatcher) :
    ∀ initial out, Behaves runtime initial observe out →
      Allows (decompile observe runtime passes strategy) initial observe out :=
  Pass.fold_sound (fun s out => allows_of_assembly (assemble_recoverProgram runtime strategy) s observe out) passes

end Decompiler
