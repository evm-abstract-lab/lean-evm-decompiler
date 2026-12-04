import Decompiler.Bytecode
import EvmSemantics.EVM.BigStep
import EvmSemantics.EVM.StepF

namespace Decompiler.Osaka

open EvmSemantics EVM

/-- EELS push_n uses a right-zero-padded buffer read. The pinned model decodes
    just the available bytes. Correct the resulting word only on a successful
    truncated PUSH in an ordinary bytecode frame; keep the original code, PC,
    gas, stack faults, precompile dispatch and frame returns. -/
def padFinalPush (s next : State) : State := Id.run do
  let pc := s.pc.toNat
  let code := s.executionEnv.code
  let some b := code[pc]? | return next
  let missing := pushWidth b - (code.size - (pc+1))
  if missing == 0 || !s.isRunning || !next.isRunning then return next
  if Precompile.isPrecompileWithConfig s.executionEnv.precompileConfig s.fork
      s.executionEnv.codeAddr then return next
  match next.stack with
  | word :: rest => return {next with stack := UInt256.ofNat (word.toNat <<< (8*missing)) :: rest}
  | [] => return next

def adapt (step : State → State → Prop) (s t : State) : Prop :=
  ∃ original, step s original ∧ t = padFinalPush s original

abbrev Step := adapt EVM.Step

def next (s : State) : State := padFinalPush s (EVM.stepF s)

end Decompiler.Osaka
