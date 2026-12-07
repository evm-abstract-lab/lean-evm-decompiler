import EvmIR.Failure

namespace Decompiler.Failure

/-- Bounded backward closure on basic-block successors. Cycles, open transfers
    and successful terminals never acquire a failure rank. -/
def ranks (succ pred : Array (List Nat)) (reverts : Array Bool) : Array (Option Nat) := Id.run do
  let n := succ.size
  let mut result : Array (Option Nat) := Array.replicate n none
  let mut left := succ.map (·.length)
  let mut height := Array.replicate n 0
  let mut queue := []
  for i in [:n] do
    if reverts[i]?.getD false then
      result := result.set! i (some 0)
      queue := i :: queue
  for _ in [:n] do
    let t :: rest := queue | break
    queue := rest
    let rank := (result[t]?.join).getD 0
    for p in pred[t]?.getD [] do
      if (result[p]?.join).isSome then continue
      left := left.modify p (·-1)
      height := height.modify p (max (rank+1))
      if left[p]! == 0 then
        result := result.set! p (some height[p]!)
        queue := p :: queue
  return result

end Decompiler.Failure
