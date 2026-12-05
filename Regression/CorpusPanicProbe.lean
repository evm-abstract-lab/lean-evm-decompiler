import Lean.Data.Json

/-! A separate native fixture exercises the worker startup hook's panic policy.
It is never dispatched by the production CLI.
-/

private def batchWorkerStartupSource := include_str ".." / "BatchWorkerStartup.h"

def main : IO UInt32 := do
  let recovered : Nat := panic! "corpus worker panic probe"
  IO.println s!"unexpected panic recovery: {recovered}"
  return 0
