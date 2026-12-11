# Decompiler soundness boundary

`lean_evm_ir` owns the fixed language syntax and reference execution.
`lean_evm_decompiler_base` owns source semantics adaptation, observations,
`Decompiler.HIR.SoundFor`, and independent acceptance. The EVM model is the
organization fork at the approved upstream commit. This repository owns analysis,
recovery, optimization, runtime representations, metadata, and their proofs.

- Preserve `DecompilerBase.Correct` for the actual public `Decompiler.decompile`
  output's stored `.toHIR` field. Do not certify a separate unused output.
- Preserve actual optimized admission/source identity and
  `decompile_execution_correct`, binding `Activation.step`, `.done`, and
  `.observe` to the fixed reference interpretation of that exact HIR object.
- Keep fixed language module paths as import-only `EvmIR.*` shims, except the
  documented Word/Failure splits whose analysis algorithms belong here.
  Do not shadow `EvmIR`, `DecompilerBase`, or reference-model module paths.
- `Program` is an implementation wrapper extending the fixed `HIR.Program`.
  Memory plans, reports, abstract domains and caches may change here; they must
  not redefine the inherited language's semantics or the base's observations.
- Do not change approved language/base revisions, Lean toolchain, model commits,
  full-trace targets, or axiom policy merely to make a proof pass. Propose any
  genuine specification upgrade separately and explain it.
- Keep the public runtime entry aligned with the proved functions. Unverified
  native/runtime substitutions need separate review of that boundary.
- Run `lake build` and `lake test` locally for substantive implementation changes
  and the browser regression in the sibling lean-evm-decompiler-web repository when rendering/runtime behavior could be
  affected. Do not add or restore automatic GitHub Actions CI unless explicitly
  requested. Use the base-owned verifier with an independently approved base
  revision for acceptance; local development checks do not replace independent
  acceptance.
- Evaluate precision and performance separately from soundness. A verified
  fallback can preserve the theorem without improving recovery quality.

## Prefer theorems to redundant tests

- Before adding or running a Lean-related test, identify the property being
  checked and consider whether a Lean theorem can establish it instead. Prefer
  proving feasible semantic contracts: soundness, equivalence, algebraic laws,
  refinement preservation, normalization stability, and closure conditions.
- State and prove properties for the actual implementation and all inputs under
  the declared assumptions. A proof about a detached model or unused function
  does not replace verification of the production path. Do not treat a planned
  proof, an unproved assumption, or a weaker theorem as completed coverage.
- When a checked theorem covers the same implementation, input scope and
  conclusion, do not add or rerun example tests that provide no additional
  coverage. Before selecting tests, briefly identify the remaining property or
  integration boundary in the verification plan or change description; one
  explanation per related group is sufficient.
- Separate semantic correctness, closure and termination claims. Proving that
  a queue is empty or that a checker returns `closed = true` does not by itself
  prove the facts sound, the transformation equivalent, or every run terminating.
  Connect executable checks and certificates to their stated semantic theorems.
- Keep necessary validation for compiled/native behavior, browser integration,
  readability, performance/resource use, and other properties not covered by
  theorems. Proof checking and the required build, test, browser and independent
  base-acceptance gates above still apply when their existing conditions hold.
  Do not weaken those gates, the specification, or the approved axiom policy
  merely to claim that testing has been replaced by proof.

See `SoundnessBase.md` for the language/contract/implementation boundary,
all-program migration theorem, and guarantees that repository layout alone does
not enforce.
