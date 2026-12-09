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
  and the existing browser regression when rendering/runtime behavior could be
  affected. Do not add or restore automatic GitHub Actions CI unless explicitly
  requested. Use the base-owned verifier with an independently approved base
  revision for acceptance; local development checks do not replace independent
  acceptance.
- Evaluate precision and performance separately from soundness. A verified
  fallback can preserve the theorem without improving recovery quality.

See `SoundnessBase.md` for the language/contract/implementation boundary,
all-program migration theorem, and guarantees that repository layout alone does
not enforce.
