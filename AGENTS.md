# Decompiler soundness boundary

The exact `lean_evm_decompiler_base` dependency owns the approved EVM/IR
semantics, observation function, and `SoundFor` contract. This repository owns
the implementation and proofs about that implementation.

- Ordinary analysis, recovery, optimizer, and proof changes must continue to
  satisfy `DecompilerBase.Correct` for the actual public `Decompiler.decompile`.
- Keep the extracted semantic module paths as import-only compatibility shims.
  Do not recreate local copies or shadow `DecompilerBase`/reference-model modules.
- Do not change the approved base revision, Lean toolchain, semantic dependency
  versions, full-trace target, or axiom policy just to make an implementation
  proof pass. Propose any required base upgrade separately and explain it.
- Keep the public runtime entry aligned with the proved function. New unverified
  native or runtime substitutions require separate review of that boundary.
- Run `lake build` and `lake test` for substantive implementation changes. Use
  the base-owned verifier for acceptance against an independently approved base
  revision; candidate-controlled CI is a development check.
- Evaluate precision and performance separately from soundness. Falling back to
  an existing sound result can preserve the theorem without improving quality.

See `SoundnessBase.md` for contract scope, extraction provenance, and the
permissions and release conditions that code alone does not enforce.
