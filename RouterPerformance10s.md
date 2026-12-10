# Router performance follow-up: sub-10-second target

## Starting point and status

This branch starts at PR #38, commit
`ceb199a31bdd686a63ab8c3403c20ed1022046d1`.
This initial commit only records the requested work before implementation.
No performance improvement has been measured or claimed yet.

PR #38's recorded same-window Router measurements were 174.736 seconds for
source/evm64, 97.175 seconds for source/unrestricted, 190.668 seconds for
structured/evm64, and 108.280 seconds for structured/unrestricted.
Those historical observations are not measurements on this execution host.

## Goal

Find the structural causes of the PR #35 to PR #38 runtime regression and
aggressively optimize the real production path. The target is less than
10 seconds of end-to-end wall time for each Router source/structured and
evm64/unrestricted configuration in a fresh process. Record the machine,
commands, revisions, outputs, CPU time, peak RSS, and repeated measurements.

Implementation changes will be committed separately after opening the draft PR.

## Constraints

- Preserve the actual public result's stored HIR, execution correspondence,
  fixed language/base/model revisions, Lean v4.33.0, full-trace targets, and
  approved axiom policy.
- Preserve recovery precision and the existing required read identities,
  arrays, call provenance, and budget-failure behavior. A faster fallback or
  fixture-specific result is not success.
- Optimize algorithms, representations, dependency tracking, and exact reuse
  only with the required production-path contracts and Lean proofs.
- Keep GitHub Actions disabled under the user's existing authorization.
- Report remaining failures candidly; do not change timeouts, skip analysis,
  cache fixture output, or weaken validation to claim the target.

## Validation plan

Use Lean theorems for semantic and computation-equivalence properties.
The remaining integration boundaries require the mandated local build and test,
fresh-process timing and complete-output/precision comparisons, the unchanged
browser regression, and independent base-owned acceptance at the approved base
revision. Keep baseline and candidate measurements in the same environment.
Record attempted optimizations and rejection reasons as well as retained changes.
