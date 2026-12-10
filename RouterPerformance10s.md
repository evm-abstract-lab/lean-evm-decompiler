# Router performance follow-up: sub-10-second target

## Starting point and status

This branch starts at PR #38, commit
`ceb199a31bdd686a63ab8c3403c20ed1022046d1`.
This initial commit only records the requested work before implementation.
The first implementation stage is measured below; the sub-10-second target
is not yet achieved. This document will retain each measured stage separately.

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

## First native investigation and measured stage

The native baseline is PR #38's frozen production binary, SHA-256
`612a664b2e0f216e41039c873147dba915b76addc71c903cf0d8e687566d9f5f`.
A 100 Hz SIGPROF call-stack diagnostic collected 9,414 samples for Router
source/unrestricted. Its complete stdout matches the original PR #38 hash.
The instrumented run is diagnostic evidence, not a wall-time sample.

[The unmodified sampling summary](benchmarks/router-under-10s-baseline-profile.txt)
reports these **inclusive**, overlapping call-path shares:

| Production path | Samples as a share of all samples |
| --- | ---: |
| Byte solver `analyzePrepared` | 84.5% |
| Candidate retry driver | 60.7% |
| Actual `transferBlock` computation | 43.7% |
| `incomingWithRegions` | 19.4% |
| Repeated list-based `refineBounds` | 12.4% |
| Path feasibility | 11.1% |
| `ByteOrder.disjoint` | 7.6% |
| Destination binding retirement | 6.9% |
| State joins | 5.0% |

These percentages are not additive. The retry driver contains many of the
transfers and edge checks, and these call paths allocate and release shared
immutable structures. This is a CPU/algorithm regression, not evidence of a
GitHub CI, network, or browser-rendering-only delay.

The source shows repeated work at several levels. Cooperative range changes
start another byte solution; each rejected optional region/cell candidate can
restart the full work queue. A successful queue traversal is followed by
closure and physical publication. Scalar guard preparation, edge feasibility,
and list intersections are consequently repeated on the same complete inputs.
The final publication can itself reject a candidate after most of the graph
has already been processed. Candidate-count reduction is not by itself a
performance improvement, as PR #38's rejected batching experiments demonstrate.

The first retained commits address four independent costs:

- `87d60a95`: table-only fact-index extension, eliminating native copies of the
  growing dependent `facts ++ [fact]` argument. `Index.append_eq_reference`
  proves the complete certified result equal to the original recursion.
  Generated C has no growing-list append in the production function.
- `cc13ce1c`: indexed, order-preserving copy-demand traversal and independent
  checking. `close_eq_reference` preserves the entire result, including witness
  order, parents, duplicates, membership representation, and rejection.
- `5f0c2a82`: share complete ordered guard preparation and feasibility within
  the same refinement table. Cache collisions require full key equality.
  `cachedArrivals_eq`, `enterBlock_result`, and `runCached_eq` connect the actual
  reuse paths to the original calculations; state propagation and final checks
  remain in place.
- `f5da445d`: reuse one certified interval index across the order-disjointness
  query. `disjoint_eq_reference` is unconditional computational equality;
  the existing conditional source-soundness theorem retains its premises.

The corresponding 771-job native target build succeeded. The frozen candidate
SHA-256 is
`20cb23441b58a063cdceeda2f21e1a6861d62d1a79cb76106d2a0670fa25e1c6`.
Its complete tracked-input manifest is recorded with the raw measurement.

| First-stage source/unrestricted observation | PR #38 | First stage |
| --- | ---: | ---: |
| Wall seconds | 100.727672 | 72.252807 |
| User CPU seconds | 99.572565 | 70.942807 |
| Peak RSS MiB | 783.676 | 913.855 |

This is a 28.27% lower wall time in this **single paired observation**, with
higher peak memory. Both complete outputs have SHA-256
`d595218bdf3c54eb51f59ce303d42c0977199dbffb6c7d488be807c98b751c99`.
No output cache, fixture shortcut, diagnostic flag, or warm-up was used.
The host is an Intel Xeon Platinum 8573C with 9 visible logical CPUs,
using the unchanged Lean 4.33.0 release toolchain.

[Complete first-stage measurements and input provenance](benchmarks/router-under-10s-phase1.json)
retain the original commands, hashes, outputs, CPU/RSS values and lexical
precision metrics. The other three Router modes and the full required build,
test, browser and independent-acceptance gates are not established by this
first screen. The next implementation stage targets structural reuse and
avoiding publication work in failed speculative solver attempts.

## Second measured checkpoint

Checkpoint `2e7944e57669da30b9abcc3a33db2b5b54674631` adds four separately
reviewable implementation commits after the first native screen:

- `0b024ac7`: index common publication facts while preserving the first
  candidate's order and repeated occurrences.
- `a967c60a`: merge stacks by a linear paired traversal, share equal lists,
  index ordered site intersections, and allocate an unknown fallback only
  in its actual branch. `commonState_eq` covers the complete state.
- `3ec25944`: share stable binding histories, remove intermediate depth-pair
  lists, and construct each retirement frame once per arrival batch.
  `retireBlockBindings_eq` and `bindArrivals_eq` preserve the original result.
- `2e7944e5`: cache ordinary edge arrivals. The complete source size,
  destination block and ordered predecessor outputs must match. Destinations
  with region or cell parameters retain their original checks.
  `enterBlock_result` covers arbitrary cache contents and the actual caller.

The 771-job native target build succeeded. The frozen executable has SHA-256
`782ef3d2bf233e9a45ad90948d5f30d0cfe32652000780e633f3884269a90a2b`.
With other compilations and decompiler processes paused, a fresh
source/unrestricted invocation measured **61.300649 seconds** wall time,
**60.357195 seconds** user CPU, and **885.656 MiB** peak RSS. Its 330,954-byte
complete stdout has the same `d595218b...` hash as PR #38 and the first stage.
The command uses `--reading-context unrestricted --source-order --file`.

This is a **single candidate observation**, not a new paired or repeated
benchmark. It is 39.14% below the earlier same-host PR #38 observation and
15.16% below the first-stage observation. Neither these ratios nor this one
configuration establish the four-mode sub-10-second target.
[The raw second-stage measurement](benchmarks/router-under-10s-phase2.json)
records the exact command, binary, complete stdout hash and tracked-input
manifest. The first attempted CLI invocation used invalid option names and
exited with code 2; it is excluded from performance evidence.

Parallel experiments are investigating bounded histories of exact block
requests and deferred publication for failed region/cell trials. Diagnostic
times from concurrent or instrumented runs are not acceptance measurements.
