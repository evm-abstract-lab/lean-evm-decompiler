# Router performance follow-up: sub-10-second target

## Latest continuation — 2026-12-10

The resumed four-agent swarm, current AMD-host repeated four-configuration
measurements, production-path proofs, sampled-memory recovery, original local
gate results and browser environment block are documented in
[RouterMemoryRecoverySwarm20261210.md](RouterMemoryRecoverySwarm20261210.md).
The earlier byte-identical stage is retained separately in
[RouterPerformanceSwarm20261210.md](RouterPerformanceSwarm20261210.md).
The sub-10-second target is still unmet. The final exact-SHA independent gate
outcomes are posted in PR #41 and Issue #44 after that report is frozen.

The sections below retain the **earlier Intel-host investigation**. Statements
below about an offline executor, pending final measurements, or the current
fastest observation describe that historical checkpoint, not the resumed host.


## Starting point and status

This branch starts at PR #38, commit
`ceb199a31bdd686a63ab8c3403c20ed1022046d1`.
This initial commit only records the requested work before implementation.
Four implementation checkpoints are measured below; the sub-10-second target
is not yet achieved. The current fastest source/unrestricted observation is
52.970121 seconds. Each measured stage is retained separately. Public swarm
coordination and external contributions are recorded in [Issue #44](https://github.com/evm-abstract-lab/lean-evm-decompiler/issues/44).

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

## Third checkpoint and rejected experiments

Checkpoint `9b210794410b7a37dcff641925137d670b8419f1` adds six-version
histories of complete transfer requests, a nine-field propagation projection,
and deferred full publication. The historical full instruction and block loop
are retained, and the projection is related to those actual functions by
all-input theorems. Candidate region-phi rejection avoids optional publication
only after the original closure, budget and mandatory physical checks pass.
Ordered fact intersections stop on empty survivors and scan directly once at
most four survivors remain.

A single quiet window ran each of the following fresh processes in this order:

| Candidate | Wall seconds | User CPU seconds | Peak RSS MiB |
| --- | ---: | ---: | ---: |
| Phase 3 | 54.655957 | 50.970661 | 1212.875 |
| Only restore the old ordered intersection | 55.185145 | 51.670830 | 1214.918 |
| Ordered pure Task mapping of eligible transfer alternatives | 63.030331 | 88.587992 | 1223.320 |

All exited successfully without stderr and produced the complete 330,954-byte
stdout with the original `d595218b...` hash. These are individual observations,
not repeated estimates. The intersection difference is too small to establish
a significant benefit. The Task experiment increased wall and CPU time and
was rejected; its implementation was never added to the production path.
[The raw phase-3 evidence](benchmarks/router-under-10s-phase3.json) includes
binary hashes and the exact source patches needed to reproduce both experiments
from the fixed checkpoint. Rebuild all dependent Lean and generated C modules
when applying an experiment: mixing specialization objects from different
versions previously caused an invalid diagnostic binary and a crash.

A concurrent phase-3 diagnostic had taken 79.64 seconds. It is excluded from
these measurements; its discrepancy demonstrates why a competing compilation
or instrumented process must not be used as a performance acceptance sample.

## Fourth checkpoint

Checkpoint `72026ce48be00ed05608bdf1abf1db5a0ae185e4` also includes exact
PUSH0–PUSH32 handling in the light transfer, a baseline-validation projection
with the original dynamic scalar-name/capture-liveness behavior, and reuse of
the current prepared guard memo when upgrading a deferred transfer. If the
baseline itself is returned, its complete original publication is still
materialized. The full `lake build decompile` completed successfully.

With the other agents' CPU tasks paused, the fresh-process source/unrestricted
run measured **52.970121 seconds wall**, **50.929569 seconds user CPU**,
**1.813853 seconds system CPU**, and **1123.449 MiB peak RSS**. It exited 0,
had no stderr, and retained the exact complete stdout hash. The binary SHA-256
is `caae1837df9a8feaec20777d214be54254d38a536d58eb67fe9e3bf81aac2176`.
[Raw phase-4 data and the complete tracked-input manifest](benchmarks/router-under-10s-phase4.json)
are retained for independent comparison.

This is one candidate observation. Wall time is 1.686 seconds below phase 3,
but user CPU time is effectively unchanged; this does not establish a
significant CPU improvement from the latest changes. Relative to the earlier
same-host baseline, wall time is 47.41% lower, with increased peak memory.
The other three configurations, repeated measurements and final acceptance
are still required. The 10-second target has **not** been met.

## Fifth checkpoint: regression and cache ablation

Checkpoint `cbaec9482e7b8c5ef803aafc2d6324f813ad298c` adds separate
literal-index (`25676424`), block-name (`59b9d0a2`), and exact single-state
cache (`cbaec948`) commits. The full native target build passed. With known
collaborators' CPU tasks stopped and the shared compilation lock held, one
fresh source/unrestricted process measured **56.786028 seconds wall**,
**54.574299 seconds user CPU**, and **1161.285 MiB RSS**. Complete stdout
remained byte-identical. This is slower than phase 4; phase 4 remains the
fastest observed production checkpoint. The new cache is not a demonstrated
performance improvement.

A separate diagnostic bypassed only the generated C `replayLocally` function
body through the existing original replay. All generated declarations, object
layouts and other objects were retained. An unmodified relink first reproduced
the production `e748d9b0...` binary exactly. With known CPU work paused, the
bypass measured 58.414887 wall / 56.017106 user / 2.238534 system seconds,
again with the complete original stdout. It is a C diagnostic, not a proposed
native substitution or an all-input Lean equivalence proof. One such
observation does not establish a significant difference; disabling this cache
did not recover the phase-4 observation.

An independently instrumented coherent phase-5 executable found only 6 exact
single-state hits in 76,875 requests: 3/20,892 full, 0/24,507 core, and
3/31,476 validation. The earlier phase-2 sample did not separate these modes,
included different range rounds, and preceded later whole-group interception.
Its roughly one-third duplicate fraction therefore cannot predict this
cache's current hit rate. The cache survives candidate retries but is reset
for each scalar range table. The generated C also evaluates `collectedLocal`
before its full-mode switch and then discards it; however, that redundant
check measured only about 0.022 thread-CPU seconds, insufficient to explain
the entire regression. Its correction and the name-snapshot implementation
are being checked separately.

[Raw phase-5 results, input manifest, cache-bypass provenance and counters](benchmarks/router-under-10s-phase5.json)
retain the failed screen. An additional phase-4 boundary diagnostic measured
44.344 thread-CPU seconds inside three `ControlCache` calls, 49.677 seconds
inside `prepareReading` (including those calls and 2.972 seconds of initial
range analysis), and 3.155 seconds in source rendering. Its total process CPU
was 56.913 seconds, leaving about 12.57 seconds outside `ControlCache`.
These are nested, concurrent diagnostic timings, not additive standalone
benchmarks. [Exact boundary evidence](benchmarks/router-under-10s-phase4-boundaries.json)
includes the complete output hash and the bit-identical unwrapped relink.

## Sixth checkpoint and the next rejected screen

Production checkpoint `0fe45b3867011b22516f087e9ad1d5f7504bb0d2` contains three separate
corrections: deferring unused collected projections (`3df1d2aa`), literal
MLOAD alias handling (`1f06c9d9`), and concrete shared block-name snapshots
(`0fe45b38`). The all-input proofs retain the historical full implementation,
including repeated PCs and complete publication. The native target build
completed successfully.

Generated C exposed a flaw in phase 5's intended representation: the curried
name resolver rebuilt and immediately forced a new thunk at each query.
Matching cache keys did not establish physical sharing. Phase 6 stores a real
snapshot object; generated C constructs its thunk once per block and reads
the stored field on subsequent queries.

| Checkpoint | Wall seconds | User CPU seconds | Peak RSS MiB |
| --- | ---: | ---: | ---: |
| Phase 4, fastest single production observation | 52.970121 | 50.929569 | 1123.449 |
| Phase 6, latest published production code | 55.101560 | 52.371425 | 1164.215 |
| Phase 7, uncommitted three-change candidate | 56.409473 | 53.849769 | 1211.898 |

These are fresh-process single observations with all known workers' CPU tasks
paused. Both latest outputs remain byte-identical to the complete PR #38
baseline: 330,954 bytes, SHA-256
`d595218bdf3c54eb51f59ce303d42c0977199dbffb6c7d488be807c98b751c99`.
Phase 6 has not surpassed phase 4. Phase 7 combines recursive expression
sharing checks, guard-only context reuse, and a shared heap-write interval
index. Its coherent 773-job native build passed, but its measured runtime did
not improve. These candidate source changes are not included in this commit;
their individual performance contribution remains unverified.

A separate phase-5 name-resolver C ablation measured 56.254858 wall seconds
and did not recover phase 4. A typed cross-range block-history prototype
coherently rebuilt all native consumers but measured 60.273436 wall seconds
and 1525.656 MiB RSS; it was rejected and is absent from the production driver.
Both retained the complete original output.

A phase-6 guard counter probe found that 162,757 of 647,909 queries (25.12%)
left the raw guard suffix unchanged; 160,912 of those suffixes were nonempty.
This establishes redundant fact/index work. The phase-7 result demonstrates
why that count alone cannot establish a useful end-to-end optimization.

[Phase-6 completed measurements and diagnostic records](benchmarks/router-under-10s-phase6.json)
and [the phase-7 negative screen](benchmarks/router-under-10s-phase7-screen.json)
preserve the values read from completed native reports before the executor
lost its connection. The exact published phase-6 source is recoverable from
its commit; full local manifests and the uncommitted phase-7 candidate await
reconnection.

The main remaining implementation is complete-analysis dependency
certification. Actual full/core/validation ordinary blocks, macro groups and
complete region discovery/publication have passed isolated pinned-kernel
checks. The actual queue and candidate-retry historical bridges are still
being composed. No pending proof is reported as complete. The executor is
currently offline, so local implementation and final acceptance are blocked;
GitHub issue coordination remains available.

**The sub-10-second target is not achieved.** The final four-mode fresh-process
measurements, full build/test/browser checks, and independent exact-final-SHA
acceptance remain required.

## Open structural work and collaboration

Three independent investigations continue in Issue #44:

- Exact single-state reuse across different context IDs or growing ordered
  alternative lists, guarded by complete block/state equality. A phase-2
  deterministic sample found about one third of actual singleton evaluations
  repeated, but the phase-5 population above shows why that result must not be
  generalized to a different cache or solver stage.
- Certified reuse across cooperative range refinements. A coherent full native
  probe at the phase-3 checkpoint found that the second-to-third tables differ
  at seven ADD PCs and none of the third control-cache computation's 2,749,851
  actual raw range-table lookups reads them. A production optimization still
  needs complete dependency coverage and an all-input replay certificate;
  the runtime probe alone cannot justify skipping a solve.
- Lazy exact scalar-name snapshots and literal load handling, while retaining
  the historical full implementation and the projection correspondence.

[Issue #43](https://github.com/evm-abstract-lab/lean-evm-decompiler/issues/43)
contains a separate collaborator's investigation into the 16-alternative cap
and order-sensitive precision loss. It is cross-linked for evidence exchange;
these performance commits preserve the original join and refusal behavior.
The external capacity diagnostic reports unchanged solver/closure counts under
its precision prototype and makes no formal speed claim. Its broader precision
change is separate from this performance-equivalence work. Participants identify their scope and fixed revision in
comments; important results and failed experiments are shared, not inferred
from account identity.
