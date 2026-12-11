# PR #41: resumed performance swarm, 2026-12-10

The subsequent selected recovery/refactoring stage, changed-output audit and
latest validation are in
[RouterMemoryRecoverySwarm20261210.md](RouterMemoryRecoverySwarm20261210.md).
This file preserves the independently measured first-stage checkpoint.

## Updated user criteria

The user explicitly permits refactoring and changed output, including output
with fewer explicit memory operations. Byte-identical stdout is **not** a hard
acceptance requirement. The first stage below used it as a conservative control;
later candidates may change the reading when the recovered computation, source
lifetimes and interactions are justified. Fewer printed operations alone are
not evidence that a formerly unexplained read or write has been recovered.

## Stage 1 result and remaining target

This round continues from the unchanged PR head
`112d7cb56efd1ea183582cbc562b6ad6a401d80d` and retains five separately reviewable
implementation commits. The final code commit of this measured stage is
`ea9e2832d28fc6d56f5124989086405c8a2d9220`, tree
`69ecf96af4cc164c3f2a28d5245add2642d7d94b`.
The measured local code commit `6f0725ad00d2ae8c72c4724161b4868cfc45b5ea`
has exactly that tree. GitHub commit metadata differs; source does not.
[The complete local/public commit map](benchmarks/swarm-20261210/commit-map.json)
records the tree identity at every checkpoint.

**The sub-10-second target is not achieved.** This is the frozen first-stage
comparison before the broader recovery/refactoring candidates. The comparison below
establishes the observed improvement on this host, not a universal speedup or
a result on the previous Intel host. The original browser regression remains
blocked before page assertions by the missing Chromium executable. The PR stays draft.

Four agents using the requested GPT-6.2 Astra/max configuration handled range
transfers, guard/heap queries, transfer/solver integration, and independent
review. The environment allowed four active slots including the coordinator,
so the fourth reviewer started after an implementation lane completed.
Public synchronization is in [Issue #44](https://github.com/evm-abstract-lab/lean-evm-decompiler/issues/44).

## Repeated end-to-end measurements

Host: AMD EPYC 9V74, 9 visible logical CPUs, Linux x86-64, official unchanged
Lean 4.33.0 release. `LEAN_NUM_THREADS` was unset for both measured binaries.
Builds used three Lean workers; compilation is not included in these timings.
The previous Intel Xeon Platinum 8573C observations are historical context only.

Each of the four cases has two fresh processes per version, in AB/BA order.
All known swarm compilation, testing and profiling work was idle throughout.
No warm-up, output cache, diagnostic preload, fixture shortcut, altered budget,
or special rendering flag was used. These small samples describe observed
performance; they do not establish a confidence interval or eliminate unknown
host noise. The binary and fixture hashes were checked again after the run.

| Case | Baseline median wall s | Candidate median wall s | Wall reduction | Median user CPU s, baseline / candidate | Median peak RSS MiB, baseline / candidate |
| --- | ---: | ---: | ---: | ---: | ---: |
| source / unrestricted | 56.353783 | 52.821858 | 6.27% | 54.061304 / 50.604136 | 1157.881 / 1171.842 |
| source / evm64 | 95.429836 | 84.468349 | 11.49% | 92.603943 / 81.616478 | 1261.133 / 1280.168 |
| structured / unrestricted | 73.936070 | 66.043350 | 10.68% | 71.243776 / 63.636479 | 1157.496 / 1173.248 |
| structured / evm64 | 111.703099 | 102.115956 | 8.58% | 108.797779 / 99.008747 | 1259.533 / 1279.654 |

[Raw samples, command lines, resource metrics and lexical counts](benchmarks/swarm-20261210/matrix.json)
are retained without rounding. With two observations the median is their mean;
the individual measurements are also listed below.

| Case | Round | Version | Wall s | User CPU s | Peak RSS MiB |
| --- | ---: | --- | ---: | ---: | ---: |
| source / unrestricted | 1 | baseline | 55.945239 | 53.688764 | 1158.770 |
| source / unrestricted | 1 | candidate | 52.577141 | 50.249430 | 1174.770 |
| source / unrestricted | 2 | candidate | 53.066574 | 50.958842 | 1168.914 |
| source / unrestricted | 2 | baseline | 56.762327 | 54.433845 | 1156.992 |
| source / evm64 | 1 | baseline | 96.154337 | 93.193774 | 1262.129 |
| source / evm64 | 1 | candidate | 84.995636 | 82.117257 | 1280.461 |
| source / evm64 | 2 | candidate | 83.941062 | 81.115698 | 1279.875 |
| source / evm64 | 2 | baseline | 94.705335 | 92.014111 | 1260.137 |
| structured / unrestricted | 1 | baseline | 73.776312 | 70.992371 | 1158.102 |
| structured / unrestricted | 1 | candidate | 66.571315 | 64.127346 | 1173.152 |
| structured / unrestricted | 2 | candidate | 65.515385 | 63.145611 | 1173.344 |
| structured / unrestricted | 2 | baseline | 74.095827 | 71.495182 | 1156.891 |
| structured / evm64 | 1 | baseline | 113.139415 | 110.180336 | 1259.797 |
| structured / evm64 | 1 | candidate | 103.936508 | 100.665325 | 1279.750 |
| structured / evm64 | 2 | candidate | 100.295403 | 97.352169 | 1279.559 |
| structured / evm64 | 2 | baseline | 110.266783 | 107.415223 | 1259.270 |

### Complete output comparison

Every repetition exited successfully. For each case, both versions and both
repetitions have the same complete stdout SHA256. The comparison is over all
bytes, not selected recovered reads or counts. Visible-operation counts are
printed occurrences, not dynamic events or distinct EVM program counters.

| Case | Bytes | Lines | Complete stdout SHA256 |
| --- | ---: | ---: | --- |
| source / unrestricted | 330,954 | 6,539 | `d595218bdf3c54eb51f59ce303d42c0977199dbffb6c7d488be807c98b751c99` |
| source / evm64 | 309,412 | 6,264 | `c11ee8ba404555cc75121c9359f00dc0d576abcd9a2dba58fe8522f44b00fc65` |
| structured / unrestricted | 1,377,188 | 19,481 | `daa2230a5c199fb7281c43275aa551a01acfef3af908919d2f7b145467ba8306` |
| structured / evm64 | 1,322,516 | 18,970 | `42a6ee5c78351900b5ca48cab109a552246606a079b4ec38dd3aaccd43fe851b` |

The [explicit comparison record](benchmarks/swarm-20261210/output-comparison.json)
and unchanged Router region gates provide complementary evidence. Identical
text on these fixtures is a regression observation; the all-input theorems
below establish computation equivalence for their declared function boundaries.

## Retained transformations and proof boundaries

### Range transfers and context keys

[`15da2df3`](https://github.com/evm-abstract-lab/lean-evm-decompiler/commit/15da2df3f20e196d84cefca7a5ae71daf31baeab)
extracts the possible write window without constructing the full observation.
Instructions without a write return the existing cell list. `writeWindow_eq`
covers all instruction alternatives. `nextCells_eq_reference` proves complete
list equality for every state, program counter and instruction, preserving
order, duplicates, same-MSTORE-PC retirement and the exact 32-cell truncation.

[`aaf8734e`](https://github.com/evm-abstract-lab/lean-evm-decompiler/commit/aaf8734ee50212881560ec7f9db680c6153330b6)
computes stack height and ordered continuation targets in one traversal.
`key_eq_reference` proves equality of the whole context key for every body and
point, including target depth and duplicate targets at different depths.
Native C contains a tail loop and one final reversal, avoiding the former
length/zip/filter allocation chain.

### Complete guard fact index reuse

[`13ac24fa`](https://github.com/evm-abstract-lab/lean-evm-decompiler/commit/13ac24facdf7f0e5cfc12d390dd66aed774089ab)
stores the ordered guard-derived prefix, deduplicated guard-source suffix, and
certified index for their concatenation. Prefix facts can still repeat.
Each query builds only its operand prefix and filters the stored guard suffix
in the original first-occurrence order. If there are no operand facts, it
returns the stored guard Context directly.

`Prepared.query_eq` proves equality of the entire Context to the unchanged
pure reference for every range table, guard and operand list. The proof covers
all certified prepared values, arbitrary initial intervals (including empty or
out-of-word intervals), duplicate sources, first-occurrence order and hash
collisions. Hash-table keys still use full expression equality. The dependent
index relabeling is erased; it does not build a second runtime index.

### Reuse the existing index during heap updates

[`9a01c73e`](https://github.com/evm-abstract-lab/lean-evm-decompiler/commit/9a01c73ef0e17cd7da916eb2c75a4118230e3160)
adds `Heap.eraseWithIndex` and `Heap.writeWithIndex` in `ByteHeapIndex`.
`Heap.eraseWithIndex_eq` and `Heap.writeWithIndex_eq` prove equality of complete
heaps with the original `eraseUnder`/`writeUnder` for arbitrary certified
indexes, facts, starting heaps, addresses, lengths and values. Original Boolean
short-circuit order, segment order, fragments, duplicates, overflow checks and
the 48-segment truncation point are preserved. A literal zero length still
returns the original heap even when it already exceeds that cap.

[`ea9e2832`](https://github.com/evm-abstract-lab/lean-evm-decompiler/commit/ea9e2832d28fc6d56f5124989086405c8a2d9220)
wires five full-transfer sites, five core-transfer sites and one copy-macro
site to the current Context **after** `ResourceFacts.extend`. It does not pass
the adjacent region-only facts instead. `HeapUpdates.reference` selects the
unchanged list implementation, while production selects `HeapUpdates.indexed`.
`HeapUpdates.indexed_eq_reference`, the actual full/core projection theorems
and `summarize_eq_reference` bridge complete results to that reference.

Independent review of coherent native C found direct reuse of Context facts
and index, no `Index.ofFacts` in the new heap helper path, and preallocated
operation-table closures. The earlier phase-7 experiment requested a lazy
per-write interval index; its actual construction frequency was not recorded.
The retained candidate directly reuses the caller's already available index. Generic
application paths still occur; we do not claim that every call is devirtualized.

`ByteNormalize.disjointUnder`, `distanceUnder`, `advanceUnder` and modular
separation retain their original raw-query paths. Heap-read resolution also
remains unchanged. Consequently this work does not eliminate every list scan.

## Screened alternatives and diagnostic evidence

The following source/unrestricted observations preceded the repeated matrix.
Each is a single uninstrumented fresh process. They selected candidates, and
should not be substituted for the repeated final comparison.

| Stage | Measured local revision | Wall s | User CPU s |
| --- | --- | ---: | ---: |
| baseline | `112d7cb5` | 59.549614 | 57.181764 |
| range | `54c7090b` | 58.540381 | 56.467375 |
| query | `2553d701` | 53.802995 | 51.495209 |
| header | `73922420` | 56.972873 | 54.142550 |
| lists | `76a393f0` | 53.986435 | 51.175472 |
| heap | `6f0725ad` | 50.410824 | 48.455927 |

All six screen outputs have the same 330,954-byte stdout SHA256. Full source
manifests, binary hashes and sample data are in
[screening.json](benchmarks/swarm-20261210/screening.json).

The parameterized-edge header cache had a complete-input equality proof and
preserved refusal results, but the observed wall time was worse than the
preceding guard candidate. It is not retained. The shared-list-tail equality
candidate used the pinned standard `withPtrEqDecEq` with exact Boolean equality
proofs and passed a coherent strict native build, but showed no clear end-to-end
gain. It is also not retained. These are screening decisions, not proofs that
the techniques can never help. Their exact patches are preserved as
[header cache](benchmarks/swarm-20261210/rejected-header-cache.patch) and
[shared list tails](benchmarks/swarm-20261210/rejected-shared-list.patch).
Each patch applies to local/public tree `4ad1caa1c09322d61b93035fcc492be3d3e5550a`
(the guard-query checkpoint), with the shared-list patch including its helper.

A separate 100 Hz native stack sampler on the original binary collected 6,246
samples. This run overlapped compilation and is **diagnostic only**, never a
wall-time sample. Its [inclusive, overlapping summary](benchmarks/swarm-20261210/baseline-native-profile.txt)
identified transfers, guard queries, state/list equality and heap erasure.
The `sameStateFields` frame occurred in 647 samples (10.36%); list equality
occurred in 840 (13.45%); `Heap.eraseUnder` occurred in 557 (8.92%). These shares
overlap and must not be added. Existing-index reuse was chosen after inspecting
the actual callers. A profile of the final candidate would be needed to assign
its remaining cost shares; no such shares are inferred from the old profile.

## Required integration gates

The final coherent Lake builds and axiom audit used the repository's unchanged
`autoImplicit=false` and `warningAsError=true` settings. No dependency revision, toolchain, axiom policy,
reference semantics, candidate cap, budget, CI workflow or original test changed.
The code diff is seven Lean files, 400 insertions and 53 deletions. New tests
that merely duplicate the all-input equivalence theorems were not added.
The [source-scope record](benchmarks/swarm-20261210/source-scope.json) compares
the frozen binaries' complete tracked-input manifests and confirms original
tests, workflow files, toolchain, manifests and repository instructions are unchanged.

An actual [axiom audit](benchmarks/swarm-20261210/axiom-audit.log) of five public
contracts (two new RangeFlow contracts, the preserved guard-query contract and
two new heap contracts) and four private production integration contracts completed
successfully with strict options. The two RangeFlow equalities use
`propext` and `Quot.sound`; the guard, heap and integration contracts use only
`propext`, `Classical.choice` and `Quot.sound`. The exact
[audit source](benchmarks/swarm-20261210/axiom-audit.lean.txt) is retained.

| Original command | Outcome | Elapsed s (not a benchmark) | Evidence |
| --- | --- | ---: | --- |
| `lake build` | passed | 154.730 | [log](benchmarks/swarm-20261210/lake-build.log) |
| `lake test` | passed | 287.574 | [log](benchmarks/swarm-20261210/lake-test.log) |
| `lake build router_region_checks` | passed | 6.066 | [log](benchmarks/swarm-20261210/router-build.log) |
| `.lake/build/bin/router_region_checks` | passed | 80.948 | [log](benchmarks/swarm-20261210/router-evm64.log) |
| `.lake/build/bin/router_region_checks unrestricted` | passed | 49.169 | [log](benchmarks/swarm-20261210/router-unrestricted.log) |
| `npm test` | one non-browser test passed; browser integration blocked before page assertions: Chromium unavailable | 0.664 | [log](benchmarks/swarm-20261210/browser.log) |

`lake build` completed 886 tasks. The separate coherent `lake build decompile`
completed 773 tasks before its binary was frozen. The test driver includes the
existing soundness/execution, corpus, reading, memory and native CLI checks.
The unchanged Router region gate checks both profiles, coupled-plan closure,
the required read/region identities, and concrete `getAmountsOut` / `getAmountsIn`
executions with expected arrays `[10,18,30,46]` and `[3,4,6,10]`.

The browser package installed at its existing lockfile. `/usr/bin/chromium`
is a wrapper whose `/usr/lib/chromium/chromium` target is absent. The original
`npx --no-install playwright-core install --only-shell chromium` download from
`cdn.playwright.dev` returned HTTP 403 in its built-in retries. The unchanged
`npm test` result above records one passing non-browser test and the executable
block in the browser integration test; no page assertions ran.
The original 60-second test timeout was not changed. Browser behavior on this
candidate is therefore unverified, and this is not a passing browser gate.

### Independent acceptance of the immutable final commit

The approved base is `e2417c1ca8b8e23a2db3a2c1cf676533c5259060` in an independently
prepared detached checkout. The remaining approved revisions are IR
`4a7d17c10486915f75962387745d190f0db76bca`, EVM
`2f8714d6ba960a3de67720019b54513f5bc1a2e3`, batteries
`4488d40d070b9700d4d5a6aa342f0d40c31b2a2d`, and Lean `v4.33.0`.

This report is committed before executing the base-owned verifier for the exact final
code-and-documentation SHA. The verifier and negative-test outcomes for that
immutable SHA are recorded afterward in
[PR #41](https://github.com/evm-abstract-lab/lean-evm-decompiler/pull/41) and
[Issue #44](https://github.com/evm-abstract-lab/lean-evm-decompiler/issues/44).
No later source or documentation commit is appended without repeating that
exact-SHA gate. Local builds and this document do not substitute for acceptance.

The base gate checks the actual public stored HIR and execution correspondence.
It is not a proof that the displayed high-level reading has an independent
sound semantics. The computation-equivalence theorems in this round preserve
the previous reading behavior; they do not strengthen that separate language
soundness boundary or guarantee recovery of every memory operation.

## Reproduction

Build the original and candidate revisions separately with the fixed toolchain,
then freeze each native `decompile` binary. Run the existing benchmark script:

```sh
python3 Tests/bench_memory_reading.py \
  --baseline /absolute/path/decompile-baseline \
  --candidate /absolute/path/decompile-candidate \
  --baseline-revision 112d7cb56efd1ea183582cbc562b6ad6a401d80d \
  --candidate-revision ea9e2832d28fc6d56f5124989086405c8a2d9220 \
  --fixtures Tests/Fixtures/router02.hex \
  --views source structured --profiles unrestricted evm64 --rounds 2 \
  --save-outputs /absolute/path/outputs --output /absolute/path/matrix.json
```

The raw measurement labels use the local identical-tree commit and frozen
binary paths actually executed. Baseline binary SHA256:
`b33bcabebca220bf29eab9834fd8ac45de82d608dc8338d237083976fe445035`.
Candidate binary SHA256:
`7afb7f22c04d8376e9124b393d5d705183c93ea93261021d5c58ac671c6ba1fa`.
The pinned toolchain archive checksum and host details are in
[environment.json](benchmarks/swarm-20261210/environment.json).

Future structural reuse work still needs a complete dependency/certificate
contract across cooperative refinements and rejected candidates. Budget cuts,
reduced precision, cached fixture text and an unproved queue-empty claim would
not satisfy the current target. The rejected experiments above should inform
that work without being reintroduced solely because their local function is
cheaper in isolation.
