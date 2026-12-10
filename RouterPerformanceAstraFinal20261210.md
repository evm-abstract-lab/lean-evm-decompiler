# Issue #44 — final Astra swarm candidate and verification

This report accompanies [PR #45](https://github.com/evm-abstract-lab/lean-evm-decompiler/pull/45) and the public coordination in [Issue #44](https://github.com/evm-abstract-lab/lean-evm-decompiler/issues/44). The production PR head is frozen at **`70f0ee403da5604eb12fb642a3d53eff2d5c4c24`**, tree `cf5fdbcbf9ff8d0ee597e638b60d5128c14c8c1a`. This evidence branch adds reports without moving that independently accepted PR head.

## Outcome

**The four-configuration repeated fresh-process target below 10 seconds was not reached.** The selected code improves median wall time by **22.0%–28.1%** relative to the current warm production baseline, with complete output equality in every configuration. The fastest median is **36.006624 seconds**. The original Router browser readiness gate still fails at 30 seconds, so PR #45 remains a draft and Issue #44 is not closed.

Unrestricted's concurrent path increases median peak RSS by about **43%**. The sequential evm64 combination lowers it by about **10%**. This is a measured tradeoff, not an across-the-board resource improvement. Required native builds, full local tests, physical Router checks and independent exact-commit semantic/rejection acceptance passed; the browser/performance failures remain explicit below.

The requested four `gpt-6.2-astra` agents used `max` reasoning: `flow_indexes`, `refinement_reuse`, `native_costs`, and `independent_review`. They exchanged actual source, proof, generated-C, diagnostic and measurement results. The platform permits four active agents including the coordinator, so the fourth review agent started after an implementation handoff. All four participated; the count does not mean four agents were simultaneously active beside the coordinator.

## Exactly what was changed

### 1. Share the immutable normalization context

`ByteCanonical.RangeCache.Prepared` binds the original ordered fact list to its expanded scalar facts. For positive fuel, `canonicalizeWithFuel` prepares this context and the transported range list once, outside the fixed-point callback. Each conditional arm still builds its original arm-specific assumptions; zero fuel returns before preparation.

`Prepared.value_eq` proves the entire transformed value equal for every constructor and arbitrary facts. `canonicalizeWithFuel_eq` proves the complete original iterator result, including stability and charged steps, for every resolver, budget and input. This code was initially published in `a77bb8bb276ee277bb8c211ef23830194ffd06fa` and remains in the final candidate.

### 2. Reuse the previous actual complete byte request

The latest PR #41 byte rule has **two** inputs: a range table and the previous plan's optional candidate declaration. A table-only cache from an older cold driver would not establish equality for that actual warm driver. The new request key contains both the entire table and every field of `Option CandidateHint`: modes, fallback, both ordered catalogs, phase, selected slots and selected cells.

`CooperativeRange.structuralDecEq` checks the complete map representation, including size and ordered buckets. Pointer equality is only a proved fast path. A hash, changed-site count, subset of keys or pointwise lookup claim is not used as a substitute for equality. Different representations can conservatively miss even when their lookups happen to agree.

The cache is populated by real byte tickets and retains one certified result, including a limited/refused result or a result whose write was suppressed. Non-byte tickets carry it forward. Replay uses the actual ticket snapshot and reproduces both read receipts, the original self-dependencies, write suppression, completion status and full delta. Candidate-hint construction occurs once per byte dispatch; the dedicated answered query does not build the hint a second time.

On the original warm Router evm64 driver, native instrumentation observed tickets 7 and 10 with the same version-6 range table, all 4,932 rows, and the same complete hint. Ticket 10 therefore avoided a real whole byte solve. Its complete 308,295-byte stdout matches the independently frozen warm baseline. See [the actual-request trace](benchmarks/astra-swarm-20261210/final/warm-range-hint-trace.txt) and [its reproducible diagnostic patch](benchmarks/astra-swarm-20261210/final/actual-warm-diagnostic.patch).

### 3. Forecast one complete future request after an actual checkpoint

For eligible unrestricted analysis, the scheduler first executes four real ticks. It then uses the actual current range/byte state to predict one possible later range table. The heuristic examines generic adjacent physical ADD/MLOAD sites and already recorded address expressions; it contains no Router address, fixture check, hardcoded program counter or precomputed result.

A predicted interval is **never published as an analysis fact**. Even a poor prediction only schedules an extra pure computation. The original scheduler continues, and retrieves that task's result only when the original rule asks for the exact complete range table and exact full optional hint. A witness lookup cheaply rejects many misses before the complete comparison. Any miss invokes the original analyzer with the actual arguments.

The `Future.resolve_eq` theorem proves the callback equal to that original analyzer for arbitrary requests. The generalized prefix/continuation theorem proves the complete original `SolveResult` for arbitrary states, caches and budgets, including early closure, remaining work and exhaustion. The original initialization, logical fuel, report and open-result fallback `analyzeBytes {} none` remain connected to the public implementation. The same actual-request cache crosses the checkpoint by an erased equality proof; generated C carries the existing pointer rather than reconstructing it.

Native unrestricted Router instrumentation observed a complete range-plus-hint forecast hit and exactly the same 332,870-byte stdout as the latest warm baseline. See [the forecast trace](benchmarks/astra-swarm-20261210/final/warm-forecast-trace.txt). This establishes a real hit, separately from the uninstrumented timing measurements.

Evm64, short budgets and the ordinary zero-worker batch path use the sequential certified cache. The batch worker now states its existing evm64 choice explicitly. This avoids paying for an unconsumed speculative solve in that route. Other unrestricted inputs can still miss the forecast and pay extra CPU/memory; broad-corpus performance is not established by Router measurements.

### 4. Materialize the three current snapshot cells

The original snapshot publisher retains its previous lookup through a closure. After a real nonempty publication, the new code reads the current range, byte and layout **complete cells** and constructs a lookup closure over just those three cells. Presence, value tags, versions, generation and next-version state are preserved. Function extensionality over the three domain constructors proves equality of the entire snapshot, not only equality of one current value.

Independent generated-C inspection confirms that the new lookup captures only those materialized cells and does not capture the old lookup. This removes that particular retention chain. A cell's FlowPlan, live candidates and the forecast task can still retain substantial data; the source change is not a proof of a global RSS bound. The final measured memory results below determine its net effect in the selected composition.

## Native measurement boundary

The comparison baseline is public **`eb33f5a099f8b61a55e27ced3afa16bd791f1652`**, whose production code is identical to PR #41 `ef5405a3`; the latter changes only three regression/test files. PR #41 subsequently advanced to `f2f300d339c1393dff3e91b474e9aae2a96ff559` with reports and benchmark evidence only; its production code remains identical to this measured baseline. The baseline is deliberately distinct from old `7b0dc24`, old PR #38 and the earlier `112d7cb5` coordinator baseline.

The original baseline build tree `ac4e54b4cfdb6ba34ba6e3c16ff0089ff57cf903` maps to that public commit. The exact source/binary mapping is retained in [baseline provenance](benchmarks/astra-swarm-20261210/final/baseline-provenance.json) and [the public commit map](benchmarks/astra-swarm-20261210/final/baseline-public-commit-map.json). The final native code was built coherently from local `4255278`, whose entire tree equals public `70f0ee4`; [candidate provenance](benchmarks/astra-swarm-20261210/final/candidate-provenance.json) records both executable digests and fixed input hashes.

This machine reports AMD EPYC 9V74, nine logical CPUs, Linux 6.18.64/glibc 2.41 and Lean 4.33.0. Absolute times from the old Intel-host issue records are not used in same-host speedup ratios. The unchanged `Tests/bench_memory_reading.py` runs two repetitions per version/configuration in AB/BA order. The final report uses sixteen complete native samples. The first long session stopped unexpectedly after thirteen completed samples, with no captured error and no remaining process. Its three complete four-sample configurations are retained; its one unpaired structured/evm64 baseline is excluded from comparisons. That entire four-sample configuration was repeated in a second exclusive window using the same unchanged sampler. The incomplete original JSON, interruption receipt and complete replacement case are preserved separately; the final summary does not relabel the interrupted sampler run as successful. The common exclusive lock excludes all known compile, proof, test and diagnostic jobs. Each sampler's timer begins after lock acquisition and excludes queue/build time.

Here, “warm” means proposal reuse **inside one analysis invocation**. Every measurement starts a new process. No whole-contract result, printed output or process-persistent result is reused across samples. Exact output equality is an observed property of these selected transformations, not a new restriction on future output-improving work.

| Configuration | Baseline wall s | Candidate wall s | Wall reduction | Baseline user CPU s | Candidate user CPU s |
| --- | ---: | ---: | ---: | ---: | ---: |
| source / unrestricted | 47.099417 | 36.006624 | 23.6% | 44.662592 | 43.221910 |
| source / evm64 | 83.899569 | 65.152868 | 22.3% | 80.735064 | 61.604249 |
| structured / unrestricted | 64.089995 | 49.994863 | 22.0% | 61.401981 | 57.960993 |
| structured / evm64 | 99.762241 | 71.771645 | 28.1% | 96.598485 | 68.666465 |

| Configuration | Baseline peak RSS MiB | Candidate peak RSS MiB | Change |
| --- | ---: | ---: | ---: |
| source / unrestricted | 1080.47 | 1548.69 | +43.3% |
| source / evm64 | 1212.17 | 1085.75 | -10.4% |
| structured / unrestricted | 1080.43 | 1546.43 | +43.1% |
| structured / evm64 | 1213.66 | 1086.21 | -10.5% |

Each cell is the median of two fresh-process samples. These are descriptive paired observations, not statistical confidence intervals. All sixteen retained stdout files were compared byte-for-byte. Within each configuration the baseline, candidate and both repetitions agree; all printed memory-operation metrics also agree. The complete output sizes are 332,870 / 308,295 / 1,343,401 / 1,283,746 bytes in table order.

[Final selected-sample matrix](benchmarks/astra-swarm-20261210/final/final-matrix.json) · [Interrupted original](benchmarks/astra-swarm-20261210/final/matrix-initial-interrupted.json) · [Interruption receipt](benchmarks/astra-swarm-20261210/final/matrix-interruption.json) · [Complete repeated final case](benchmarks/astra-swarm-20261210/final/matrix-structured-evm64.json) · [Byte comparison index](benchmarks/astra-swarm-20261210/final/stdout-index.json) · [Complete unique stdout and raw diagnostic stacks](benchmarks/astra-swarm-20261210/final/raw-outputs-and-profile.zip)


## Required gates on the exact public code

| Gate | Result | Evidence |
| --- | --- | --- |
| Complete default `lake build` | Passed, 892 jobs | [Build log](benchmarks/astra-swarm-20261210/final/full-build.log) |
| Router integration executable build | Passed, 779 jobs | Same build log |
| Original complete `lake test` | Passed, exit 0 | [Runtime test log](benchmarks/astra-swarm-20261210/final/lake-test.log) |
| Original Router physical-memory checks, evm64 and unrestricted | Both passed, exit 0 | [Region log](benchmarks/astra-swarm-20261210/final/router-regions.log) |
| Independent approved-base acceptance, exact `70f0ee4` | Accepted after fresh build, kernel replay and trusted auditor | [Result](benchmarks/astra-swarm-20261210/final/gates/base-result.json) |
| Original proof-rejection suite | Two positive controls accepted; ten malformed proofs/claims rejected | [Complete log](benchmarks/astra-swarm-20261210/final/gates/base-and-rejections.log) |
| Original browser regression | **Failed** at Router's unchanged 30,000 ms readiness wait | [Browser result](benchmarks/astra-swarm-20261210/final/gates/browser-result.json) and [raw log](benchmarks/astra-swarm-20261210/final/gates/browser.log) |
| Four configurations, repeated fresh-process time below 10 seconds | **Not met; medians 36.01–71.77 s** | Final matrix above |

The Router physical gate runs actual `getAmountsOut` and `getAmountsIn` paths against EVM memory and checks each complete region entry. Both profiles returned `[10,18,30,46]` and `[3,4,6,10]`. Evm64's recovered core reads were exactly the checked indexed amount-region slices. Unrestricted passed its existing physical/return checks but did not claim those core reads were region-valued. These are distinct precision outcomes.

The independent verifier is the unchanged script owned by approved base `e2417c1ca8b8e23a2db3a2c1cf676533c5259060`. It extracted exact committed source into a new directory, resolved the original pinned dependencies through local Git object transport, compiled its trusted auditor before candidate source, built its fixed target in 218 jobs, executed `leanchecker --fresh`, and ran the standalone auditor. It accepted `all_modes`, `default_entry` and `actual_execution` with only `propext`, `Classical.choice` and `Quot.sound`. Candidate Lake commands or candidate build products were not used as substitutes. The original ten negative fixtures cover false premises, weaker observers, forged axioms, shadowing, wrong theorem/runtime/output statements, computed sidecars and suppressed auditing.

That acceptance concerns the actual public decompiler output's stored HIR and optimized executor full-state traces under the approved semantics. It does not certify every aspect of native compilation, CLI execution or high-level textual rendering. The separate all-input cache/normalization theorems, native output comparisons, physical checks and browser gate are retained for their respective boundaries.

The browser used Chromium 158.0.8127.0 and frozen final CLI/Web binaries whose hashes match the code manifest. WETH completed six full CLI comparisons. Router was requested at +10.398 s; the test failed at +40.550 s without reaching a complete Router browser/CLI comparison. The actual failing predicate required the listing visible, the correct address and the editor no longer busy. The outer 60-second deadline was not the failing gate. Original test source, launch settings and deadlines were unchanged. It ran once, and all test processes were confirmed stopped before timing began.

## Experiments rejected and remaining cost

The [earlier investigation](RouterPerformanceAstraSwarm20261210.md) and its original raw JSON preserve the address index, closure edge, input signature, guard cache, frame/join and extra normalization-index experiments. Their all-input proofs and coherent builds did not establish an end-to-end speedup, so they were not included.

A further fused guard-prefix candidate took 54.721843 seconds against 53.897599 seconds in the same source/unrestricted screen and was rejected. The first complete-table forecast took 39.238482 seconds against that 53.897599-second **old 7b baseline**, with unchanged stdout but RSS rising from 1,226,674,176 to 1,776,820,224 bytes. That is a single preliminary pair, not the final warm composition's result. The final design replaced its speculative seed/layout reconstruction with an actual four-tick checkpoint, added actual-query reuse and compacted snapshots. [Raw screen](benchmarks/astra-swarm-20261210/final/third-screen.json) and source patches are retained.

A diagnostic-only 100 Hz CPU stack sample of the final sequential source/evm64 route contains 6,024 usable samples. `ControlCache.analyzeWithProposal` appears in 4,739 (78.67%). The first two observed byte solves still contain cold candidate retries; the later observed solve uses warm proposal validation. The final plan's zero attempt counters describe its last publication and do not account for all earlier cold work.

Of 2,692 local-replay samples, 2,660 reach an actual core, validation or full block-instruction runner. This is substantial repeated block computation, including full publication materialization during closure. Another 337 samples identify the native call releasing a completed result/memo pair. These nested samples cannot be added as independent percentages, and this instrumented run alongside verification jobs does not estimate a quiet wall-time lower bound or prove a future speedup. The final uninstrumented matrix is the performance evidence.

The next missing capability is finer reuse across *changed* range/hint inputs. A sound dependency-based replay must cover all real lookups, including absence, guarded block state, outgoing states, publication payloads, merge/refusal behavior and closure checks. Skipping a candidate retry additionally needs a proof preserving ordered rejection, budgets, diagnostics and fallback. A small changed-PC count alone does not discharge those obligations. No such uncompleted theorem is used by this candidate.

[Detailed remaining-cost note](benchmarks/astra-swarm-20261210/final/remaining-bottleneck.md), [machine-readable counts](benchmarks/astra-swarm-20261210/final/remaining-bottleneck-counts.json), and [raw profile summary](benchmarks/astra-swarm-20261210/final/final-evm64-profile.txt) preserve the derivation and sampling limits.

## Status for other swarm participants

The PR head stays at the exact independently accepted `70f0ee4`. This separate evidence branch contains the measurement and audit results so writing the acceptance report does not silently move the accepted code revision. Main and the other coordinator's PR #41 branch were not modified, and no GitHub Actions workflow was added or restored.

The preserved failed performance/browser gates prevent an issue-closing claim. The shared issue comments identify public commits, complete key boundaries, actual native hits, rejected experiments and the remaining bottleneck. The complete evidence inventory is [archive-manifest.json](benchmarks/astra-swarm-20261210/final/archive-manifest.json).
