# Remaining byte-analysis cost on Router02

The final `70f0ee403da5604eb12fb642a3d53eff2d5c4c24` executable produced 6,024 usable CPU samples on Router02 in source order with evm64. Its SHA-256 is `5f64ab0fc8056d797d6794df4a7072222f1cd57010344982243bff3961330481`. `ControlCache.analyzeWithProposal` occurs in 4,739 samples (78.67%). On this sequential route, an exact match on the last range table and optional hint reuses the plan. Each miss starts a fresh transfer memo, even when the hint supplies a warm candidate. The candidate still requires a current baseline and graph solve. See `Cooperative.lean` lines 215–256 and 438–445, and `ByteFlow.lean` lines 4594–4620 and 4733–4738.

The native `analyzeWithProposal` frame has two sampled return addresses. `0xebbaa8` identifies the active solve and `0xebbb4b` the release of its result/memo pair after retaining its `FlowPlan`. They alternate in three observed calls.

| Observed analysis | Samples in `runWithProposal` | Of those, under `coldCandidates` | Of those, under `tryProposal` | Subsequent pair release |
| --- | ---: | ---: | ---: | ---: |
| First | 1,283 | 927 | 0 | 97 |
| Second | 1,724 | 1,223 | 0 | 125 |
| Third | 1,395 | 0 | 881 | 115 |

Four more cold-retry samples lack the outer frame. `coldCandidates` reruns the graph with current slot and cell declarations, removes rejected candidates, and retries within each phase allowance. The final plan’s zero cell/region attempt counters cover the last published result. Earlier calls account for the observed cold trials. Releasing the three result/memo pairs accounts for 337 samples (5.59%). See generated `ByteFlow.c` lines 137383–137392.

| Caller of `analyzePrepared` | Samples in graph analysis | Local replay via `runTransfer` | Local replay via `closeTransfer` |
| --- | ---: | ---: | ---: |
| Cold candidate search | 2,153 | 703 | 536 |
| Current warm proposal | 875 | 284 | 333 |
| Other graph analysis | 1,381 | 836 | 0 |
| Total | 4,409 | 1,823 | 869 |

The rows are disjoint. Both replay columns are disjoint subsets of graph analysis. Of 2,692 local-replay samples, 2,660 (98.81%) reach a core, validation or full block-instruction runner. `runTransfer` enters local replay after a group lookup misses. `closeTransfer` materializes deferred publications, with 857 of its 869 replay samples in the full runner. Worklist and final closure loops account for 2,885 and 1,158 disjoint samples. All 723 indexed heap-erasure samples occur inside replay. See `ByteFlow.lean` lines 3251–3276, 3463–3490, 3517–3528, 4145–4182, 4205–4238 and 4513–4572.

Publication compaction replaces the scheduler's historical lookup chain with a closure over the three current cells. Those cells may still retain their values, and the previous-answer entry retains its own input and result. Sampled release calls identify where the returned memo is dropped. Live heap size, object lifetimes, peak RSS, browser behavior and wall-clock effects require separate measurements. See `Cooperative.lean` lines 281–309.

A dependency-based reuse proof would have to cover every range lookup, including absence, alongside the actual guarded block state and view. For the current request it must preserve outgoing states, all required publications, refusal and merge results, and closure checks. Skipping a candidate retry would additionally require accounting for its ordered rejections, budgets, costs and later fallback. Reusing a plan merely because the changed table entries are few would leave these obligations open.

This single 100 Hz process-CPU profile ran alongside independent verification jobs. Function-family totals count a sample once per family. Stack capture reached its 96-frame limit in 173 samples. Exact invocation and cache-hit counts, per-ticket values and the other three modes require separate evidence. Machine-readable counts include the generated-loop and disassembly mappings in `remaining-bottleneck-counts.json`.
