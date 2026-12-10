# PR #41: sampled memory recovery and candidate revalidation

## Scope and selected implementation

This is the second stage of the resumed 2026-12-10 swarm. The user explicitly
permits refactoring and output changes, with fewer explicit memory operations
as a useful improvement. The first stage's byte-identical comparison is a
control, not a new requirement imposed on this stage. Its separate report is
[RouterPerformanceSwarm20261210.md](RouterPerformanceSwarm20261210.md).

The selected production source is GitHub commit
`eb33f5a099f8b61a55e27ced3afa16bd791f1652`, tree
`ac4e54b4cfdb6ba34ba6e3c16ff0089ff57cf903`. The measured local commit
`4fbd65c997b37dfe52f44288f7920e2b9f2e44b2` has the identical tree. Subsequent
regression, audit-tool and evidence commits do not change the CLI's production
source. The final immutable acceptance revision is recorded on the PR and
coordination Issue #44 after the evidence commit has been created.
The integrated test/code checkpoint is
`ef5405a3f781da403cd4a7710cb738ea1584042d`, tree
`9d3254ba853091bf12f30e3b8988e1979ea0c6bb`. The
[commit map](benchmarks/swarm-20261210-recovery/commit-map.json) records the
local/public tree identity for each separately reviewable change.

This work is general: production code has no Router/WETH fixture selector or
program-counter special case. It addresses reuse of a real 32-byte observation
across subsequent ordinary stores and repeated validation of optional
region/cell declarations. It does not resolve every memory operation or attain
the sub-10-second goal. The PR remains draft.

## Recovering previously sampled words after stores

Previously, an ordinary write whose address might alias a known word could
discard that word's byte description. If an actual earlier MLOAD had already
sampled the word, its old bytes were nevertheless available as a value. The
new `BytePreservedRegions.writeObserved` represents the current bytes by applying
the real later write to that saved observation. This can explain a subsequent
MLOAD even when the write's overlap cannot be statically decided.

The operation first computes the complete existing `write` result. That ordered
result remains a prefix. Only spare capacity under the existing 48-segment
limit may receive additional segments. A candidate must be a known 32-byte
literal-address segment whose value refers to a live sampled word, possibly
through prior patches. `ByteRegionPatch.update` constructs the actual byte
overlay and retains the existing 128-`Value.nodes` bound. That bound does not
count every embedded expression node and is not a promise about text size.
The original sample's historical address need not separately equal the segment
start: the segment's `Holds` premise supplies the required byte relation.

Only the full and core ordinary MSTORE/MSTORE8 paths use this adapter. They pass
the live `s.reads`, the prior heap, the already updated heap, and the actual saved
write operands. Existing source-frame retirement traverses sample and patch
references, including positions and written values. CALL, copying and returndata
policies retain their previous implementations. A first physical MLOAD remains
the producer of the saved value; this is not an arbitrary initial-memory guess.

### All-input contracts and their assumptions

`writeObserved_prefix` proves the old bounded write segments are an ordered
prefix for every input. `writeObserved_length` proves the result has at most
48 segments. `writeObserved_mem` relates each returned segment to the old result
or an actual `ByteRegionPatch.update` of an old segment; membership alone is
not semantic validity.

`writeObserved_sound` proves the complete returned heap satisfies `Heap.Holds`
for the concrete post-write memory. Its premises are that the prior heap holds,
the write point evaluates to the concrete address, the data value evaluates
to the concrete byte sequence, that sequence has the actual written bytes,
and the supplied updated heap holds for the same `writeBytes` memory. It covers
partial overlap and aliasing under those premises. The production application
still depends on actual capture lifetimes and valid incoming facts. The local
ordered-prefix result is not a theorem that the entire cooperative fixed point
can never lose precision.

## Revalidating a previous candidate subset

A complete, closed prior plan can supply an optional declaration proposal.
The proposal contains declarations, not an old heap, old facts or an accepted
FlowPlan. The current ordered catalogs and control mode must match. Selection
preserves current catalog order and requires a nonempty strict subset, so an
accepted selection equal to both entire catalogs does not trigger a redundant
extra attempt. Previous/current catalog equality is itself required for a hint
to proceed; the strictness check concerns the selected declarations.

The current analysis still performs baseline discovery. At most one proposed
subset is then run through the actual current `analyzeCore`, with current
refinements and baseline entry depths, and all original closure, physical-edge
and publication validation. The extra attempt has a separate `proposalAttempt`
diagnostic with its phase, cost and result. A successful current validation can
return a different valid subset from the historical cold search.

If the proposal fails, the implementation restores the exact pre-probe transfer
memo and executes the whole original cold continuation. Both original
eight-attempt phases retain their full quotas; the extra proposal consumes
neither quota. This explicitly adds at most one separate trial. It does not
claim an unchanged worst-case total cost, and an unsuccessful proposal can
make other inputs slower.

### Cold equivalence and successful-proposal provenance

`ControlCache.historicalCold` retains the original complete cold driver body.
`ControlCache.runWithProposal_none_eq_historical` proves equality of the entire
state computation for arbitrary input and initial memo, and
`ControlCache.analyze_eq_historical` connects the actual cold API to that driver.
The proof includes all returned fields and the outgoing memo.

`CandidateHint.select?_sublist` establishes the current ordered-sublist property.
`tryProposal_rejected` gives the exact cold result and memo after a failed fresh
trial, apart from the explicit proposal diagnostic. `tryProposal_accepted` and
`tryCurrentProposal_origin` identify a successful result with the actual current
core computation and its outgoing memo, plus the documented publication fields.
The cooperative prepared/fresh equivalence theorems compare control preparation
within each schedule; they do not equate successful warm precision with cold
precision. An unchanged `sameBytes` may retain older diagnostic metadata when
semantic fields agree, so the final plan's diagnostic is not a count of every
trial across the full cooperative run.

## Observed recovery and readability tradeoffs

The source/unrestricted reading changes from 157 to 143 raw MLOAD occurrences.
The fourteen actual MLOAD program counters are 3316, 4875, 7091, 7403, 8072,
8398, 9106, 11602, 13137, 13566, 13757, 13934, 14685 and 18762. Their variable
bindings remain and decode defined byte expressions. There are no new raw
MLOAD sites in that comparison. The 258 stores, 38 copies, 23 raw call inputs,
four raw returns, 22 raw reverts and two raw hashes remain at the same counts.

The new reading is not uniformly shorter: source/unrestricted grows from
330,954 to 332,870 bytes (+0.58%) and 6,539 to 6,789 lines (+3.82%), with the
same longest line of 886 characters. Some single-line reads become substantial
conditional overlay expressions. In particular, the printed replacements at
7091 and 13137 each use 47 lines; at 13566, 34 lines; and at 13757, 25 lines.
Some existing windows become shorter. Fewer raw memory operations therefore
does not establish that every local fragment is easier to read.

The offline `Tests/compare_read_recovery.py` checks actual PUSH-aware instruction
boundaries, printed occurrence counts separately from distinct physical PCs,
bindings, uses, local branch assignment, exact diff hunks and expression growth.
It does not prove cross-CFG dominance, path feasibility, gas equivalence or a
standalone semantics for every rendered construct. The source/unrestricted
audit found 20 new local `if` nodes with no undefined temporary use, 27 byte
captures backed by physical MSTORE instructions, and 15 saved-word producers
backed by physical MLOAD instructions. Those are audit observations in addition
to the implementation's proofs, not replacements for their premises.

### The retained selector capture

At physical store 4857, the new retention makes an already refined selector
operand visible. Independent typed probes compared the stage-one, observed-only
and combined versions: the physical operands, predecessor range and selector
refinement are identical. The new retained capture remains the actual SSA word
reference; it does not substitute a new literal into the saved-write identity.
The corresponding 4875 read uses the saved 4857/4864 overlays. This resolves the
specific provenance question without claiming every indirect-jump alternative
is impossible or every rendered scalar alias has an independently proved
high-level semantics.

## Candidate selection and measurement rules

A quiet exclusive-lock ablation ran the observed-only and combined binaries in
fresh processes, with no other participating swarm compilation or diagnostics.
Observed-only took 55.996393899 s wall / 53.437169 s user CPU; combined took
46.360257271 s / 44.016223 s. Peak RSS was 1,226,182,656 and 1,128,599,552 bytes.
Both complete outputs have SHA256
`a69e92e8a83d4d4d171c66b0e7bd7d02c7e34f84faac9dff6d4210f88448919d`.
This one pair supports retaining the refactor; it does not establish a
statistical confidence interval or universal speedup. An earlier observed-only
run overlapped compilation and is explicitly excluded from timing conclusions.

The shared lock can queue behind another independent AI swarm. Queue events
and actual process timers are recorded separately. An early interpretation of
the combined screen's outer wait as a slowdown was corrected publicly; the
screen's measured process time was 46.237147 s. No queue or compilation time is
included in the benchmark values.

## Final repeated four-configuration matrix

These are fresh end-to-end measurements on the same AMD EPYC 9V74 host,
comparing the starting PR head `112d7cb5` with the selected combined production
tree `eb33f5a0`. Each case uses two processes per version, in AB/BA order.
All participating swarm heavy work used the common lock; this matrix held
the exclusive lock for the complete window. There is no warm-up, output cache,
fixture shortcut, reduced analysis budget or altered rendering flag.
`LEAN_NUM_THREADS` was unset for both binaries. Queue time is excluded.
The [complete raw samples](benchmarks/swarm-20261210-recovery/matrix.json)
include commands, binary/fixture hashes, wall/CPU/RSS and visible metrics.
The [lock event record](benchmarks/swarm-20261210-recovery/matrix-window.json)
separates waiting from actual execution.

| View / profile | Baseline median wall s | Candidate median wall s | Reduction | User CPU s, baseline / candidate | Peak RSS MiB, baseline / candidate |
| --- | ---: | ---: | ---: | ---: | ---: |
| source / unrestricted | 63.312606 | 49.662684 | 21.56% | 60.467730 / 47.069975 | 1157.830 / 1078.383 |
| source / evm64 | 97.167041 | 79.214643 | 18.48% | 93.951091 / 76.077998 | 1257.512 / 1211.697 |
| structured / unrestricted | 74.530946 | 60.321847 | 19.06% | 71.711561 / 57.731042 | 1157.584 / 1078.021 |
| structured / evm64 | 114.617210 | 96.735705 | 15.60% | 111.381457 / 93.583987 | 1257.465 / 1212.174 |

With two observations, the median is their mean. This small sample does not
establish a confidence interval, rule out host noise or imply universal speedup.
Do not combine these values with the older Intel-host measurements. The
four-configuration sub-10-second target remains unachieved.

| View / profile | Raw MLOAD occurrences, before → after | Stores | Copies | Raw CALL inputs | Lines, before → after | Bytes, before → after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| source / unrestricted | 157 → 143 | 258 → 258 | 38 → 38 | 23 → 23 | 6,539 → 6,789 | 330,954 → 332,870 |
| source / evm64 | 131 → 119 | 258 → 258 | 38 → 38 | 21 → 21 | 6,264 → 6,424 | 309,412 → 308,295 |
| structured / unrestricted | 1,320 → 1,302 | 2,187 → 2,187 | 203 → 203 | 81 → 81 | 19,481 → 19,460 | 1,377,188 → 1,343,401 |
| structured / evm64 | 1,235 → 1,219 | 2,187 → 2,187 | 203 → 203 | 79 → 79 | 18,970 → 18,843 | 1,322,516 → 1,283,746 |

Counts above are printed occurrences. Structured output duplicates physical
instructions; the per-site audits distinguish those repetitions from distinct
instruction PCs. Complete output hashes are stable within each version/case,
but equality between versions is intentionally not required.

| View / profile | Version | Complete stdout SHA256 |
| --- | --- | --- |
| source / unrestricted | baseline | `d595218bdf3c54eb51f59ce303d42c0977199dbffb6c7d488be807c98b751c99` |
| source / unrestricted | candidate | `a69e92e8a83d4d4d171c66b0e7bd7d02c7e34f84faac9dff6d4210f88448919d` |
| source / evm64 | baseline | `c11ee8ba404555cc75121c9359f00dc0d576abcd9a2dba58fe8522f44b00fc65` |
| source / evm64 | candidate | `cb5a0350501c0fefb063db925d2b8432cebbf6082ffdae95cce04a8f9bce9109` |
| structured / unrestricted | baseline | `daa2230a5c199fb7281c43275aa551a01acfef3af908919d2f7b145467ba8306` |
| structured / unrestricted | candidate | `5d84163478d6e796e0a3275cbade3c24a8addf30b1684576030ae205d74bd91b` |
| structured / evm64 | baseline | `42a6ee5c78351900b5ca48cab109a552246606a079b4ec38dd3aaccd43fe851b` |
| structured / evm64 | candidate | `6f8d105969cd012183977faf5b172babf4c1bd2ecd247b5be8af62667ea60062` |

## Required integration gates

The final code/test checkpoint is public `ef5405a3`, identical in source tree
to local `b2eaeb2`. The later evidence commit changes no CLI production inputs;
[the source-scope check](benchmarks/swarm-20261210-recovery/source-scope.json)
connects the coherent tested CLI to the frozen measured binary. Gate durations
below are development durations, not performance samples.

| Original command | Result | Elapsed s | Evidence |
| --- | --- | ---: | --- |
| `lake build` | passed | 29.918 | [log](benchmarks/swarm-20261210-recovery/selected-lake-build.log) |
| `lake test` | passed | 293.387 | [log](benchmarks/swarm-20261210-recovery/selected-lake-test.log) |
| `lake build router_region_checks` | passed | 5.468 | [log](benchmarks/swarm-20261210-recovery/selected-router-build.log) |
| `.lake/build/bin/router_region_checks` | passed | 78.282 | [log](benchmarks/swarm-20261210-recovery/selected-router-evm64.log) |
| `.lake/build/bin/router_region_checks unrestricted` | passed | 45.523 | [log](benchmarks/swarm-20261210-recovery/selected-router-unrestricted.log) |
| `npm test` | one non-browser test passed; browser blocked at launch before page assertions | 1.050 | [log](benchmarks/swarm-20261210-recovery/selected-browser.log) |
| `CHROMIUM_PATH=/tmp/issue44-astra-browser/chromium npm test` | browser launched; preceding WETH checks passed; Router listing exceeded the original 30-second wait | 42.749 | [log](benchmarks/swarm-20261210-recovery/browser-recheck.log) |

Both Router profiles preserve the actual region/element obligations and
physical-memory checks for `getAmountsOut` / `getAmountsIn`, with returned
arrays `[10,18,30,46]` and `[3,4,6,10]`. The evm64 plan publishes 225 loads,
174 consumers, six region phis and ten cell invariants.

### Actual browser rerun and remaining failure

After the initial missing-executable failure, another swarm supplied Chromium
from the standard `@sparticuz/chromium@158.0.1` package. The coordinator verified
the shared binary's SHA256
`78af8b346e62fd075f14f898754c867a217302095cac0efb5560f9307aff3121` and actual
version `Chromium 158.0.8127.0`. The unchanged test was rerun under its documented
`CHROMIUM_PATH` override in an exclusive quiet window. Package pins, browser
launch arguments, assertions, the 30-second wait and 60-second test deadline
were unchanged. [Provenance, command and events](benchmarks/swarm-20261210-recovery/browser-recheck.json)
and the full log preserve the actual result.

WETH unrestricted structured/source/SSA complete CLI comparisons and folding,
empty-address recovery, bounded structured/source comparisons, and backward /
forward history navigation passed. At about 12.045 seconds the test requested
Router. Its original `page.waitForFunction` waiting for the Router address,
visible listing and non-busy editor timed out after 30 seconds. The test exited
1 after 42.749 seconds. Cleanup aborted the outstanding expected Router CLI;
the log's corresponding CLI failure is not a separately observed analysis crash.
Later Router/page assertions and eventual successful rendering were not observed.
The native timing results are consistent with a substantial performance limit,
but this timeout alone does not isolate every cause in the server/UI path.
The browser gate therefore remains **failed**, with an actual measured timeout
replacing the earlier environment-only blocker. The PR remains draft.

The first integrated test attempt and its history-only failure are retained
in [initial-gates.json](benchmarks/swarm-20261210-recovery/initial-gates.json)
and [initial-lake-test.log](benchmarks/swarm-20261210-recovery/initial-lake-test.log).
The final complete test run includes the strengthened actual invariant and
physical-byte assertions; the earlier failure has not been erased.

Independent base-owned acceptance and proof-rejection checks run against the
exact immutable final GitHub evidence commit. Their actual result and exact
revision are posted in PR #41 and Issue #44 after this report is frozen;
the source/audit evidence here does not predeclare that outcome.

## Four-view instruction and binding audit

The saved output audits use the original fixture's actual instruction boundaries.
The physical recovered-PC set agrees between the two views of each profile:
fourteen PCs for unrestricted, and twelve for evm64 (9106 and 14685 were already
recovered by the evm64 baseline). Structured printing repeats 3316 and 4875 twice
and 18762 three times, accounting for its larger occurrence reductions.

| View / profile | Removed printed MLOAD occurrences | Distinct recovered physical PCs | Audit |
| --- | ---: | ---: | --- |
| source / unrestricted | 14 | 14 | [JSON](benchmarks/swarm-20261210-recovery/recovery-audit-source-unrestricted.json) |
| source / evm64 | 12 | 12 | [JSON](benchmarks/swarm-20261210-recovery/recovery-audit-source-evm64.json) |
| structured / unrestricted | 18 | 14 | [JSON](benchmarks/swarm-20261210-recovery/recovery-audit-structured-unrestricted.json) |
| structured / evm64 | 16 | 12 | [JSON](benchmarks/swarm-20261210-recovery/recovery-audit-structured-evm64.json) |

Across these sixty displayed replacement occurrences, every original binding
remains as `vPC = decode32(bytePartPC_0)` with scalar uses. There are no new raw
MLOAD sites, vanished unbound reads or unidentified raw-read PCs. The four
replacement layouts contain 20/18/24/22 local `if` nodes respectively, with zero
unassigned local temporaries or missing capture/scalar definitions. These are
finite lexical/local-assignment observations, not all-path dominance proofs.
Unrestricted replacements use 27 capture definitions and 15 sampled-word
producers; evm64 uses 25 and 13. Their physical writer/read opcodes match.

All four comparisons preserve every printed MSTORE address in order and every
complete COPY expression in order. Store right-hand-side rewrites occur eight
times per source view and five times per structured view. The counts of MSTORE,
MSTORE8, copies, physical memory windows and raw CALL/RETURN/REVERT/HASH operations
are unchanged. All four maximum line lengths remain 886. Individual expressions
can still grow: for example, evm64 source's remaining `patch_window` expressions
have a 95th-percentile byte length of 147 versus 111, even though their count
falls from 230 to 167. No claim that every expression or source region became
shorter follows from the aggregate reduction.


## Regression coverage and formal boundary

`Regression.ByteObservedWord` now checks the actual recovered overlay identity
instead of requiring an uncertain-alias read to remain absent. Its native
coverage includes 70 straight-line read cases, MSTORE8 low-byte truncation of
0x107, and same-PC reentry with changing sampled words and write captures.
Concrete physical-memory and returned-EVM-result checks remain in place.

`Regression.ByteCellInvariant` originally required a particular rejection
history. A successful subset proposal can omit the bad declaration from its
trial. The strengthened regression identifies the actual initial-pointer
expression from the surviving interval, demands the matching exact candidate
in the current catalog, excludes it from published invariants, and explicitly
checks that the historical cold analysis rejects it on the same final ranges.
The CALL-alias case similarly checks catalog presence, no published header
cell and actual cold rejection. The existing 18 allocator executions, six
CALL-alias executions and original nine-loop/eight-attempt fallback are retained.

Public full-trace acceptance concerns the actual stored HIR and actual optimized
executor, under the unchanged approved base, IR, EVM and Lean pins and axiom
policy. It does not by itself certify the native CLI, source renderer or a
standalone high-level text language. Those remain separate integration and
language-design boundaries. The fixed acceptance target's static import graph
reaches `Memory.RangeFlow`, but not `Memory.ByteFlow`,
`Memory.BytePreservedRegionsFacts`, `Reading.Cooperative` or the renderer.
Consequently base acceptance is not direct theorem coverage of the new reading
path; the separate fifteen-contract audit, `Heap.Holds` premises and actual
CLI/physical-memory checks must be assessed on their own stated scopes.
The [static import-scope record](benchmarks/swarm-20261210-recovery/acceptance-import-scope.json)
and its [reproducer](benchmarks/swarm-20261210-recovery/acceptance_import_scope.py)
record the exact Git blobs and the limits of that source-graph inspection.
No new axiom, `sorry`, reference-semantics change,
toolchain/dependency change, fixture shortcut or GitHub Actions workflow is part
of this work.

An independent strict audit inspected fifteen exact real theorem identities in
the coherent compiled implementation and traversed their axioms. Every theorem
uses a subset of the unchanged `propext`, `Classical.choice`, `Quot.sound` policy.
The [audit source](benchmarks/swarm-20261210-recovery/axiom-audit.lean.txt) rejects
missing identities, non-theorems and unapproved transitive axioms; its
[actual output](benchmarks/swarm-20261210-recovery/axiom-audit.log) records all
fifteen. This development audit complements, rather than replaces, the final
independently approved base-owned acceptance.
