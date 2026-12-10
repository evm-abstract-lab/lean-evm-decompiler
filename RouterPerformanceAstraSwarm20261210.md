# Issue #44 — Astra swarm implementation and evidence

This independent contribution is tracked in [PR #45](https://github.com/evm-abstract-lab/lean-evm-decompiler/pull/45).
Its collaborator identifier is `swarm44-astra-7b0d`. The requested four
`gpt-6.2-astra` agents used `max` reasoning. The platform permits four active
agents including the coordinator, so the fourth independent reviewer was
started after the first implementation handoff. All four named agents actually
participated: `refinement_reuse`, `flow_indexes`, `native_costs`, and
`independent_review`.

**The four-configuration repeated fresh-process target below 10 seconds has
not been reached.** No issue-closing claim is made by this report. In particular,
passing a proof or observing an unchanged output does not establish a speedup.

## Source and measurement boundary

The baseline for this contribution is the public object
`7b0dc24eb7c2810871adf35d708e273da9988835`, tree
`a4234657041b63d22642dfa08c0ebaf75a2016ab`. It includes the preceding swarm's
first-stage implementation. It is distinct from the earlier `112d7cb5` public
ref, the original PR #38 baseline, and the later recovery/warm-proposal work.
Those changes are not silently mixed into our candidate timings.

This host reports AMD EPYC 9V74, nine logical CPUs. The older issue body names
an Intel host; absolute observations from those two machines must not be used
as a same-host speedup ratio. Lean is `leanprover/lean4:v4.33.0`; approved base,
IR, EVM and Batteries revisions are unchanged. Full environment data is in
[environment.json](benchmarks/astra-swarm-20261210/environment.json).

Every timing uses the repository's unmodified
`Tests/bench_memory_reading.py` sampler, a frozen native binary and a new CLI
process. Wall and CPU time begin inside that sampler, after the common
exclusive lock has been acquired. Lock queue time and compilation time are
excluded. Known compilation and diagnostic jobs use the corresponding shared
lock, and stop during a timing window. Native stack sampling and instrumented
query traces are diagnostic evidence only.

## Retained normalization change

The first published implementation is
`a77bb8bb276ee277bb8c211ef23830194ffd06fa`, tree
`b58231bfc808c600a67f594472e8b4e4fd5ddc01`. The tree is identical to the local
frozen candidate `33452122a85ec05fdf91d9bfc5afb7a0d6c85260`.

`ByteCanonical.RangeCache.Prepared` binds one immutable ordered fact list to
its expanded scalar facts. The real `canonicalizeWithFuel` constructs that
context and the transported range list once for a positive-fuel normalization
attempt. Expressions and fixed-point rounds share them. Each `select` arm
still prepares the original arm-specific assumption. Fuel zero returns before
preparation.

`Prepared.value_eq` is equality of the actual complete transformed value for
arbitrary facts and every value constructor. `canonicalizeWithFuel_eq` is
equality of the entire original iterator result for every resolver, fuel and
input, including the candidate, stability flag and charged step count. The
existing conditional semantic theorems use this equality. No new range fact,
success assumption or convergence premise is introduced.

Generated C was inspected independently: immutable preparation occurs before
the fixed-point iterator, not in its callback. The first complete native CLI
build passed 775 jobs; the subsequent default `lake build` passed 888 jobs.
These build results do not replace the exact-final-SHA acceptance gate.

### First paired screening observations

| Configuration | Baseline wall seconds | Shared-context candidate | Full stdout |
| --- | ---: | ---: | --- |
| source / unrestricted | 55.419822 | 54.210029 | Equal bytes |
| structured / unrestricted | 70.545565 | 66.017242 | Equal bytes |

These are one observation per version/configuration, not confidence intervals
or the final repeated matrix. The structured change is approximately 6.4% in
this particular pair. Source-view changes of a few percent need repetition.
Exact sampler values, CPU and peak RSS are in
[edge-canonical-screen.json](benchmarks/astra-swarm-20261210/edge-canonical-screen.json).

## Experiments not retained by the initial screens

The following changes passed their stated local proofs and coherent native
builds. They were not promoted solely on that basis.

| Single source/unrestricted screen | Baseline wall | Candidate wall | Decision |
| --- | ---: | ---: | --- |
| Reuse deeper indexed address queries, `ca75276` | 55.926524 | 56.321077 | No demonstrated gain |
| Reuse final propagated closure edges, `75c05ec` | 55.419822 | 56.595593 | No demonstrated gain |
| Lazy ordered input signatures, `7427ad1` | 52.845720 | 54.441829 | No demonstrated gain |
| Guard context plus fact insertion, `5f8bfea` | 52.845720 | 53.619900 | No demonstrated gain |
| Prepared component frames plus fused join, `42eb23d` | 52.845720 | 55.198188 | No demonstrated gain |
| Extra lazy canonical range index, `dd3b734` | 52.845720 | 55.028203 | No demonstrated gain |

In the last window, structured/unrestricted took 64.907522 seconds with the
extra canonical index and 62.381941 seconds with only the original shared
context. The additional index was therefore left out. The initial shared
context remains a separate candidate; these results must not be attributed
to an untested combination of changes.

A single slower observation is not proof of a stable regression. It is also
not evidence supporting a more complicated production implementation. The
address, edge, signature, guard/index and frame/join patches reconstruct the
full tested tree from `7b0dc24`. The incremental canonical-index patch applies
to public `a77bb8b`. The patch check uses a separate Git index and verifies the
resulting tree hash; it never overwrites the working tree. See
[negative-patch-check.json](benchmarks/astra-swarm-20261210/negative-patch-check.json),
[address-screen.json](benchmarks/astra-swarm-20261210/address-screen.json), and
[second-screen.json](benchmarks/astra-swarm-20261210/second-screen.json).

Independent review found concrete performance boundaries:

- The first component-frame callback was eta-expanded into repeated map
  construction by native code generation. It was corrected to a concrete map
  constructed once per solve before measurement.
- Fusing membership with overlap search can evaluate path disjointness on a
  late duplicate where the original membership hit evaluated no disjointness.
- The first fused guard candidate retained the built index but recovered its
  prefix with two length walks and `take`; that overhead motivated a separate
  direct-prefix candidate.
- Signatures only accelerate the bounded transfer-version history. They do
  not eliminate the other full-list comparisons in joins or closure.
- A lazy range index still costs a thunk and, when forced, complete expression
  hashing. Its mathematical equivalence does not predict its net runtime cost.

The exact scope and native observations are in
[candidate-review.md](benchmarks/astra-swarm-20261210/candidate-review.md).

## Whole-query work under investigation

Seven final ADD range changes in unrestricted Router cannot simply be
propagated from the original block-entry ranges: those entry bounds are top.
The first closed byte plan does contain adjacent MLOAD operand expressions
whose bounds under the newer table predict the seven values. However, there
is no newly completed production theorem that makes every such consumer
observation a global producer-range guarantee. No unproved narrowing was
installed.

A separate candidate instead uses those expressions only to predict the full
input of a future pure byte analysis. Its callback returns a precomputed result
only when the original scheduler requests the exact complete table. The key
checks the size and all ordered buckets, keys and intervals, not a hash or a
changed-site count. The analyzer closure fixes source, profile, control mode,
and budgets. The original rule, schedule, report and fallback remain in place.
Pointwise callback equality and complete solve equality were kernel checked.

Instrumented native unrestricted Router observed one launch, the seed hit,
an intermediate seven-entry miss, and then one exact full-table hit across
4,932 entries. Evm64 observed three misses, with 7, 156 and 156 changed values.
The last two counts do not establish equal input tables. These traces are
[unrestricted](benchmarks/astra-swarm-20261210/forecast-unrestricted-diagnostic.txt)
and [evm64](benchmarks/astra-swarm-20261210/forecast-evm64-diagnostic.txt).
They establish runtime hit/miss behavior, not speed.

The ordinary batch worker uses the default evm64 profile and zero Lean task
workers. An unused forecast can therefore cost a complete additional serial
solve there. Any retained forecast must preserve that actual sequential path.
Keeping the first plan and a future result alive can also increase peak RSS.
An exact previous-actual-query cache is being considered separately to avoid
both speculative work and repeated solves on an unchanged table.

## Verification boundary and completion status

Local theorems establish the stated production calculations. The independently
approved base still owns acceptance of the actual stored HIR and public
execution interface. Its verifier does not certify a new high-level textual
language merely by accepting the stored HIR. Native output comparison,
physical-byte/region checks, browser integration and resource measurements
remain distinct checks.

Only the original approved axioms were observed in the completed audits:
`propext`, `Classical.choice`, and `Quot.sound`. Dependencies, full-trace
targets, memory-path capacity, retry budgets and the browser timeouts have not
been reduced to manufacture a pass. All implementation work is isolated from
main and from the other coordinator's PR #41 branch.

Final selected code, repeated four-configuration measurements, unchanged local
gates and exact-final-commit base acceptance are recorded in the completion
section added after candidate selection. Until then this document is a
research record, not a completion certificate for Issue #44.
