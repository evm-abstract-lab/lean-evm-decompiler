# Resource-aware regional reading

This work is stacked on PR #24 at `ae3e9715e82a22968f177edb6832559e37367a98`.
The existing HIR, execution, fixed-base acceptance, and arbitrary-`Nat`
invocation contracts remain the semantic foundation.

## Implementation work

Each concrete implementation step is committed separately.

1. **Conditional resource and reachability facts.** Connect an explicit reading
   execution context to successful nonempty memory accesses, their resource
   bounds, and the actual layout guards. Arithmetic that wraps directly to a
   low address must remain possible. An empty access must not acquire a false
   extent bound.
2. **Value identity and byte normalization.** Propagate saved-value aliases
   without resampling effects; normalize word encodings and masked tails into
   byte slices and minimal right padding. Recompute demand for actual captures.
3. **Regional reading and demand closure.** Reuse the existing typed values and
   layout plans across consumers, preserve branch-local definitions and effect
   order, and recover one payload join instead of repeated condition trees.

## Proof and validation boundary

Prefer theorems for semantic, substitution, padding, projection, and resource
laws. The production transformations must use those proved functions. A general
gas theorem alone does not justify removing a particular fallback: the
reachability and expression/layout connection are separate obligations.

Required integration gates cover native behavior, WETH and Router output,
sampling/side-effect boundaries, explicit bounded and unrestricted contexts,
and browser rendering. The existing build, test, fresh proof check, permitted
axiom policy, and independent fixed-base acceptance remain required.

## Baseline

At the PR #24 base, complete WETH `name()` and `symbol()` branches are each
111 lines. Structured WETH is 341 lines / 16,903 UTF-8 bytes; structured Router
is 17,500 lines / 1,124,794 bytes. These are baselines, not correctness criteria.

## Status

The draft was created before implementation. GitHub allocated PR #35 because
#25 already identifies an existing issue; the base remains PR #24.

### Resource facts and contexts

The CLI and viewer now carry an explicit `evm64` or `unrestricted` reading
context through analysis and cache identity. The default reading header states
the fresh Osaka invocation and `entry.gas < 2^64` premise. Physical HIR and SSA
do not acquire that premise.

`Resources` proves a nonincreasing resource account for the actual reference
machine's instruction steps, calls, suspended frames, and returns. From a fresh
invocation with gas below `2^64`, an affordable nonempty memory access has a
natural extent below `2^42`. `ResourceContext` connects an actually executed
MSTORE and its captured address to the fact producer used by `Cooperative`.
Only separately checked, nonwrapping ADDs allow propagating that bound to
their operands; zero-length accesses yield no such fact.

The source adapter retains both raw SSA address identity and path-refined
spelling. It intersects observations at joins, retires references resampled by
a loop, then aligns common observations through available unconditional load
identities. Layout inequalities consume both original and normalized forms so
rewriting an expression cannot discard its known upper bound.

The native `Regression.ResourceReading` integration passes: WETH's four
previous fallback queries have no guard/fallback in `evm64` and retain their
guards/fallbacks in `unrestricted`. It also checks bypassed stores, zero-length
returns, and preservation of unbounded calldata operands before modular wrap.

### One value identity across recovery, normalization, and demand

The reading projection now stores its canonical captures and byte plans. The
printer and final definition/use graph consume those same objects. A rewrite
which removes a saved byte or scalar input therefore also removes its demand;
the printer cannot privately simplify a value while the graph keeps all of its
former dependencies alive.

`ByteCanonical.Names` preserves authoritative name lookup when normalizing
expressions, and `withAliases` can recover an already retained local binding
after byte preparation exposed its expression. Its agreement theorem requires
both the original name equations and the saved local's equation. Availability
and lifetime checks are separate: an equal expression is not sufficient to
move a storage, gas, returndata, or memory sample to another checkpoint.

`SnapshotScope` validates the actual source-successor worklist used for capture
lifetimes. Its certificate covers initial and transitive successors and rejects
unknown transfers, redefinitions, and unfinished exploration. The source
adapter must still account for all relevant concrete edges. Conditional capture
availability checks every non-refuted incoming case; it never treats a union
of branch-local bindings as bindings available on every path.

Loop copy aliases additionally use `InvariantCopies`: the actual incoming
parallel assignments must initialize one external source and preserve that
source on backedges. The theorem evaluates all retained right-hand sides in
the pre-assignment environment. A copy target cannot justify its own demand.

`ValueAvailability` checks the candidate byte value itself before the frontend
accepts it. Its traversal follows the selected paths and checks scalar, saved
byte, and source-epoch reads. A total mathematical environment is not evidence
that the corresponding displayed binding exists on the current source path.
An unavailable replacement preserves the original value and records the limit.

Within each finalization round, multiply-read pure results become retained
assignments before sample placement is checked. Otherwise the sample checker
could follow a temporarily inline pure result through its multiple readers and
permanently retain an unnecessary input alias. This ordering change leaves
`finalSampleOK` itself, GAS adjacency, epoch barriers and lifetime checks intact.

### Byte algebra and checked closure

The canonicalization modules operate on the existing byte `Value` and `Plan`
representations. Their `Same` relation preserves failure as well as successful
byte contents. The production rules include:

- word masks expressed through `EXP`, `SUB`, `NOT`, and `AND` becoming a prefix
  slice followed by zero bytes;
- nested padded slices and adjacent slices merging only under their checked
  window and arithmetic premises;
- clearing a suffix of a big-endian word leaving every earlier byte unchanged,
  including inputs with arbitrary dirty low bytes;
- path-sensitive partial-word offsets reducing to length and remainder facts;
- minimal right padding: empty and already aligned values do not gain another
  word merely because the formatter uses `pad_right_32`.

Scalar normalization, byte normalization, path specialization, and range
rewrites participate in one checked iterator. An accepted result must be a
fixed point of the actual combined next pass. Theorems distinguish semantic
equivalence, a checked fixed point, and idempotence. Exhausting the structural
budget preserves the original value and reports the limit; it does not assert
that arbitrary analysis always converges within that budget.

`CaptureValues.rewritePlanReport` computes the rewritten plan and its stability
in one traversal. Its all-input equality theorem identifies the result with the
previous separate `rewritePlan` and `planStable` traversals, including refusal
and fallback cases. Production canonicalization also shares the prepared input
used for facts, rewriting and acceptance.
`Projection.canonicalBytePlan_preserves_selection` proves exact equality for
that actual production function, without additional premises. This removes
duplicate work without skipping a closure, availability or resource check.

`BytePresentation` supplies the actual typed padding and captured-prefix views
to both the printer and dependency graph. Its two-environment contracts justify
omitting an internal padding formula or a proved full-width query from the
displayed inputs. An explicit prefix still demands the original capture and
the requested length. Bare saved values, guards, images, and exact fallbacks
retain their conservative dependencies. This prevents hidden width metadata
from keeping scalar aliases alive after their displayed computation disappears.

### Regional placement

Regional placement reuses existing source branches and byte captures. It does
not move a storage-reading loop to `RETURN`. A common payload destination is
eligible only when typed predicates, full relative paths, capture widths, and
surviving readers agree. Exact fallback plans and physical forwarding slots
continue to count as readers.

`CaptureJoins` proves the semantics of the actual leaf list consumed by this
placement check. Every leaf selected by its real path equals the original
value, including evaluation failure; every successful original value has a
matching leaf. Its checked source matcher supplies membership and uniqueness
witnesses. The separate source-region traversal and predicate-environment
alignment remain frontend obligations, rather than being implied by a theorem
about an unused statement representation.

`EmptyBranch` separately selects source-addressed controls whose remaining
body has no observations and whose join has no demanded arguments. Its
certificate proves condition totality, the simultaneous-copy observation law,
and projection of the actual finalizer's operation roots. Printing must use
the same selected controls and preserve any independent payload initializer.
The executable HIR still contains and executes the original EVM controls.

Hidden whole-word memory-copy joins demand their actual branch sources; their
assignment destination cannot justify itself. The same `identityByteCopy`
predicate is used by graph roots, loop demand, regional placement and emission,
and its theorem connects the real predicate to `Builder.copy_checked`.
Storage-producing loops, physical writes, buffer fallbacks, demanded final
cursors and conservative external interfaces retain their independent roots.
Placement targets, source inputs, initializers and joins all participate in the
final relation comparison. A refusal clears placement as well as omissions.

### Measured output

These are complete CLI outputs for the checked-in fixtures. Getter counts
include the selector line and closing brace. The old default at PR #24 is
compared with the new default's **explicit** `evm64` reading premise; this is
not an assertion of unrestricted equivalence for the shorter displayed text.

| Output | PR #24 lines / bytes | This change, evm64 lines / bytes |
| --- | ---: | ---: |
| WETH `name()` | 111 / 5,455 | 18 / 929 |
| WETH `symbol()` | 111 / 5,455 | 18 / 929 |
| WETH structured | 341 / 16,903 | 156 / 7,938 |
| WETH source order | 567 / 20,683 | 428 / 15,278 |
| Router02 structured | 17,500 / 1,124,794 | 16,891 / 1,086,550 |
| Router02 source order | 6,397 / 298,287 | 6,220 / 289,766 |

Each bounded WETH getter has one payload destination, the original empty/short/
long source choice, the storage-read loop at its original region, and one final
`abi_dynamic_frame` containing `pad_right_32(pad_slice(payload, 0, length))`.
No overlay, tail-mask branch, dead scratch alias or dead padded-length variable
remains. The short storage producer still spells its low-byte flag clearing;
the shared return extracts the logical prefix and minimally pads it.

The `unrestricted` outputs remain available: WETH has 299 structured lines
(90 per getter) and 549 source-order lines; Router has 17,466 structured lines
and 6,363 source-order lines. WETH retains all four original exact overlay
queries there. Router still has 236 overlay occurrences in bounded structured
output, versus 248 in unrestricted structured output: the resource premise
does not settle every unknown memory overlap or physical-memory obligation.

Readability and runtime cost are separate results. A native phase measurement
of the shared traversal, using the same harness before and after the change,
recorded the following structured-render times after `prepareReading`:

| Fixture / context | Separate traversals | Shared traversal |
| --- | ---: | ---: |
| WETH / evm64 | 5.183 s | 2.928 s |
| WETH / unrestricted | 1.937 s | 1.188 s |
| Router02 / evm64 | 10.099 s | 7.949 s |
| Router02 / unrestricted | 9.889 s | 7.806 s |

These are individual measurements on the implementation host, not a general
runtime bound or a performance comparison against PR #24. Native output
comparison separately checks all eight fixture/context/order combinations.
Browser verification keeps its existing 60-second limit. Its independent CLI
expectations run asynchronously alongside page requests; each distinct input
still starts its own real CLI process and every visit compares the complete
current page output.

Reproduce the two profiles and reading orders with:

```sh
lake exe decompile --reading --reading-context evm64 --file Tests/Fixtures/weth9.hex
lake exe decompile --reading --reading-context unrestricted --file Tests/Fixtures/weth9.hex
lake exe decompile --source-order --reading-context evm64 --file Tests/Fixtures/router02.hex
```

### Validation status

The complete native build has passed (730 jobs), as have the complete native
test suite and `lake env leanchecker --fresh Decompiler`. A supplemental
raw-term audit of the 41 changed production modules checked 3,883 owned
declarations and 18,596 transitive declarations at production revision
`fa01ad95ff1f659a4c82e2cd6d3a795240c5b662`. Only `propext`, `Classical.choice`
and `Quot.sound` occurred; no `sorryAx` or additional module axiom occurred.
All audited source hashes match that exact Git revision and were unchanged
throughout the audit.

Native integration checks inspect canonical byte plans at real EVM consumers,
including storage, returndata, gas and hash sampling across intervening writes
or calls. They cover both WETH getters across empty, short, aligned and partial
word lengths, as well as actual source-order parameter and cursor bindings.
Assertions follow real reads and stored results instead of requiring removed
aliases or historical local allocation numbers. Original execution monitors,
physical-memory obligations and conservative rejection fixtures remain enabled.

The actual browser regression also passes within its unchanged 60-second
budget. Both contexts, history/cache navigation, complete CLI comparisons,
Router interactions and the remaining fixture checks execute in that run.
The exact final candidate revision and independent fixed-base result are
tracked in PR #35. Its approved base is
`e2417c1ca8b8e23a2db3a2c1cf676533c5259060`; readiness requires the base-owned
verifier for that exact final commit, separately from candidate-controlled CI.

The new resource and substitution theorems expose source-checkpoint and
captured-value agreement premises. They do not claim that the entire existing
ByteFlow frontend or rendered text has acquired an end-to-end full-trace
equivalence theorem. The fixed executable HIR contract remains the separate,
unchanged acceptance boundary.
