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

### Remaining implementation and validation

Canonical byte rewrites, checked normalization closure, and path-specialized
choices have been implemented and proved. Saved-value alias integration and
regional payload sharing are being connected to the same demand closure.
Final output measurements and the complete build, native suite, browser,
fresh checker, and independent acceptance gates remain pending.

The new resource and substitution theorems expose source-checkpoint and
captured-value agreement premises. They do not claim that the entire existing
ByteFlow frontend or rendered text has acquired an end-to-end full-trace
equivalence theorem. The fixed executable HIR contract remains the separate,
unchanged acceptance boundary.
