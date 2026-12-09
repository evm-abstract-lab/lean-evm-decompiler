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

Implementation has not started. This initial commit records the reviewable
scope so that the pull request exists before implementation commits.
