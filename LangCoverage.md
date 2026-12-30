# Complete language documents

The [current paired evaluation](StructuredResults.md) compares the new producer with `aff73702`. The tables under Measuring coverage, Timing the two revisions and Router02 below retain the earlier measurements for that baseline.

`Decompiler.High.producer` retains the closed-value and short dispatcher rules. The additional producer follows reachable bytecode with explicit stack operands. A PUSH introduces a literal. DUP and SWAP change operand names. Operations that read the message, memory or storage create a lexical binding. The rule for JUMPI follows one edge for a known condition and proves both continuations for an unknown condition. A taken jump must land at an actual JUMPDEST. A never-taken constant edge can have an invalid address. The compiler accounts for stack wiring and EXP at their execution positions.

Memory, storage, log and call rules reuse the world and call kernels from the HIR correctness proofs. A CALL-family primitive can take typed input and output views of the shared byte builder. The child simulation relates states with the same active frame and corresponding suspended parents. It matches nested transitions and event batches up to resumption, including reentry and exceptional exits. The success bit and return data become values in the language program. The document carries the code image as data for code introspection. Top-frame control comes from the structured syntax. `Flow.startRegion` supplies the same independent public certificate as other producers.

A terminal instruction can precede an immutable payload or compiler metadata. The physical image and HIR remain complete in the artifact. Certified source rows are occurrences on recovered paths, and branches can have distinct occurrences of the same PC. Structured rows record the **Osaka base fee**. Ordered resource annotations and typed effects compute expansion, cold accesses and call costs at runtime. The CLI's `verify-text` binds the entire document to external source bytes and `verify` also replays the navigation fields.

## When even the first event cannot be reproduced

A program that starts with `ff` tries to execute SELFDESTRUCT with an empty
stack. At 5,000 gas the reference reports stack underflow. Below that threshold
it runs out of gas. In both cases its first observation is a destruction event
with a missing beneficiary. An explicit stack fault can reproduce the entire
successor state and the exit event while omitting this earlier observation.
[The two contrasts](Decompiler/High/ObservationLimits/FaultContrast.lean)
also cover CALL with a base price of 100.

[The prefix theorem](Decompiler/High/ObservationLimits/Prefixes.lean)
establishes a restriction on every document in the current language. Up to
and including its first attempted call or creation, each observable operation
has its required operands. A child can execute arbitrary bytecode, but reaching
that child has already exposed a complete attempt in the parent.

| First byte in hex | Operation family | Missing input in the reference event |
| --- | --- | --- |
| `54 55 5c 5d` | Storage or transient storage | Key |
| `f0 f5` | Creation | Value |
| `f1 f2 f4 fa` | Message call | Gas argument |
| `ff` | Destruction | Beneficiary |

For any of these eleven first bytes and every possible suffix,
[`no_text`](Decompiler/High/ObservationLimits/Boundary.lean) rules out
`FinalTextCorrect`. The per-invocation theorem requires an ordinary bytecode
entry. A single such invocation suffices to refute a specification quantified
over all invocations. Precompile dispatch may ignore the code entirely.

[The entry check](Decompiler/High/ObservationLimits/Entry.lean) recognizes
exactly this sufficient obstruction. [`entry_filter_preserves`](Decompiler/High.lean)
proves equality of the successful output projection with the full search.
The diagnostic stays at PC zero. [`hir_only`](Decompiler/High/ObservationLimits.lean)
connects the fallback to the stored HIR, source identity, admission and the
execution theorem for every invocation. An internal occurrence of such an
opcode, after its operands have been prepared, can still be certified normally.
Other incomplete programs can have unrelated causes, including search limits.

## Loops and shared continuations

The [recurrence index](Decompiler/High/Flow/Recurrence.lean) groups active visits by PC and stack height. The first visit stores the live stack. A second visit to the same bucket computes the full shapes, preserving label values and the equality of aliases. `record_spec` proves the exact membership test and insertion law for the normalized keys. The [context planner](Decompiler/High/Flow/ControlContext.lean) also avoids constructing a stack key when the exit index has no bucket at that position and height. `slotKey_eq` and `Index.lookupSlots_eq` prove the direct construction and the early miss agree with the original queries.

The [context graph](Decompiler/High/Flow/ControlContext.lean) can share a block summary among callers. After 512 graph states, each of the first 32,768 physical offsets can hold one inspected stack prefix and the transfer above the suspended caller. A DUP counts as an inspection, even though the old operand remains in place. Conditional hints can inspect up to five words. `Cached.hit_iff` ties a hit to equality of the full inspected prefix and the returned edges to the current caller's suffix. `Cached.restore_suffix` gives the reconstruction law for transfers with a preserved suffix. These are properties of the summary representation. The region producer checks all actual steps and transfers, independently of graph accuracy.

A shared cursor reload and REVERT can belong to several error builders. A physical join proposed at this block may be consumed already by a complete error expression. The planner indexes the builder entry and the block of its actual terminal instruction. When either arm names that builder and its terminal block equals the proposed join, the ordinary two-arm proof runs immediately. Both arms must still close, including each source charge and memory window.

At a recurrent JUMPDEST, the producer computes a layout for the incoming operands. Known internal return destinations stay distinct. The [layout proof](Decompiler/High/Flow/LoopValues.lean) allows a suffix of invariant words to stay in lexical scope. Every entry, backedge and exit checks the suffix, including the names visible after lexical cleanup. The changing prefix uses a scalar for one result, a tuple for several and unit for none. When a propagated constant removes every backedge, the producer rechecks the ordinary continuation. The JUMPDEST is charged on every visit, including the last visit that runs out of gas. The simulation closes a backedge coinductively over all invocations.

The producer builds a context graph before it emits either arm of a conditional. A block key includes its physical offset, operand count and live return labels. A shared tuple turns ordinary operands into parameters. The graph consequently drops first-visit data constants at that boundary. Using one caller's data to discard an edge would leave the other caller without a join.

An edge back to a dominating header identifies a natural loop. The planner walks backwards from its latches, then follows normal postdominators to the first continuation outside the loop. A loop constructing a revert payload can have no successful path. A unique departing edge at its header can still supply a candidate. When nested loops compete for an exit, retrying without the conflicting inner exit lets the enclosing loop claim it. All proposals remain subject to the incoming layout and open-region proofs. Disjoint ranges of local names are proven fresh by their endpoints.

A conditional only needs a shared tuple where multiple paths meet. When one arm demonstrably terminates, the other arm can use the original locals directly. For example, `346007575f5ffd5b00` prints as

```text
if (evm.callvalue() == 0) { revert hex"" };
stop
```

The parser restores the omitted false arm as unit. The executable transformation takes the complement of the comparison and exchanges the branches, preserving the actual failure path. A proof with no return port on the failing arm justifies the separate continuation, including failure to pay for the original conditional.

## Recovered transfers and effects

- An alias retained across an ISZERO branch is exactly zero on the taken edge. A later test of a call's status can discard the impossible decoding path. The graph and producer both use this distinction.
- An [indexed transfer](Decompiler/High/Flow/IndexCases.lean) binds an index computed by MOD or AND once. The producer handles at most 256 alternatives per split and checks coverage of its entire proved range. It can recover two-byte entries even when the preceding 30 bytes in the shared builder are unknown. Nonzero high bytes would put the target outside the image for a program of at most 65,536 bytes. The document keeps that exceptional alternative and the original charges.
- A [multi-stage table](Decompiler/High/Flow/TableValue.lean) may supply only the low bits of a loaded word. The producer can shift and mask those bits when the entire field is known. A dispatch equality keeps a separate test for any unknown high bytes. The optional layout index points at the selector comparison.
- A separate [computed jump](Decompiler/High/Flow/Indirect.lean) retry considers every legal destination consistent with the operand, up to 32 alternatives. It skips PUSH data and proves the exceptional alternative. A zero JUMPI condition bypasses the target check entirely.
- A checked call may be a statement, a Boolean guard, or a numeric word. The call and child still execute if the result is popped. Cleanup steps between a call and a guard retain their individual charges.
- The [reply suffix](Decompiler/High/Flow/Reply.lean) forwards a strict slice of the child's result to RETURN or REVERT. It proves equality with the bytes in the actual post-copy image. Both RETURNDATASIZE operations still charge, including the one expressed by a fixed price. Neither the copy nor the proof assumes a bound on the length of an arbitrary byte array.
- The [wide constant pass](Decompiler/High/Flow/WordNames.lean) counts arithmetic uses of a single physical SSA producer. The local binding gets its value from the checked PUSH. Its literal and its price have distinct source links. Separate pushes with identical bytes retain their own identities.
- A signed test before a call with a negated argument admits a range refinement. The least signed word is a separate case because two's-complement negation preserves that word. Other strictly negative words negate to a positive value. The next sign test can fold when the checked binding is still available.
- Creation and deterministic creation suspend the caller and run the init-code child. Typed views preserve the original input and expansion cost. Self-destruction uses the same account access, static-context checks and exit events as the reference.
- Falling off the image and a short final PUSH include no invented bytes. Invalid destinations, unknown instructions and ordinary missing operands have explicit exceptional outcomes. An operation that can record an attempt before failing still needs a dedicated proof.

The text command skips building source maps. A kernel theorem equates its result to the reading or formal projection of the complete artifact. The mapped export indexes byte ranges by occurrence path once for each document.

## Measuring coverage

The benchmark runs the real `--formal` CLI on distinct runtime code hashes. A successful export must include the full language header. With `--verify-text` it also replays the exported bytes against the independently supplied runtime. A timeout, process error and a diagnosed HIR fallback each have distinct statuses.

```sh
lake build decompile
python3 scripts/bench_lang_coverage.py --cli .lake/build/bin/decompile \
  --database ~/revert-census/25048431-rust/worklist.duckdb \
  --limit 256 --seed lang-coverage-v1 --workers 3 --timeout 10 --verify-text --out coverage.json
```

The input snapshot is the historical mainnet worklist labelled block 25,048,431 with 2,314,674 entries. Sampling orders its hashes by SHA-256 of the code hash concatenated with the seed. The 256-hash development sample has SHA-256 `d2118c6bd95b587e38d17d2bb54a9523cba911ac2616513cd7373438888f651a` over newline-joined hex hashes. The previous main at `6e3730bd` exported 0 complete documents on this sample. Counts apply to these unique runtimes. Addresses, selector counts, HIR-only listings and partially recovered prefixes have different denominators.

The inputs are the same four disjoint samples as `126b3fe1`. Their ordered hash digests were checked before replay. The [measurement record](benchmarks/structured-lang-coverage.json) reports each seed, outcome, size and timing. All 1,766 previous successes still exported and replayed. None contained raw frame-memory calls. The ten-second cutoff applies separately to generation and replay, with one three-worker group. The reported percentiles cover successful calls on this host.

| Sample | Seed | Replayed | HIR only | Export p50 / p95 / max (ms) | Replay p50 / p95 / max (ms) |
|---|---|---:|---:|---:|---:|
| Development | `lang-coverage-v1` | 250/256 | 6 | 65.0 / 648 / 2,158 | 67.0 / 650 / 2,198 |
| Holdout | `lang-coverage-holdout-v1` | 504/512 | 8 | 67.5 / 877 / 3,665 | 66.0 / 873 / 3,648 |
| Validation | `lang-coverage-validation-v2` | 506/512 | 6 | 61.0 / 922 / 4,231 | 61.0 / 944 / 4,434 |
| Independent | `lang-structured-next-holdout-v1` | 506/512 | 6 | 65.0 / 969 / 4,428 | 63.0 / 1,014 / 4,543 |

The 1,024 original evaluation inputs remain at **1,010/1,024 (98.63%)**, up from 866 in `d61a6d69`. The independent sample remains at **506/512 (98.83%)**. All 1,766 previous successes replayed. No process timed out. The formal documents decreased from 558,691,184 bytes to 414,696,056 bytes in aggregate. Of these, 1,503 became shorter and 66 retained the same size. The other 197 grew, in part because archival bindings can include explicit use markers. Those markers are absent in the normal reading. Coverage uses the formal CLI and its text verifier. JSON and browser response times are measured separately.

## Reducing the program

The [branch rules](Decompiler/High/Flow/Predicate.lean) attach half-open ranges to surviving copies of a tested word. The rule records which bit reaches JUMPI through each inversion. For a call, the numeric status is known to be 0 or 1. This permits substituting a bit for a saved copy even after DUP and SWAP. A nonzero transfer on an arbitrary word only proves a lower bound of one. That word retains its original value.

[BranchFacts](Decompiler/High/Flow/BranchFacts.lean) checks each arrival before it forgets a tighter range. The incoming and captured names must agree and every incoming value must fit the requested interval. A range proposed by combining two arms still needs this check. [Signed ordering](Decompiler/High/Flow/BoundsArithmetic.lean) translates the high half of the word domain below zero. If a bound crosses the sign bit, the signed ordering rule conservatively uses the full signed interval. An overlap at an endpoint can rule out a strict order without deciding equality.

[SmallConstants](Decompiler/High/Flow/SmallConstants.lean) recovers offsets from 1 through 2³², mask complements, and casts for contiguous low masks from 48 through 255 bits. The existing address rule has priority at 160 bits. The chosen expression computes the source operator's word for every operand. Subtraction, field decoding and bitwise complements take place in the checked language AST. The original instructions pay the original fees. Widths describe operations on words and do not establish source types.

An aligned literal can use `(0x23b872dd << 224)` in a packed write, a single word or an arithmetic operand. The producer checks equality with the complete original word. This also covers a high byte shifted by 248 and a left-aligned address shifted by 96. The operand proof runs the expression in the language machine. [onBufferAs](Decompiler/High/Flow/ByteValues.lean) composes these silent evaluations in the original order. The corresponding PUSH, arithmetic and memory sites retain their original charges.

For an empty return or revert, the [closed path](Decompiler/High/Flow/ImmutableCompile.lean) can keep a dynamic memory charge while suppressing a discarded buffer. It starts with the empty operand stack and checks up to 48 instructions, including fall-through labels. No outer continuation can share a label in this entry-only walk. The general suffix recognizer still stops at such a label. If the closed walk does not produce the same empty action with a word memory charge, the existing certified schedule remains available.

The [instruction reader](Decompiler/High/Flow/CheckedDecode.lean) carries the decoder equation into the site check. It still checks opcode presence and immediate width. `checkedSite_iff` proves the same acceptance condition as `Dispatcher.Valid` on a decoded instruction.

[Value reuse](Decompiler/High/Flow/Algebra.lean) records equalities between actual operands in a short straight-line region. It can commute symmetric operators, reuse computed words, drop known redundant masks and replace `(x + k) - x` with `k` modulo 2^256. Every removed operation keeps a fee checkpoint and source row. The fast prefilter proposes at most 16 instructions for the scalar pass. Loads across calls or stores do not inherit these pure equalities.

[Storage header recognition](Decompiler/High/Flow/StorageLength.lean) consumes the legacy mask, tag and divide sequence. At WETH9 PCs 2868 and 2920 the storage key is 1. The decoded length and allocation now read as

```text
let x6 = storage.bytes_length(evm.sload(1));
let x7 = abi.dynamic_size(x6);
let x8 = abi.cursor(buffer);
```

The length calculation checks the low bit even for malformed words. The padding calculation preserves both wrapping additions. The second storage observation still occurs in the program. Reusing its value would require a storage-version invariant and preservation of the warm read and its failure point. WETH9 keeps 28 SLOAD occurrences and 1,953 certificate rows.

[The language codec](https://github.com/evm-abstract-lab/lean-evm-lang/blob/a2d5b7b6a9ae8a824dc66bc31f1dab4834099c1c/LANG.md#compact-programs) joins adjacent single-use expressions, compacts loop transfers and reconstructs complete error templates. It preserves an independent span for the moved expression. Its definition remains at the original point in the executable file. The [publication theorem](Decompiler/High/Publication.lean) permits validating an already printed document by decoding the entire file and checking equality to the input tree, saving a second print. The HIR export and the structured compiler can run concurrently.

## Input and artifact bytes

The [CLI input parser](Decompiler/High/RuntimeInput.lean) checks contiguous hexadecimal input without building a filtered character list. The full grammar handles embedded whitespace. `parse_eq` proves equality of both the result and the diagnostic on every string. [streamLine_eq and streamJob_eq](Decompiler/High/Artifact.lean) relate the actual input line and its index to the JSON encoding of the sequential record.

`verify-exact FILE --source HEX` compares a binary file with the exact public artifact for that source and entry profile. It includes the single final LF printed by `--artifact`. To select the other profile, append `--reading-context unrestricted`. `verifyArtifactBytes_spec` characterizes acceptance and status for every byte array. A `certified` result implies `FinalTextCorrect` for the actual formal field and agreement of the command pair. A `hir-only` result confirms a diagnostic. Ordinary `verify` remains available to parse a file whose JSON formatting has changed.

## Timing the two revisions

The following fresh processes alternated on the same pair of CPUs, with two Lean threads available, one warm-up pair excluded and identical inputs. Times are medians in milliseconds. Each row measures a separate CLI command. Results vary with host load.

| Runtime | Output | `126b3fe1` | `aff73702` |
|---|---|---:|---:|
| weth9 | formal | 54.0 | 54.0 |
| weth9 | reading | 58.5 | 55.5 |
| weth9 | artifact | 121.0 | 101.5 |
| router02 | formal | 675.0 | 599.5 |
| router02 | reading | 820.0 | 659.5 |
| router02 | artifact | 1681.0 | 1347.5 |

## Router02

Run the same checks from the project root with a local Lean build.

```sh
cli=.lake/build/bin/decompile
fixture=Tests/Fixtures/router02.hex
"$cli" --formal --file "$fixture" > router.evm
"$cli" verify-text router.evm --source "$(cat "$fixture")"
"$cli" --artifact --file "$fixture" > router.json
"$cli" verify router.json --source "$(cat "$fixture")"
```

Three additional invocations of the 21,943-byte fixture gave median generation times of 576 ms for formal text and 1,238 ms for the full JSON artifact. Median text replay took 565 ms. Complete artifact replay took 2,346 ms.

| Router02 | `126b3fe1` | `aff73702` |
|---|---:|---:|
| Reading lines | 14,134 | 7,487 |
| Reading bytes | 1,038,226 | 467,665 |
| Visible bindings | 8,173 | 3,577 |
| Formal bytes | 1,531,247 | 1,061,756 |
| Gas annotations | 43,806 | 43,806 |
| All overlay expressions including immutable images | 523 | 523 |
| Mapped instruction occurrences | 45,000 | 45,000 |

These counts separate actual algebraic elimination from reversible syntax. Of the previously explicit snapshot reads, 486 are now `abi.cursor(buffer)` and 331 are covered by error templates. The 572 remaining explicit reads and all 523 overlays still require further dataflow recovery. The smaller source text does not imply fewer storage or memory events.

The structured compiler uses HIR scans to propose [error frames](Decompiler/High/Flow/ErrorWindow.lean), [packed hashes and outgoing calls](Decompiler/High/Flow/PackedCompile.lean). It reconstructs individual source operations, including any intervening environment reads. A matching selector alone cannot justify a typed call or a fixed cursor. The artifact reuses that same region plan for navigation.

- All 48 physical error sites contributed 331 revert expressions across the expanded program. A copied message preserves old bytes beyond its end. Whole-word stores also write the padding. The reload at PC 20001 still uses the resulting bytes of the cursor slot.
- 96 Keccak inputs use packed layouts. The expression at PC 16682 reads the live length from the completed image. If a write overlaps its length word, the observed length can differ from 40.
- 56 outgoing frame occurrences group a four-byte selector and zero or more full word arguments. A precise description of all 750 builder assignments still needs the 248 grouped operations as well as the 502 individual edits. The 1,389 direct snapshot reads remain an important limit.
- The default `evm64` profile admits a fresh entry below 2^64 gas. Both profiles retain unrestricted source equivalence. For constant intervals in structured fee nodes, [the bound](Decompiler/High/Entry.lean) rules out successful expansion of a nonempty interval ending at or above 2^42 on reachable states in the default profile. It gives no lower bound on the cursor.

In the historical comparison above, the certificate rows stayed identical on Router02 and WETH9. See the current evaluation for the change in reachable Router02 rows. A source sequence such as EQ, PUSH2 and JUMPI now tests `if (0x2751cec == x2)` directly. Each step still has its own fee checkpoint. ISZERO can invert a comparison, and DUP1 can pass the exact 0 or 1 to the corresponding successor. A consumer that needs a numerical word uses `bool.word`.

To measure the separate interpretation boundary, run these commands in the pinned language checkout with the exported file. The sample world is local and has no external accounts.

```sh
lake env lean --run LangMain.lean run 1000000 ad5c4648 < router.evm
lake env lean --run LangMain.lean run 1000000 c45a0155 < router.evm
```

The two invocations returned the encoded WETH and factory addresses, respectively. These are execution examples. The producer's separate source theorem covers the other inputs.

## ABI word and layout recovery

The producer validates positional reads and keeps the original addressing and fee order. In `abi.head(2)` the argument indexes the 32-byte head word at byte 68. A verified scale, addition and load become `abi.element(data, index)`. The form `abi.field(base, i)` reads a fixed relative word. The byte offset wraps as a 256-bit value where the original arithmetic wraps. These instructions preserve right padding and admit malformed calls. A 160-bit mask becomes `cast<address>`, which truncates without checking the high bits.

The optional `layouts` array is a separate, replayable inference over the checked syntax and the source operations at their retained meter sites. [The analysis](Decompiler/High/Layouts.lean) follows the top four bytes of calldata through the dispatcher. It traces relative bases, length loads, bounds, strides, copies and element consumers. Multiple fixed offsets from one base suggest a record when they lack evidence of a variable-length sequence. An eliminated AND can still supply mask evidence at its own checkpoint. A mere bound or a nonzero guard is insufficient to infer a width or a Boolean. A direct read seen only inside an arm retains its position with `conditional` evidence. It contributes no aliases or type constraints outside that arm. Verification replays these observations separately from the behavior certificate.

Each `branch` range denotes the matched arm of the syntax tree. A common prefix or tail can lie outside it. For arrays, `lengthRead` identifies the read at the base. Fixed `fields` in a multiword array use byte offsets from that base, including the 32-byte length. An `elementFields` offset is relative to a dynamically indexed element and must be word-aligned and smaller than the stride. A bound or copy using this same length and stride must corroborate the indexed layout. Only observed fields receive entries. Where available, the two pairs of UTF-8 byte offsets lead to the exact load in the formal and reading projections.

When both arms of a nested test end the frame, the selected case can be the statement following that guard. If several selectors fall through to the same implementation, `branch.shared` marks the common range. The analyzer scans that range once and keeps the separate comparison sites. It stops this propagation at a new dispatch. In a byte string, fixed reads inside the payload have offsets from the length word. Checking `(base + load(base)) + 32` against calldata size provides the same end evidence as `(base + 32) + load(base)`.

A returned selector can also be a sequence of immutable single-name bindings. The initializer is traced in the enclosing environment, then the new name is available in the body. `route_binding` specifies which initializer or outer variable is observed when the returned name is shadowed. A recognized comparison is evidence of a syntactic occurrence. Reaching it can still depend on path conditions.

The layout analysis distinguishes signed extension, a contiguous low mask and a high prefix of whole bytes. `prefixBits_sound` proves the mask equation for each high prefix accepted by the implementation. A candidate `bytesN` additionally requires a comparison of the raw input with its masked value and a closed failure arm. Two separate indexed reads have different identities even if the stride and field offset coincide. Multiplication overflow checks may consume a nonzero flag and use the same raw word for arithmetic. In the absence of a checked zero/one encoding that combination leaves the type unknown. Width evidence can also come from converting an output value, so no declaration follows from a hint alone.

Router02 produces 24 selectors, 119 head positions and 34 indexed reads. Explicit address casts fell from 593 at `aff73702` to 391. A comparison with the public [Router01](https://github.com/Uniswap/v2-periphery/blob/master/contracts/interfaces/IUniswapV2Router01.sol) and [Router02](https://github.com/Uniswap/v2-periphery/blob/master/contracts/interfaces/IUniswapV2Router02.sol) interfaces matched all 45 specific type candidates, including 11 address arrays. The remaining 74 correspond to 68 uint256 and six bytes32 inputs. This is a fixture check. Masking to 160 bits cannot by itself distinguish address from uint160. A static tuple can span multiple head words. Byte sequences can represent strings.

The [Solidity fixtures](Tests/Fixtures/Layouts) include two independent words, an indexed address array and a dynamic record with address, uint8 and bytes fields. Both the conventional and via-IR builds of the record yielded fields at offsets 0, 32 and 64. Reproduce the runtime hex using solc 0.8.33 from the fixture directory.

```sh
solc --optimize --no-cbor-metadata --evm-version shanghai --bin-runtime --hashes LayoutFixture.sol
solc --via-ir --optimize --no-cbor-metadata --evm-version shanghai --bin-runtime --hashes LayoutFixture.sol
solc --optimize --no-cbor-metadata --evm-version shanghai --bin-runtime --hashes ArrayFixture.sol
for name in Amounts Records Typed Windows; do
  solc --optimize --no-cbor-metadata --evm-version shanghai --bin-runtime --hashes "$name.sol"
  solc --via-ir --optimize --no-cbor-metadata --evm-version shanghai --bin-runtime --hashes "$name.sol"
done
```

## Byte-value recovery

The language handles data as immutable bytes. A whole-value assignment to the shared builder is explicit. A zero-length exit produces empty bytes. When a preceding word write covers every returned byte, the proof reads the required part of the encoded value directly. For example `346040526002605efd` becomes

```text
revert slice_zero_padded(pack_bytes<uint256>(evm.callvalue()), 30, 2)
```

The proof checks the physical pushes, the entire interval using natural offsets and the ordered gas schedule. In a straight-line suffix ending in RETURN or REVERT, the compiler can delay multiple writes. For example `333460005260045260246000fd` stores the call value at offset 0 and then the caller at offset 4. The second write replaces 28 bytes of the first word. Four bytes of the call value survive.

```text
let x0 = evm.caller();
revert (slice_zero_padded(pack_bytes<uint256>(evm.callvalue()), 0, 4) ++ pack_bytes<uint256>(x0))
```

[`Immutable.lean`](Decompiler/High/Flow/Immutable.lean) proves that the source memory equals the delayed byte expression. It tracks live names, checks full-word forwarding and selects the last writer of each covered part. Adjacent, reversed and overlapping writes at known offsets may supply a return, revert or Keccak input. All charges, including forwarded loads, still occur in source order. The [compiler](Decompiler/High/Flow/ImmutableCompile.lean) considers up to 48 instructions from an MSTORE and falls back to ordinary translation at unsupported operations or control transfers.

A gap can expose older data. In `345f5260206001f3` the 32-byte read starting at offset 1 includes one byte beyond the write. The result keeps that dependency on the incoming buffer.

```text
mut buffer = hex"";
return slice_zero_padded(overlay(buffer, 0, pack_bytes<uint256>(evm.callvalue())), 1, 32)
```

For a dynamic address, a write may overwrite the very pointer used to construct the result. When the compiler cannot exclude this alias, it can bind a single immutable image and use it for both the pointer load and the exit. There is no shared assignment in that suffix. The image still contains the overlay operations.

`ByteValues.lean` connects the independent byte expressions to source bytes. Reads and hashing use explicit slices. A copy captures its source before replacing the builder, including when the ranges overlap. Return data uses a strict `slice`. The original bounds check runs before expansion and proves that this slice is defined even for a zero-length request. Calldata, code and the byte builder use `slice_zero_padded`. Reading external code preserves the cold fee and subsequent account warming. `resource.paid_words()` exposes the expansion high-water mark even when a read has grown the paid range without writing a byte.

The short-guard producer folds the initializer into its two proven continuations. The physical initializer is still available through its gas checkpoints. Typed views for calls and logs remain explicit when the output and later reads can overlap.

## Research and implementation

- [Monniaux and Six, verified common subexpression elimination](https://arxiv.org/abs/2105.01344) and the [CompCert CSE implementation](https://compcert.org/doc/html/compcert.backend.CSE.html) motivated keeping equations with the proof of each reused result. Here the search is bounded and local. We do not hoist computations out of loops.
- The [Solidity optimizer's ExpressionJoiner](https://docs.soliditylang.org/en/latest/internals/optimizer.html#expressionjoiner) motivated folding a sole consumer into its surrounding expression. The exact evaluation point remains in the formal document. [SAILR](https://www.usenix.org/conference/usenixsecurity24/presentation/basque) motivates recognizing compiler-introduced structure explicitly. We check a complete error frame against a reconstructible template.
- [Solidity storage layout](https://docs.soliditylang.org/en/latest/internals/layout_in_storage.html#bytes-and-string) specifies the two string encodings. [Precise Static Identification of Ethereum Storage Variables](https://sifislag.github.io/assets/papers/storage-modeling-full.pdf) gives the wider recovery problem. Our decoder uses the actual instruction sequence and preserves arithmetic on every input word. The pattern alone does not establish a source-level type.

The compiler propagates stack aliases and return addresses through physical transfers, an approach used to recover explicit operands in [Gigahorse (ICSE 2019)](https://yanniss.github.io/gigahorse-icse19.pdf). Its path key retains the physical PC and the abstract live stack, including distinct literal return destinations. This addresses the ambiguity of legacy internal returns described in [Elipmoc (OOPSLA 2022)](https://www.nevillegrech.com/assets/pdf/elipmoc-oopsla22.pdf). The [upstream transaction-sensitive context rules](https://github.com/nevillegrech/gigahorse-toolchain/blob/96a8bb7a419851396835f0f568bc8070c1dd18b7/logic/context-sensitivity/transactional_shrinking_context.dl) track procedure calls and returns. Here, the live EVM return words distinguish the block contexts before computing candidate joins. Each local lowering supplies a simulation for the actual parsed language, including observable interactions and gas. TAC construction alone does not establish that contract.

The separation of a graph node from a structured continuation follows [Ramsey, Beyond Relooper (ICFP 2022)](https://www.cs.tufts.edu/~nr/pubs/relooper.pdf). This implementation constructs loops and tuple-valued joins directly in the typed message language.

[Shrnkr](https://sifislag.github.io/assets/papers/shrnkr-full.pdf) motivated trimming repeated return contexts. [Esuer](https://arxiv.org/abs/2505.14437) studies which stack values distinguish reuse. This implementation uses an explicit live return-label abstraction, a bounded graph and a separate local proof for each proposed simplification. It implements neither tool's full analysis.

The ABI pass follows the relative-offset and consumption patterns in [SigRec](https://arxiv.org/abs/2305.07067) and the upstream [array](https://github.com/nevillegrech/gigahorse-toolchain/blob/96a8bb7a419851396835f0f568bc8070c1dd18b7/clientlib/memory_modeling/arrays.dl) and [record](https://github.com/nevillegrech/gigahorse-toolchain/blob/96a8bb7a419851396835f0f568bc8070c1dd18b7/clientlib/memory_modeling/structs.dl) rules. The byte-image pass draws on [memory splitting](https://cnandi.com/docs/oopsla24-cr.pdf), [needless-write analysis](https://arxiv.org/abs/2301.04757) and [heap alias analysis](https://costa.fdi.ucm.es/papers/costa/AlbertCGRR25.pdf). We keep partial overlaps and require a proven range or an exact alias for forwarding. [Storage layout recovery](https://arxiv.org/abs/2503.20690) addresses a different address space. We do not infer that a storage model applies to transient byte buffers.

### Gigahorse reproduction

We ran the same 21,943-byte Router02 fixture with [Gigahorse](https://yanniss.github.io/gigahorse-icse19.pdf) at `96a8bb7a419851396835f0f568bc8070c1dd18b7`, the pinned Soufflé addon, 64-bit Soufflé 2.4.1 and two OpenMP threads. With the upstream dependencies installed, set `ROUTER` to the absolute path of `Tests/Fixtures/router02.hex` and run in the toolchain checkout.

```sh
git submodule update --init --recursive
make -C souffle-addon WORD_SIZE=64 -j2 libsoufflenum.so
OMP_NUM_THREADS=2 python3 gigahorse.py -j 1 -T 90 -C clients/visualizeout.py -w /tmp/gh-router -r /tmp/gh-results.json "$ROUTER"
```

The input file and Gigahorse working copy had SHA-256 `873d992dbe66ae18fadd79e654f58b30fb65b75b6fc4ac1bfc4019f19281feae`. The tool reported 814 reachable blocks in TAC, 53 functions, 3,099 reachable block/context pairs and zero missing TAC edges. Its separate stage measurements were 3.82 s for decompilation, 3.81 s for inlining and 0.12 s for the client. These figures describe a single run of different output stages. They do not benchmark production of a checked language document. Its own metrics count 69 unmodeled MLOADs and 130 unmodeled MSTOREs. The formal language's builder assignments count expanded occurrences, so the two sets of numbers have different denominators.

## Construction limits

The planner keeps up to 32,768 block contexts. Beyond 160 words it sends new edges to its sink. Losing a hint cannot authorize a transfer. The primary search starts with `min 262144 (max 4096 (32 * sourceBytes))` units of output budget. Both arms consume budget. An extra grouped fixed price is smaller than another attribute, so the estimate discounts half a unit per eligible adjacent charge, rounded down for each subtree. Actual instruction occurrences are counted separately. The fixed parser still enforces its own limits.

A second counter starts at `min 1200000 (max 32768 (512 * sourceBytes))` and includes failed proposals. A normal step costs one unit plus one per 16 live words. A PUSH, DUP, SWAP or POP has the smaller depth surcharge of one per 64 words. Local recognizers also charge their checked steps. These counters guide construction. They place no bound on a source invocation or its number of transitions.

A direct internal call can push its return label below the arguments. A matching return layout can keep the caller's unchanged operands in scope and pass up to four result words. Each arrival verifies the layout and every captured operand. When many return contexts compete with few joins or the live stack approaches the graph limit, the planner first gives the ordinary layout a smaller search, then tries explicit call returns. Each of these searches has at most 65,536 output units and 393,216 work units. Failure of both preserves the full search.

For a successful primary tree the planner can consider a shared return in any of these cases.

| Trigger | Required expansion |
|---|---|
| More than 131,072 instruction occurrences | Any size |
| More than 32,768 output units | Over four occurrences per source byte |
| More than 24,576 output units | Over six occurrences per source byte |

The optional search spends at most three times the first tree's estimated weight, subject to the 393,216-unit limit. A failed primary search that exhausts its output budget can also retry with explicit call returns. When the graph already tried both layouts at the smaller staged budget, it keeps the result of the full primary search without repeating the smaller one.

A helper may branch before reaching its saved return. If a compact plan still uses more than 16,384 output units and more than four occurrences per source byte, the planner can inspect the first 17 live operands at a conditional. It requires an actual jump label immediately following a JUMP, a matching continuation key for the result and suffix, and a fresh layout that every arrival proves. This alternative uses at most 32,768 output units and 65,536 remaining work units. Optional replacement of an already completed tree requires less than three quarters of its estimated weight. [Block.selectShorter_spec](Decompiler/High/Flow/Compile.lean) additionally requires a strict decrease in the byte lengths of both texts on the region's document. Publication still validates the full, profiled result.

A separate computed-jump retry has at most 65,536 output units and 196,608 work units. All successful paths through [analyze](Decompiler/High/Flow/Compile.lean) produce the same kind of region certificate. Each attempt has its own counters. Wall-clock limits apply separately in the benchmark.

Unbounded target sets, recursive calls growing the live stack and expansion at shared helpers can still prevent a complete high-level document. The normal outcome then carries HIR and a structured recovery diagnostic. A host timeout is a separate measurement outcome and supplies no certificate.
