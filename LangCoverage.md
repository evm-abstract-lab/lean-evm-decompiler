# Complete language documents

`Decompiler.High.producer` retains the closed-value and short dispatcher rules. The additional producer follows reachable bytecode with explicit stack operands. A PUSH introduces a literal. DUP and SWAP change operand names. Operations that read the message, memory or storage create a lexical binding. The rule for JUMPI follows one edge for a known condition and proves both continuations for an unknown condition. A taken jump must land at an actual JUMPDEST. A never-taken constant edge can have an invalid address. The compiler accounts for stack wiring and EXP at their execution positions.

Memory, storage, log and call rules reuse the world and call kernels from the HIR correctness proofs. A CALL-family primitive can take typed input and output views of the shared byte builder. The child simulation relates states with the same active frame and corresponding suspended parents. It matches nested transitions and event batches up to resumption, including reentry and exceptional exits. The success bit and return data become values in the language program. The document carries the code image as data for code introspection. Top-frame control comes from the structured syntax. `Flow.startRegion` supplies the same independent public certificate as other producers.

A terminal instruction can precede an immutable payload or compiler metadata. The physical image and HIR remain complete in the artifact. Certified source rows are occurrences on recovered paths, and branches can have distinct occurrences of the same PC. Structured rows record the **Osaka base fee**. Ordered resource annotations and typed effects compute expansion, cold accesses and call costs at runtime. The CLI's `verify-text` binds the entire document to external source bytes and `verify` also replays the navigation fields.

## Loops and shared continuations

At a recurrent JUMPDEST, the producer computes a layout for the incoming operands. Known internal return destinations stay distinct. Other words are loop-carried values. Each iteration captures the next words in a tuple and performs the parallel assignment before continuing. The JUMPDEST is charged on every visit, including the last visit that runs out of gas. The simulation closes a backedge coinductively over all invocations.

The producer builds a context graph before it emits either arm of a conditional. A block key includes its physical offset, operand count and live return labels. A shared tuple turns ordinary operands into parameters. The graph consequently drops first-visit data constants at that boundary. Using one caller's data to discard an edge would leave the other caller without a join.

An edge back to a dominating header identifies a natural loop. The planner walks backwards from its latches, then follows normal postdominators to the first continuation outside the loop. A loop constructing a revert payload can have no successful path. A unique departing edge at its header can still supply a candidate. When nested loops compete for an exit, retrying without the conflicting inner exit lets the enclosing loop claim it. All proposals remain subject to the incoming layout and open-region proofs. Disjoint ranges of local names are proven fresh by their endpoints.

A conditional only needs a shared tuple where multiple paths meet. When one arm demonstrably terminates, the other arm can use the original locals directly. For example, `346007575f5ffd5b00` prints as

```text
let x0 = evm.callvalue();
unless (x0 != 0) {
    revert hex""
};
stop
```

The parser restores the empty unit arm. A proof with no return port on the failing arm justifies the separate continuation, including failure to pay for the original conditional.

## Recovered transfers and effects

- An alias retained across an ISZERO branch is exactly zero on the taken edge. A later test of a call's status can discard the impossible decoding path. The graph and producer both use this distinction.
- For small code tables indexed by a nonzero modulus of at most 16, the compiler covers every remainder. It can recover two-byte entries even when the preceding 30 bytes in the shared builder are unknown. Nonzero high bytes would put the target outside the image for a program of at most 65,536 bytes. The document keeps that exceptional alternative and the original charges.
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

Each row uses a disjoint set of runtime hashes. The baseline is `d61a6d69`. The measured producer is `1fd06072`. The original holdout and validation sets now guide development. The independent sample used a new seed and was scored separately. The [measurement record](benchmarks/structured-lang-coverage.json) contains the hash digests and failure breakdown.

| Sample | Seed | Before | Replayed | HIR only | Export p50 / p95 / max (ms) | Replay p50 / p95 / max (ms) |
|---|---|---:|---:|---:|---:|---:|
| Development | `lang-coverage-v1` | 208/256 | 250/256 | 6 | 71.5 / 982 / 4,201 | 74 / 885 / 4,341 |
| Holdout | `lang-coverage-holdout-v1` | 434/512 | 504/512 | 8 | 82 / 1,297 / 7,204 | 82.5 / 1,215 / 9,157 |
| Validation | `lang-coverage-validation-v2` | 432/512 | 506/512 | 6 | 67.5 / 1,221 / 5,679 | 67 / 1,161 / 5,566 |
| Independent | `lang-structured-next-holdout-v1` | 438/512 | 506/512 | 6 | 68.5 / 1,142 / 5,425 | 69 / 1,152 / 5,551 |

The original 1,024 runtimes improved from 866 (84.57%) to **1,010 (98.63%)**. The new sample went from 438 to **506 of 512 (98.83%)**. All previous successes still replayed. Across all 1,792 inputs the maximum export time was 7,204 ms. No invocation timed out and no exported document contained a raw frame-memory application. The CLI runs in a fresh process per command. The ten-second timeout applies separately to generation and replay.

For the same 866 previously successful inputs, p95 generation time went from 1,129 to 660 ms. Total generation time on this subset went from 191.5 to 147.6 seconds. Including all 1,024 attempts, generation time summed across processes rose from 244.5 to 285.9 seconds. The newly exported large contracts account for much of the extra work. The earlier timing report and this run used the same input hashes at different times and host loads.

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

The earlier compiler stopped at PC 17529 after proposing a continuation inside the array loop. On this build, three cold-process runs of the 21,943-byte fixture produced identical output. Median export time was **1,235 ms**, text replay 1,171 ms and full JSON generation 3,293 ms. Full artifact replay with the source supplied separately took 4,757 ms. WETH9 exported in 135 ms at the median.

The Router document has 1,969,609 bytes and its reading has 1,476,411 bytes. Its 45,000 certificate rows map to 10,743 distinct physical offsets. Internal helpers can have many occurrences. The reading contains 56 loop occurrences and 2,457 explicit byte-builder edits. Whole-program acceptance does not recover Solidity names, ABI types or storage declarations. A large shared builder remains a readability limitation.

To measure the separate interpretation boundary, run these commands in the pinned language checkout with the exported file. The sample world is local and has no external accounts.

```sh
lake env lean --run LangMain.lean run 1000000 ad5c4648 < router.evm
lake env lean --run LangMain.lean run 1000000 c45a0155 < router.evm
```

The two invocations returned the encoded WETH and factory addresses, respectively. These are execution examples. The producer's separate source theorem covers the other inputs.

## Byte-value recovery

The language handles data as immutable bytes. A whole-value assignment to the shared builder is explicit. A zero-length exit produces empty bytes. When a preceding word write covers every returned byte, the proof reads the required part of the encoded value directly. For example `346040526002605efd` becomes

```text
let x0 = evm.callvalue();
revert slice_zero_padded(pack_bytes<uint256>(x0), 30, 2)
```

The proof checks the physical pushes, the entire interval using natural offsets and the ordered gas schedule. Reading one byte past a write can expose older data. For overlapping or partially known windows the producer uses the shared builder. For example `345f5260206001f3` reads 32 bytes starting at byte 1.

```text
mut buffer = hex"";
let x0 = evm.callvalue();
buffer = overlay(buffer, 0, pack_bytes<uint256>(x0));
return slice_zero_padded(buffer, 1, 32)
```

`ByteValues.lean` connects the independent byte expressions to source bytes. Reads and hashing use explicit slices. A copy captures its source before replacing the builder, including when the ranges overlap. Return data uses a strict `slice`. The original bounds check runs before expansion and proves that this slice is defined even for a zero-length request. Calldata, code and the byte builder use `slice_zero_padded`. Reading external code preserves the cold fee and subsequent account warming. `resource.paid_words()` exposes the expansion high-water mark even when a read has grown the paid range without writing a byte.

The short-guard producer folds the initializer into its two proven continuations. The physical initializer is still available through its gas checkpoints. Typed views for calls and logs remain explicit when the output and later reads can overlap.

## Research and implementation

The compiler propagates stack aliases and return addresses through physical transfers, an approach used to recover explicit operands in [Gigahorse (ICSE 2019)](https://yanniss.github.io/gigahorse-icse19.pdf). Its path key retains the physical PC and the abstract live stack, including distinct literal return destinations. This addresses the ambiguity of legacy internal returns described in [Elipmoc (OOPSLA 2022)](https://www.nevillegrech.com/assets/pdf/elipmoc-oopsla22.pdf). The [upstream transaction-sensitive context rules](https://github.com/nevillegrech/gigahorse-toolchain/blob/96a8bb7a419851396835f0f568bc8070c1dd18b7/logic/context-sensitivity/transactional_shrinking_context.dl) track procedure calls and returns. Here, the live EVM return words distinguish the block contexts before computing candidate joins. Each local lowering supplies a simulation for the actual parsed language, including observable interactions and gas. TAC construction alone does not establish that contract.

The separation of a graph node from a structured continuation follows [Ramsey, Beyond Relooper (ICFP 2022)](https://www.cs.tufts.edu/~nr/pubs/relooper.pdf). This implementation constructs loops and tuple-valued joins directly in the typed message language.

[Shrnkr](https://sifislag.github.io/assets/papers/shrnkr-full.pdf) motivated trimming repeated return contexts. [Esuer](https://arxiv.org/abs/2505.14437) studies which stack values distinguish reuse. This implementation uses an explicit live return-label abstraction, a bounded graph and a separate local proof for each proposed simplification. It implements neither tool's full analysis.

### Gigahorse reproduction

We ran the same 21,943-byte Router02 fixture with [Gigahorse](https://yanniss.github.io/gigahorse-icse19.pdf) at `96a8bb7a419851396835f0f568bc8070c1dd18b7`, the pinned Soufflé addon, 64-bit Soufflé 2.4.1 and two OpenMP threads. With the upstream dependencies installed, set `ROUTER` to the absolute path of `Tests/Fixtures/router02.hex` and run in the toolchain checkout.

```sh
git submodule update --init --recursive
make -C souffle-addon WORD_SIZE=64 -j2 libsoufflenum.so
OMP_NUM_THREADS=2 python3 gigahorse.py -j 1 -T 90 -C clients/visualizeout.py -w /tmp/gh-router -r /tmp/gh-results.json "$ROUTER"
```

The input file and Gigahorse working copy had SHA-256 `873d992dbe66ae18fadd79e654f58b30fb65b75b6fc4ac1bfc4019f19281feae`. The tool reported 814 reachable blocks in TAC, 53 functions, 3,099 reachable block/context pairs and zero missing TAC edges. Its separate stage measurements were 3.82 s for decompilation, 3.81 s for inlining and 0.12 s for the client. These figures describe a single run of different output stages. They do not benchmark production of a checked language document. Its own metrics count 69 unmodeled MLOADs and 130 unmodeled MSTOREs. The formal language's builder assignments count expanded occurrences, so the two sets of numbers have different denominators.

## Construction limits

The planner keeps up to 32,768 block contexts. Beyond 160 stack words the hint graph sends new edges to its sink. Losing a hint cannot authorize a transfer. The primary builder can emit at most 262,144 instruction occurrences and spends at most 1,200,000 weighted units, including unsuccessful proposals. Each group of eight live operands adds a unit per step. Small inputs have tighter limits.

A direct internal call often pushes its return label below the arguments. When the first tree grows beyond 131,072 occurrences or exhausts its output budget, a second plan uses that label and a matching incoming stack suffix as a potential shared continuation. It checks at most four result words in this heuristic. It gets at most 65,536 occurrences and 393,216 weighted units. An unsuccessful retry leaves the original outcome intact. On a previously failing case in the validation sample, this produced 45,200 mapped occurrences.

A measured stress run with three concurrent three-worker groups and a larger preliminary search budget hit one ten-second timeout per group. A separate experiment that cut every recognized internal call expanded Router02 and lost another previously exportable contract. The final benchmark uses a single three-worker group and the bounded retry. Each input batch was cached from the read-only database and its ordered hash digest checked against the matching baseline before replay. Its timings are measurements on this machine. The compiler budgets impose no bound on the message's gas, input data, child depth or runtime transitions.

Remaining challenges include large computed target sets, two-stage dispatch tables and repeated internal calls with different live return addresses. A sign proof stops repeated negation on the same path, but the surrounding function can still be too large to emit. The compiler preserves a HIR-only diagnostic when no complete proof fits.
