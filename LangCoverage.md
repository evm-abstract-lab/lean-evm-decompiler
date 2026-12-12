# Complete language documents

`Decompiler.High.producer` retains the closed-value and short dispatcher rules. The additional producer follows reachable bytecode with explicit stack operands. A PUSH introduces a literal. DUP and SWAP change operand names. Operations that read the message, memory or storage create a lexical binding. The rule for JUMPI follows one edge for a known condition and proves both continuations for an unknown condition. A taken jump must land at an actual JUMPDEST. A never-taken constant edge can have an invalid address. The compiler accounts for stack wiring and EXP at their execution positions.

Memory, storage, log and call rules reuse the world and call kernels from the HIR correctness proofs. A CALL-family primitive can take typed input and output views of the shared byte builder. The child simulation relates states with the same active frame and corresponding suspended parents. It matches nested transitions and event batches up to resumption, including reentry and exceptional exits. The success bit and return data become values in the language program. The document carries the code image as data for code introspection. Top-frame control comes from the structured syntax. `Flow.startRegion` supplies the same independent public certificate as other producers.

A terminal instruction can precede an immutable payload or compiler metadata. The physical image and HIR remain complete in the artifact. Certified source rows are occurrences on recovered paths, and branches can have distinct occurrences of the same PC. Structured rows record the **Osaka base fee**. Ordered resource annotations and typed effects compute expansion, cold accesses and call costs at runtime. The CLI's `verify-text` binds the entire document to external source bytes and `verify` also replays the navigation fields.

## Loops and shared continuations

At a recurrent JUMPDEST, the producer computes a layout for the incoming operands. Known internal return destinations stay distinct. Other words are loop-carried values. Each iteration captures the next words in a tuple and performs the parallel assignment before continuing. The JUMPDEST is charged on every visit, including the last visit that runs out of gas. The simulation closes a backedge coinductively over all invocations.

A conditional can return a tuple into one shared continuation. Postdominators from the HIR graph propose its physical entry. The source proof checks each incoming stack, all intervening effects and the continuation itself. A branch that exits the message early has no obligation to reach the join. Crossing an enclosing continuation can invalidate a proposed join.

Context-sensitive graph construction distinguishes the live return destinations on the operand stack at a block entry. It computes postdominators over the resulting block contexts and retries a conflicting join with that site excluded. Loop exits carry their values in typed `break` expressions. To keep a long basic block flat, the producer puts each wiring checkpoint on the first evaluated operand wherever entering the enclosing statement is a silent step.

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

The two additional samples have 512 runtimes each. All 1,280 runtime hashes are distinct. Use seeds `lang-coverage-holdout-v1` and `lang-coverage-validation-v2` to reproduce them. Each export and its separate CLI replay has a 10-second timeout.

| Sample | Previous producer at `7d79ae17` | Byte-value producer, replayed | HIR only | Timeouts | Successful formal generation p50 / p95 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Development | 195/256 | 208/256 (81.25%) | 48 | 0 | 64.5 / 1,467 ms |
| Holdout | 415/512 | 434/512 (84.77%) | 78 | 0 | 69 / 979 ms |
| Validation | 411/512 | 432/512 (84.38%) | 80 | 0 | 65 / 1,490 ms |

Across the 1,024 non-development runtimes, 866 (84.57%) exported and replayed. Every previously successful runtime remained covered. Much of the gain came from admitting larger, already reconstructed programs at the parsing boundary. The highest time for a formal invocation across all 1,280 inputs was 3.024 seconds. Timings depend on the host. See the [measurement record](benchmarks/structured-lang-coverage.json) for the sample digests, timing boundaries and residual diagnostics.

WETH9 exported an 85,638-byte canonical program in 84 ms. Replay against its original runtime took 71 ms. Router02 reported crossing continuations at PC 17529 in 371 ms. Its HIR reading took 8.727 s and its HIR-only JSON artifact took 3.337 s.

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

The current bounds and unsupported control-flow cases are recorded as HIR-only diagnostics. The finite compiler budget limits construction of the syntax tree. It imposes no bound on the message's gas, input data, child depth or runtime transitions.
