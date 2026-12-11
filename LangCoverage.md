# Complete language documents

`Decompiler.High.producer` retains the closed-value and short dispatcher rules. The additional producer follows reachable bytecode with explicit stack operands. A PUSH introduces a literal; DUP and SWAP change operand names; operations that read the message, memory or storage create a lexical binding. The rule for JUMPI follows one edge for a known condition and proves both continuations for an unknown condition. A taken jump must land at an actual JUMPDEST. A never-taken constant edge can have an invalid address. The compiler accounts for stack wiring and EXP at their execution positions.

Memory, storage, log and call rules reuse the world and call kernels from the HIR correctness proofs. A CALL-family primitive takes the original memory ranges. The child simulation relates states with the same active frame and corresponding suspended parents. It matches nested transitions and event batches up to resumption, including reentry and exceptional exits. The success bit and return data become values in the language program. The document carries the code image as data for code introspection. Top-frame control comes from the structured syntax. `Flow.startRegion` supplies the same independent public certificate as other producers.

A terminal instruction can precede an immutable payload or compiler metadata. The physical image and HIR remain complete in the artifact. Certified source rows are occurrences on recovered paths, and branches can have distinct occurrences of the same PC. Structured rows record the **Osaka base fee**. The actual cost of memory expansion, cold accesses and calls is computed by the primitive at runtime. The CLI's `verify-text` binds the entire document to external source bytes and `verify` also replays the navigation fields.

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
  --limit 256 --seed lang-coverage-v1 --workers 4 --verify-text --out coverage.json
```

The input snapshot is the historical mainnet worklist labelled block 25,048,431 with 2,314,674 entries. Sampling orders its hashes by SHA-256 of the code hash concatenated with the seed. The 256-hash development sample has SHA-256 `d2118c6bd95b587e38d17d2bb54a9523cba911ac2616513cd7373438888f651a` over newline-joined hex hashes. The previous main at `6e3730bd` exported 0 complete documents on this sample. Counts apply to these unique runtimes. Addresses, selector counts, HIR-only listings and partially recovered prefixes have different denominators.

The same test on 512 other runtimes uses the independently selected seed `lang-coverage-holdout-v1`. Each native command has a separate 10-second timeout. Both samples include all failures in the denominator.

| Sample | Main | This producer, replayed | HIR only | Timeout | Successful formal generation p50 / p95 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Development | 0/256 | 195/256 (76.17%) | 61 | 0 | 63 / 491 ms |
| Holdout | 0/512 | 415/512 (81.05%) | 96 | 1 | 62 / 330 ms |

The [measurement record](benchmarks/structured-lang-coverage.json) includes both hash-list digests and the maximum observed successful times. WETH9 is covered, including state updates and loop exits. Router02 still encounters crossing loop continuations. These rates measure complete formal documents. Dynamic memory windows can remain in a successful document. An empty return or revert already becomes a byte literal at any offset, including a symbolic offset.

## Research and implementation

The compiler propagates stack aliases and return addresses through physical transfers, an approach used to recover explicit operands in [Gigahorse (ICSE 2019)](https://yanniss.github.io/gigahorse-icse19.pdf). Its path key retains the physical PC and the abstract live stack, including distinct literal return destinations. This addresses the ambiguity of legacy internal returns described in [Elipmoc (OOPSLA 2022)](https://www.nevillegrech.com/assets/pdf/elipmoc-oopsla22.pdf). Each local lowering supplies a simulation for the actual parsed language, including observable interactions and gas. TAC construction alone does not establish that contract.

The separation of a graph node from a structured continuation follows [Ramsey, Beyond Relooper (ICFP 2022)](https://www.cs.tufts.edu/~nr/pubs/relooper.pdf). This implementation constructs loops and tuple-valued joins directly in the typed message language.

The current bounds and unsupported control-flow cases are recorded as HIR-only diagnostics. The finite compiler budget limits construction of the syntax tree. It imposes no bound on the message's gas, input data, child depth or runtime transitions.
