# 批量反编译

从本仓库运行 `lake build decompile` 即可构建原生 Lean worker。Linux 上的 `evm-corpus-runner` 负责从 DuckDB 读取和校验字节码、按代码哈希去重、调整并发并提交断点。每个常驻 worker 对每份输入执行一次 `decompile fullTrace`，随后调用网页和 CLI 使用的默认渲染器。

共享调度器的源码和协议测试由 Rust 仓库维护。这个仓库只固定兼容版本；升级时更新 `corpus-runner.rev`。使用 Nix 安装该提交的独立包：

```sh
nix profile install "github:evm-abstract-lab/evm-abstract-lab/$(cat corpus-runner.rev)#evm-corpus-runner"
```

也可以用 Cargo 安装同一提交，随后将 DuckDB CLI 加入 PATH。[共享调度器的代码与协议](https://github.com/evm-abstract-lab/evm-abstract-lab/tree/803cb38ad2986cf8162395d00eb5da5def9654d4/crates/evm-corpus-runner)

```sh
cargo install --locked --git https://github.com/evm-abstract-lab/evm-abstract-lab --rev "$(cat corpus-runner.rev)" evm-corpus-runner
```

## 在现有清单上运行

已有调度器时，将其加入 PATH。在 Lean 仓库根目录执行：

```sh
lake build decompile
export DB="$HOME/revert-census/25048431-rust/worklist.duckdb"
evm-corpus-runner --database "$DB" \
  --worker-executable "$PWD/.lake/build/bin/decompile" \
  --output "$HOME/revert-census/lean-osaka-v2" --repl
```

默认以半载开始。可输入 `cores 12` 来指定核心数，也可输入 `half`、`full`、`status` 或 `quit`。重新执行同一命令会复用已提交分组。若仅取样，可加 `--limit 128` 并使用新的输出目录。默认策略为 `dispatcher`，要单独比较另一种策略，可加 `--worker-options '{"strategy":"code-duplication"}'` 并为该实验指定另一个结果目录。

在 CPU 编号为 0–63 的机器上，可以用 `taskset -c 32-63 evm-corpus-runner` 启动上述命令，并加上 `--cores 32`。这样即使在 REPL 内输入 `full`，整个进程树也只会使用这 32 个核心。

`--memory-mib` 指定每个 worker 的地址空间上限，`--timeout-seconds` 指定每份输入的时限。无人值守的多档内存测试可以把 `--repl` 换成 `--memory-ladder tiers.json`，例如 `[{"memory_mib":512,"jobs":4},{"memory_mib":2048,"jobs":2}]`。后续档位只重跑资源失败。单份超时或进程异常会记录字节码和原因，后续输入可以继续运行。

worker 启动时采用受限线程栈，批量并行由外层进程池提供。若遇到 Lean panic，worker 会退出并留下标准错误，父进程保存该份输入。

## 读结果

`summary.json` 中的 `succeeded` 表示完成了反编译和渲染。`metrics` 是已完成输入的计数器之和，`metric_examples` 保留有该现象的样本哈希及其断点文件。成功时不保存整份伪代码。要查看一个样本，可按哈希从原清单取出字节码，再用普通 `decompile --stdin` 查看。

| 指标 | 计数对象 |
|---|---|
| `admitted_graph_contracts`、`whole_program_fallback_contracts` | 成功输入中采用结构化 DSL、或整份退回原始字节码形式的合约数 |
| `region_guards`、`region_pre_loop`、`region_post_loop` | DSL 中恢复的守卫、前测和后测循环 |
| `residual_jump_contracts` | 默认阅读视图中出现受检目标或残留动态跳转语法、或原始 JUMP/JUMPI 指令的合约数 |
| `listing_checked_or_residual_jumps`、`listing_raw_jump_opcodes` | 默认阅读视图中带相应跳转语法的行数，同一处代码可能展示多次 |

例如，通过 calldata 决定跳转地址的程序可以完成渲染，同时计入 `residual_jump_contracts`。每份结果所用的执行模型是 Osaka。字节码到可执行 DSL 的 soundness 由对任意输入成立的主定理给出；这些批测指标衡量运行情况和恢复质量。[主定理](Decompiler/Soundness.lean)
