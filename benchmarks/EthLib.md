# EthLib 能否替换当前 EVM 模型

看一个子调用。它的第一条指令是 `PUSH0`，需要 2 Gas，实际只剩 1 Gas。
两套模型都报告 Gas 不足，但记录异常时用的状态不同。

| 观察位置 | 当前的 `evm-semantics` | Ethereum 的 EthLib |
|---|---:|---:|
| 执行 `PUSH0` 前 | 1 | 1 |
| 已停机子帧的 Gas 字段 | 1 | 0 |
| 普通调用向父帧交还的 Gas | 0 | 0 |
| 父帧得到的成功标志 | 0 | 0 |
| 父帧得到的返回数据 | 空 | 空 |

[当前模型的单步函数](https://github.com/evm-abstract-lab/evm-semantics/blob/65cdf23fd6287db4f0b8d6bcac3b6d6e0994d90c/EvmSemantics/EVM/StepF.lean#L1121-L1124)
遇到异常时保留指令前的余额。[恢复调用者](https://github.com/evm-abstract-lab/evm-semantics/blob/65cdf23fd6287db4f0b8d6bcac3b6d6e0994d90c/EvmSemantics/EVM/State.lean#L175-L181)
时，这笔余额不会交给父帧。EthLib 在
[`exceptionalHalt`](https://github.com/ethereum/EthLib/blob/696428fe85938ec7a8fad2466a993cefa99e7708/EthLib/Execution/Evm/Step.lean#L115-L122)
里把 Gas 耗尽。这个例子足以排除“停机子帧的 Gas 字段始终直接相等”这一假设。
它与 `REVERT` 不同，后者可以交还剩余 Gas 和回滚数据。

[两套实现的比较定理](EthLibFrames.lean)直接使用两边的执行函数。
`push0_comparison` 处理当前 PC 指向这条指令的运行帧。
`push0_message_comparison` 从无价值转移且未分派到预编译的普通消息进入，
包含 EthLib 的实际消息运行、回滚和恢复步骤。`raw_gas_differs` 对任意父帧余额构造
满足前提的两边状态并证明上述原始余额不等，同时证明父帧的这些观察一致。
这些构造没有要求某一笔链上交易能够到达所给状态。

## 补齐截断的 PUSH

两字节的程序 `61 01` 用 `PUSH2` 声明一个两字节常量，实际只剩 `01`。
上游的原始 `stepF` 会压入 1。我们使用的
[Osaka 适配](https://github.com/evm-abstract-lab/lean-evm-decompiler-base/blob/76e6e5af66ba1135ac304c12f71e1ce7498d57fc/DecompilerBase/Osaka.lean)
在右边补一个零字节，保留代码原样。最终压入的是 `01 00`，也就是 256。
EthLib 也得到 256，PC 前进到 3，扣除 3 Gas。

[截断指令证明](EthLibPush.lean)里，`push2_byte` 覆盖任意一个实际剩余字节，
还能直接比较适配前的原始栈顶。`truncated_push` 覆盖从 `PUSH1` 到 `PUSH32`
的每一种截断长度和所有实际剩余字节。起点是代码内匹配的普通运行帧，
两边共享代码、PC、数值栈和 Gas，栈至少有一个空位，Gas 至少为 3，
PC 加上指令宽度不发生 256 位回绕。结论包括整份数值栈、PC、余额、
代码和运行状态。`pair_exists` 给出了每种合法宽度、后缀和余额的实例。

## 已经可以互相核对的性质

[内存定理](EthLibMemory.lean)覆盖实际 `Fee.quote` 和两边的内存操作。

| 定理 | 量化范围 | 结论 |
|---|---|---|
| `price`、`expansion` | 任意初始活跃字数和任意多个 256 位起点、长度 | EthLib 逐段扩张的累计费用等于最终价格减初始价格，扩张字节数等于新增字数乘 32 |
| `memory`、`ranges` | 高级语言操作数已解析为 256 位值，基础成本与每字费率相同 | 单区间和双区间的完整报价、活跃字数和语言的容量检查结果一致 |
| `readPadded` | 任意字节串、起点、长度 | 两种越界读取返回相同的零填充结果 |
| `writeInside` | 写入范围已分配 | 两边写完后的整个字节串相等 |
| `writeCharged` | 初始物理长度等于活跃字数乘 32，长度与写入数据一致 | 按原范围扩张后逐位置读取相等，允许尾部已分配零字节数不同 |

例如 WETH9 的开头 `6060604052` 把十进制 96 放到偏移 64。
从空内存开始，最后一个被覆盖的字节是 95，内存变为 3 个活跃字。
扩张的 9 Gas 与 `MSTORE` 自身的 3 Gas 相加为 12。两次 `PUSH1` 另有各自的检查。
即使优化器直接算出了 96，省掉了后续读数，写入处的这次付款仍有可能失败。

## 保留现有 sound 契约还要证明什么

当前模型提供 [关系语义和可执行单步函数的双向证明](https://github.com/evm-abstract-lab/evm-semantics/blob/65cdf23fd6287db4f0b8d6bcac3b6d6e0994d90c/EvmSemantics/EVM/StepDeterminism.lean)。
[验收基础](https://github.com/evm-abstract-lab/lean-evm-decompiler-base/blob/76e6e5af66ba1135ac304c12f71e1ce7498d57fc/DecompilerBase/Formal/Equivalence.lean#L136-L147)
还要求进展、有限前缀、完整结果、无限执行、静默后缀和事件流对应。HIR 另有
[完整状态轨迹和后继要求](../SoundnessBase.md)。替换模型的工作包括以下三项。

1. **确定状态关系。** 对齐两边的执行环境、栈、PC、存储、活跃内存和 Gas 的观察时机。
   上面的异常需要同时保留出错前的状态和恢复父帧时的处理规则。
2. **逐步展开子调用。** EthLib 有 [普通指令的 `Step`](https://github.com/ethereum/EthLib/blob/696428fe85938ec7a8fad2466a993cefa99e7708/EthLib/Execution/Proofs/Evm/Logic/Reach.lean#L89-L102)
   和 [调用者视角的 `StepBy`](https://github.com/ethereum/EthLib/blob/696428fe85938ec7a8fad2466a993cefa99e7708/EthLib/Execution/Proofs/Evm/Logic/Message.lean#L47-L68)。
   `StepBy.child` 一步包含运行子消息和恢复调用者。要保留中间观察，可以用
   [`RunEvent` 和 `runFrameWith`](https://github.com/ethereum/EthLib/blob/696428fe85938ec7a8fad2466a993cefa99e7708/EthLib/Execution/Evm/Interpreter.lean#L226-L244)
   构造显式的子帧执行轨迹，再证明它与当前模型的暂停栈、回滚和恢复一一对应。
3. **重新闭合证明。** 还要覆盖创建、预编译、间接跳转、状态读取失败、异常和全部可达分支，
   对接到原始字节码及正式文件，再运行相同的独立验收。两边都通过一批测试向量无法推出这个结论。

因此当前使用 EthLib 做独立的局部证明。保留正式参考模型和现有验收命题。
这几条定理没有把两套完整 EVM 证明为等价，也没有把整笔交易、区块或共识规则引入反编译器。

## 在本机复核

项目使用 Lean 4.37.1。以下命令在反编译器根目录运行，脚本的路径参数指向已有的
[EthLib 仓库](https://github.com/ethereum/EthLib/tree/696428fe85938ec7a8fad2466a993cefa99e7708)路径。该仓库需要包含提交
`696428fe85938ec7a8fad2466a993cefa99e7708`，与当前检出的分支无关。

```sh
lake build decompile
lake env python3 -B benchmarks/check_ethlib.py /path/to/EthLib --fresh
```

[检查脚本](check_ethlib.py)从该提交读取所需模块，在临时目录里编译，
结束后移除临时文件。每份证明检查公理依赖，`--fresh` 再用独立内核重放。
`--memory-only` 只核对内存部分。用 `--jobs 2` 选择构建并发数。

日常构建、反编译命令和网站没有导入这些模块。运行一次检查要付出额外编译和
证明重放时间，普通请求不运行第二套 EVM。将来若把 EthLib 当作生产解释器，
需要重新比较两边在同一组程序上的时延、内存和输出。
