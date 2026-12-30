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

## 静态调用里的 LOG 为什么报不同的错

下列程序把一个 32 字节的值写到偏移 97，再用相同的区间发出 `LOG0`。

```text
3460615260206061a000
```

写入区间是 `[97,129)`，需要 5 个内存词。执行到 PC 8 之前已经花掉 29 Gas。
`LOG0` 的基础费为 375，数据费为 256，原写入已付清内存扩张费用。
在允许记录日志的普通调用里，给这段程序 659 Gas 会耗尽，660 Gas 刚好够用。
静态帧禁止记录日志。再加上费用不足时，两套实现检查的先后顺序决定了报告的原因。

| 初始 Gas | 本仓库固定的 Osaka 解释器 | EthLib 的 Fusaka 解释器 |
|---|---|---|
| 29 到 403 | Gas 不足 | Gas 不足 |
| 404 到 659 | 静态写入违规 | Gas 不足 |
| 660 或更多 | 静态写入违规 | 静态写入违规 |

表格只列能走到这条 `LOG0` 的余额。[固定解释器](https://github.com/evm-abstract-lab/evm-semantics/blob/65cdf23fd6287db4f0b8d6bcac3b6d6e0994d90c/EvmSemantics/EVM/StepF.lean#L649-L665)
在基础费之后检查静态限制。[EthLib](https://github.com/ethereum/EthLib/blob/696428fe85938ec7a8fad2466a993cefa99e7708/EthLib/Execution/Evm/Instructions/LogData.lean#L42-L59)
在完整费用之后检查。同一帧的两种失败都会阻止这条日志产生。

[静态日志证明](EthLibLog.lean)从当前的日志指令开始，直接使用 `Osaka.next` 和
EthLib 的 `step`。前提包括普通字节码执行、两个静态帧、相同代码位置和余额、
完整的栈操作数以及一致的内存计费起点。结论覆盖 `LOG0` 到 `LOG4`。

- `Matching.price` 证明两边算出的完整费用相同，计入主题、数据和内存扩张。
  `Matching.different` 和 `Matching.agree` 确定失败原因何时不同。
  从基础费起，到完整费用之前的每一个整数余额都落在差异区间内。
- `Matching.paid_gap` 证明已付费区间的差异宽度正好是字节数的 8 倍。
  一个字节对应 8 个余额，一个整词对应 256 个。改变主题数会同时移动两个端点。
- `Matching.resume` 让两个普通调用者继续执行。两边都得到零成功标志和空返回数据，
  子帧都不返还 Gas。固定模型的异常子帧保留失败指令开始时的余额，
  EthLib 的异常子帧余额为零。
- `framePair` 为各主题数、合法栈后缀、任意余额和合适的内存图像构造满足前提的帧。
  `log0_gap` 从示例中的 `LOG0` 开始，证明两个端点是 375 和 631。
  把前面执行过的 29 Gas 加回去就得到表格中的 404 和 660。

这些定理没有假设两个错误标签可以合并，也没有证明任一构造状态都能从完整交易抵达。
替换模型时需要明确保留哪个观察时刻和错误标签。

### 用 EELS 复核导出的日志

[原生检查器](LogReplay.lean)解析 CLI 生成的两份正式文件，执行固定语言的
`Document.runChecked`，再用 `Document.step` 查看每次实际走到日志操作时的
费用、内存词数和已记录日志数。[对照程序](compare_logs.py)还会运行
[EELS 2.20.0 的 Osaka 解释器](https://github.com/ethereum/execution-specs/blob/v2.20.0/src/ethereum/forks/osaka/vm/instructions/log.py#L45-L78)，
逐条检查地址、主题次序、数据、回滚前的日志和最终保留的日志。
这组实验独立于上面的 EthLib 定理。它从消息入口执行，覆盖真实导出、解析和执行的连接处。

在仓库根目录中使用 Python 3.12 和已安装 `ethereum-execution==2.20.0` 的环境。
`--output` 可省略。指定时请使用尚不存在的文件，报告会包含程序、调用输入、
每个程序的差异区间、样例和轨迹摘要。

```sh
lake build decompile log_replay
python3.12 -B benchmarks/compare_logs.py --output log-observations.json
```

输入覆盖 92 个合成程序。82 个直接用打包后的值写日志，6 个多日志程序只转发
最末次写入，另 4 个保留内存视图作为对照。普通帧和静态帧从 0 Gas 逐一测试到
正常路径所需总额加 2。三个额外上下文测试各费用边界及其相邻值，包含不同的
代码地址和执行地址。所有消息都关闭前置价值转移，未执行交易固有费用和区块结算。

首次完整运行比较了 295,733 个输入。原始 Lean Osaka 执行与 184 份正式文件的
591,466 次执行在所查字段上全部一致。Lean 和 EELS 的 3,503,938 个指令起点
也逐一对上了 PC、余额、活跃内存词数和已有日志数。17,818 条日志的字段和顺序
全部相符，其中 16,690 条随消息失败或回退撤销，1,128 条最终保留。

| 分开统计的观察 | 输入数 | 差异 |
|---|---:|---|
| 失败原因 | 11,902 | Lean 报静态写入违规，EELS 报 Gas 不足 |
| 两边都报静态违规时的余额 | 12,657 | EELS 在抛出异常前已扣除完整日志费用 |
| 异常终态余额 | 289,233 | EELS 清零，Lean 保留失败指令开始时的非零余额 |
| 静态违规时的活跃内存 | 6 | 两个保留视图的对照程序在 EELS 中多扩张了一个词 |
| `STOP` 后的游标 | 1,032 | EELS 向前移动一个字节，最后实际执行的指令相同 |

各行可以重叠。以 `value32_p97_t0` 为例，报告中的 `staticCauseDifferences`
恰好是 `[[404, 659]]`，两个端点都包含在内。`three_revert` 的 `full` 输入在
3,995 Gas 下先后发出 `LOG4`、`LOG0`、`LOG2`，回退后没有保留任何日志。

## 从 RETURN 和 REVERT 一直看到父帧

设子帧已有 1 个活跃内存字，请求从偏移 31 取出 3 字节。最后一个字节位于 33，
内存需扩张到 2 个字，增量费用是 3 Gas。若偏移 31 的字节是 `ab`，扩张后的两个字节
都是零。父帧原有 40 Gas，预留了 2 字节的输出区间，原内容为 `cc dd`。

| 子指令 | 指令前 Gas | 父栈新增值 | 父帧 Gas | 完整返回数据 | 父帧输出区间 |
| --- | ---: | ---: | ---: | --- | --- |
| `RETURN` | 5 | 1 | 42 | `ab 00 00` | `ab 00` |
| `REVERT` | 5 | 0 | 42 | `ab 00 00` | `ab 00` |
| 任一指令 | 3 | 取决于指令 | 40 | `ab 00 00` | `ab 00` |
| 任一指令 | 2 | 0 | 40 | 空 | `cc dd` |
| 任一指令，栈不足两个字 | 5 | 0 | 40 | 空 | `cc dd` |

最后两行都会让父帧收到失败标志。倒数第二行是内存扩张费付不起，最后一行是栈下溢。
在这两行，当前模型的原始子帧分别保留 2 和 5 Gas，EthLib 都记录 0。另一个容易混淆
的地方是返回数据和写回区间。表中成功付费时，`RETURNDATASIZE` 能看到 3 字节，预留
的缓冲区只收到前 2 字节。预留区间更长时，多出的部分保留原来的字节。

下列证明针对实际执行函数。表格只选取几个数值说明结论。

- [`AtExit.close`](EthLibExit.lean) 从即将执行任一指令的普通字节码帧开始。两边的源码、
  指令位置、栈、Gas、活跃内存长度和逐字节读数相同。允许物理数组含有不同数量的尾部零字节。
  Lean 核对解码、取栈、扩张费用、补零读取和停机类别。栈深可以是 0 到 1024，
  Gas 可以是任意自然数。两边分别执行 `Osaka.next` 和 EthLib 的 `runFrame`。
- [`resume`](EthLibResume.lean) 从对应的挂起父帧和已结束的子帧开始。对于正常结束或回滚，
  这条引理要求两边子帧提供相同的剩余 Gas 和数据。异常可以保留不同的原始余额。
  引理核对 `Osaka.next` 和 EthLib 的 `rollbackOnError`、`resumeCall`。
- [`AtExit.returnToParent`](EthLibExit.lean) 将两步连起来。前一条子帧证明给出后一条恢复
  引理需要的结果。父帧在调用前已为输出区间付费，有空间压入一个结果，存好的继续执行位置
  与 EthLib 前进一个字节后的 PC 对应。结论覆盖父帧的整个栈、PC、Gas、完整返回数据、
  活跃内存长度，以及每个地址的内存字节。子帧的输出和父帧的窗口可以有不同的起点和长度。
  零长度允许任意起点。
- [`framePair`](EthLibExit.lean) 为任意合法栈、Gas 余额和符合容量条件的内存构造满足前提的
  一对子帧和挂起的父帧。这能检查前提是否可以同时成立。构造不要求一笔交易能到达这些帧。

这些证明从子帧的最后一条指令开始。进入子调用之前的指令、调用中间的事件、账户、
存储、日志、子状态和创建路径仍需分别建立对应关系。

## 补齐截断的 PUSH

两字节的程序 `61 01` 用 `PUSH2` 声明一个两字节常量，实际只剩 `01`。
上游的原始 `stepF` 会压入 1。我们使用的
[Osaka 适配](https://github.com/evm-abstract-lab/lean-evm-decompiler-base/blob/8746fcbd7f7506ef710d729a4108df5e3eca828e/DecompilerBase/Osaka.lean)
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
| `windowCovered`、`zeroGrowth` | 任意已对齐内存上的非空付费区间，任意长度的补零扩张 | 扩张后区间完整落在内存内，单独扩张不改变任何零填充读数 |
| `writeCharged` | 初始物理长度等于活跃字数乘 32，长度与写入数据一致 | 按原范围扩张后逐位置读取相等，允许尾部已分配零字节数不同 |

例如 WETH9 的开头 `6060604052` 把十进制 96 放到偏移 64。
从空内存开始，最后一个被覆盖的字节是 95，内存变为 3 个活跃字。
扩张的 9 Gas 与 `MSTORE` 自身的 3 Gas 相加为 12。两次 `PUSH1` 另有各自的检查。
即使优化器直接算出了 96，省掉了后续读数，写入处的这次付款仍有可能失败。

## 保留现有 sound 契约还要证明什么

当前模型提供 [关系语义和可执行单步函数的双向证明](https://github.com/evm-abstract-lab/evm-semantics/blob/65cdf23fd6287db4f0b8d6bcac3b6d6e0994d90c/EvmSemantics/EVM/StepDeterminism.lean)。
[验收基础](https://github.com/evm-abstract-lab/lean-evm-decompiler-base/blob/8746fcbd7f7506ef710d729a4108df5e3eca828e/DecompilerBase/Formal/Equivalence.lean#L136-L147)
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

## 用第三套实现检查示例

[示例驱动](CallWindows.lean)让两套 Lean 执行器分别生成观察值，
[独立对照程序](compare_call_windows.py)再运行 Ethereum 的
[Osaka 消息解释器](https://ethereum.github.io/execution-specs/src/ethereum/forks/osaka/vm/interpreter.py.html)。
Python 侧为每行执行两次。一遍只运行子程序，核对停机类型、输出和可交还的 Gas。
另一遍运行带有实际 `CALL` 的父程序，核对剩余 Gas、整个栈、完整返回数据、
调用指令后的相对 PC 和整块内存。构造栈和内存的费用另外预付，子调用的目标已预热，
不转移价值。父帧进入子调用后保留 40 Gas。测试只使用本地合成状态。

两种指令、四种读取区间、五种写回长度、三种栈深和 0 到 10 的 11 个 Gas 余额共
1,320 例。栈下溢 880 例，扩张费不足 90 例，正常返回和主动回滚各 175 例。
870 例的原始子帧余额不同。全部父帧检查结果一致。
这组有限样本核对示例数据和外部实现，证明范围由上面的 Lean 定理给出。

用 Python 3.12 安装 `ethereum-execution==2.20.0` 的独立环境可以复核，或使用以下命令。
`--call-windows` 写入一个新文件。普通复核不会生成 CSV。

```sh
lake env python3 -B benchmarks/check_ethlib.py /path/to/EthLib --call-windows calls.csv
uv run --no-project --python 3.12 --with ethereum-execution==2.20.0 python -B benchmarks/compare_call_windows.py calls.csv
```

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
