# Lean EVM Decompiler

默认命令从字节码生成一份有独立执行语义的高级程序。阅读正文保留计算，完整文件还保留每个资源检查点。只有能证明整份程序的行为时才会输出高级语言。对任意字节码仍可用 `--artifact` 查看完整轨迹保证下的高层中间表示（HIR）及反汇编。

```sh
lake build decompile
.lake/build/bin/decompile 60205f205f5260205ff3
```

```text
return evm.keccak256(bytes.zeros(32))
```

从 WETH9 的 `6060604052` 看[入口常量、内存读取和无用写入](ExecutableSimplification.md#为什么已知读数后还要检查写入)，
包括省去一条赋值后怎样保留它的内存扩张和 gas 检查。

[覆盖率、耗时与可读性](ExecutableSimplification.md#如何读基准结果) · [用自己的合约做对照](ExecutableSimplification.md#在自己的合约上比较两个版本) · [正式语言](https://github.com/evm-abstract-lab/lean-evm-lang) · [生成与证明](Decompiler/High.lean) · [核验命令](#正式文本与离线核验) · [可执行指令](https://github.com/evm-abstract-lab/lean-evm-ir)

| 目的 | 命令 |
|---|---|
| 阅读高级程序 | `decompile --file runtime.hex` |
| 导出带中文旁注的离线页面 | 见[独立阅读器](#独立阅读器) |
| 保存含计费的可执行文件 | `decompile --formal --file runtime.hex > program.evm` |
| 核对原始字节码与正式文件 | `decompile verify-text program.evm --source "$(cat runtime.hex)"` |
| 追踪选择器、参数读取和指令位置 | `decompile --artifact --file runtime.hex` |
| 逐字节核对规范 JSON 文件 | `decompile verify-exact program.json --source "$(cat runtime.hex)"` |
| 按输入顺序并发导出两份文本 | `decompile batch-lang --jobs 4 < runtimes.hex` |

表中 `decompile` 是构建得到的 `.lake/build/bin/decompile`。默认正文和 `--formal` 来自同一份高级程序。显式的 `--reading` 是另一套基于 HIR 的启发式分析视图，它的伪代码没有高级语言的文本等价定理。

## 阅读与核对简化结果

从[一个带参数的短例子](ExecutableSimplification.md)开始，可以追踪被内联的值、
汇合时省去的固定参数、显式缓冲区和函数调用。参数用途还会链接到对应运算。
原始类型无法唯一确定时，候选和执行保证分别展示。

以 Router02 的入口 `0x38ed1739` 为例，阅读器先展示 136 行的入口分支，
完整正文有 2,826 行。比较第 5 个头部字和时间戳的代码为

```text
let x21 = abi.head(4);
((evm.timestamp() <= x21) || revert f9(buffer));
```

如果该字小于当前时间戳，右边的短路分支会构造 `UniswapV2Router: EXPIRED`
并回滚。正文中的 `f9` 是这份程序局部的函数编号。多处失败分支可以调用同一段代码，
每次调用仍有自己的计费位置。全文中有 20 个 `while` 循环。
[从一段 22 字节的代码看循环条件和退出值](ExecutableSimplification.md#什么时候能把-loop-写成-while)，再读[实际调用点和循环](ExecutableSimplification.md#怎样从一个调用点读懂复制循环)，
可以看到整字复制、尾字处理和返回数据校验分别发生在哪里。

同一入口的 `let x54 = f3(buffer, x49, x25)` 从 `x25 + 32 + 32 × x49` 处
读取一个 32 字节的字。函数体保留越界补零的语义。全文的 48 处调用可以共享
这一种取数方式。随后 [排序函数返回的第三个结果](ExecutableSimplification.md#同一对值为什么只排一次序)
控制原来第二次排序的费用。两次排序之间的零地址检查仍能单独触发回滚。

WETH9 的入口 `0xa9059cbb` 在 219 行正文中占 14 行。沿着 `x8` 查看
`slot.mapping(3, x7)` 的两个读取点，检查用到 `x9`，写回用到 `x13`。
映射槽号可以复用。两次读都有可观察的存储访问事件，仍保留在原位置。

例如余额检查现在直接写作 `if (x9 < x6) { revert hex"" }`，余额不足时回滚。
条件语句统一使用 `if` 和可选的 `else`。遇到由多个检查组成的条件时，
[翻转证明](Decompiler/High/FlipGuard.lean)保留短路顺序和每个分支自己的收费。
已有正式文件应使用导出时的语言版本核验。升级时请从原始字节码重新生成文件和来源映射。

同一段代码可以服务于多个调用者。看[同一条 JUMP 怎样分别返回两个地址](ExecutableSimplification.md#同一条-jump-怎样回到两个不同的调用点)，
以及[为什么调用回写偏移差一字节就会影响跳转](ExecutableSimplification.md#调用的写回位置为什么差一个字节就会影响跳转)。
[进位产生的跳转目标](ExecutableSimplification.md#为什么跳转目标会多出一个地址)
展示两个相邻字怎样改变间接跳转的目的地。
[内存中的函数选择器](ExecutableSimplification.md#从内存里的四个字节找到入口)
还展示了如何从比较位置跳到对应的参数和程序段。

[本轮覆盖率和篇幅](ExecutableSimplification.md#条件语法统一后的覆盖率与篇幅)对照
`533a72d` 和 `6e9e466`。44,800 份主样本中，两版均有 44,500 份生成带证书的高级程序，
其余 300 份仅生成 HIR。共同成功的阅读正文合计缩短 1.19%。

在[升级前的优化对照](ExecutableSimplification.md#如何读基准结果)中，两版使用同一批
44,800 份运行时代码。生成带证书高级程序的数量从 44,458 增至 44,483，
原有成功结果全部保留。共同成功样本的正文总行数减少 8.72%，
全部请求的批量累计耗时减少 12.02%。中位数从 55.51 升至 56.85 毫秒，
混合负载下不足 1 KiB 的输入累计耗时增加 29.85%。

当前项目固定 Lean 4.37.1。[工具链升级的独立对照](ExecutableSimplification.md#lean-4371-的示例用时)
使用同一对 WETH9 和 Router02 文件。两种入口策略下，升级前后的正式文本和阅读正文
各自逐字节一致。在同一逻辑 CPU 上重新配对测试[全部 44,800 份输入](ExecutableSimplification.md#lean-4371-的全样本对照)，
工具链升级保持所有状态和两份文本的摘要，累计请求时间下降 13.57%，中位数从
19.80 毫秒降到 16.32 毫秒。这一对照早于后续的返回地址恢复和入口分析。
[EthLib 对照证明](benchmarks/EthLib.md)可选，普通构建无需下载 EthLib。

## 独立的 soundness 基础层

IR 的语法、结构化区域和参考执行语义由
[`lean-evm-ir`](https://github.com/evm-abstract-lab/lean-evm-ir) 定义；
[`lean-evm-decompiler-base`](https://github.com/evm-abstract-lab/lean-evm-decompiler-base)
固定 EVM 适配层、`fullTrace`、来源绑定和双向正确性契约。
外部模型使用组织内的 [`evm-semantics`](https://github.com/evm-abstract-lab/evm-semantics) fork，
保留原已验证的上游提交。各依赖均固定完整提交，不跟随移动分支。

本仓库维护分析、恢复、优化、优化执行器及其证明。公共 `decompile` 返回
`Program`：其中 `.toHIR` 是独立语言包定义的实际语义对象，其余字段是实现自己的
内存计划、值流计划、提示和报告。没有引入新的 Core IR。
[`decompile_correct`](Decompiler/Contract.lean) 约束这个实际输出的 HIR；
`decompile_execution_correct` 还证明实际优化执行器与它的固定参考语义具有相同轨迹。
这两个目标均由 base 的独立验收检查，`certifiedDecompiler` 提供携带 HIR 正确性证明的接口。

基础层的升级需要单独审查。普通实现改进只改变算法及其证明，并继续满足已经批准的契约。
仓库分离本身不代替权限隔离或独立验收；具体边界和验证方式见
[固定契约与验收](SoundnessBase.md)。

## 定理保证什么

`decompile_sound` 量化任意字节串、两种结构恢复策略及任意已验证优化序列。每次普通 Osaka 调用从 PC 0、空操作数栈和空内存开始。调用环境、gas、账户和既有存储由调用方提供。对同一调用输入，源模型与独立 IR 解释器具有相同的有限可观察轨迹。每次可达的、正常的帧内转移都属于相应代码镜像的 `successors`。进入子帧和恢复调用者也属于完整轨迹。[顶层定理](Decompiler/Soundness.lean) · [正确性契约](Decompiler/Semantics.lean) · [新帧输入](Decompiler/Invocation.lean)

执行器将块签名专门化为具名寄存器操作数和并行实参。字运算、内存扩展、账户与存储效果、调用、回滚和异常都有执行规则。源 PC 的静态值映射负责将寄存器还原为可观察的源状态。比如 `DUP` 的两个用途可以引用同一定义，原位置仍有 gas 和下溢检查。子帧暂停期间保存调用者的具名实参及恢复现场。诊断工具可从给定的源快照重新绑定形参。[块专门化](Decompiler/IR/Block.lean) · [执行器](Decompiler/IR/Run.lean) · [单步模拟](Decompiler/Proof/Native.lean)

控制流恢复预算影响可读性。结构候选未获准时，程序仍有完整的可执行 SSA 表示。间接转移使用共享的合法目标表，默认分支产生 `BadJumpDestination`。分析推测的具体目标仅用来改善显示。原始字节始终供 `CODECOPY`、`CODESIZE` 和截断 PUSH 的观察使用。[恢复与准入](Decompiler/Recovery.lean) · [目标表及其完备性证明](Decompiler/Proof/Targets.lean) · [CFG 证明](Decompiler/Proof/Successors.lean)

默认观察 `fullTrace` 包括中间 PC、gas、内存、存储、子调用和异常。也可以选择 `terminalResult` 只观察完成的结果。每个未来的 `Pass observe` 都需要证明变换后程序继续满足同一契约。形式化对象是 IR 解释器的执行，文本视图另有回归。[观察定义](Decompiler/Observation.lean) · [优化组合](Decompiler/Pass.lean)

当前帧的源终结指令在 DSL 中共用 `HaltOp`。例如，分支中先执行 `SSTORE` 再遇到字节 `0xfe`，伪代码会依次显示 `evm.sstore(...)` 和 `invalid(0xfe)`。如果前面的操作先耗尽 gas，执行就在那一步结束。子调用执行到 `invalid` 会异常终止，恢复调用者时回滚该子调用的状态变更。括号记录原始操作码字节，逐指令 SSA 保留 PC 和助记符。[终结指令定义](Decompiler/Halt.lean) · [执行回归](Tests.lean)

### 已验证的内存值提升

默认 pass 将整字写入提升为 SSA 值，将打包内存恢复成字节串。WETH9 的 PC 1469 能直接使用两个大端字构造哈希输入。Router02 的 PC 16682 拼接两个 20 字节地址，PC 21331 还可以跨块恢复外部调用的 4 字节输入。终结、调用和内存扩展仍按原始检查点计费并产生异常。静态候选不匹配时，执行器读取真实内存版本。[方法、实测和范围](Memory.md) · [独立证明](Decompiler/Proof/Activation.lean)

阅读版中的 `evm.call`、`evm.callcode`、`evm.delegatecall` 和 `evm.staticcall` 按名字列出 gas、目标和输入输出窗口。前两种另有显式 `value`。通用字节查询恢复完整输入后，直接显示 `input_data=...`；仍保留输出偏移与容量，不能将容量当作必定写满的字节数。[调用窗口与 WETH9 取款示例](Memory.md#什么时候可以直接使用一个值)

### 内存读写采用一致的表示

阅读版分别决定“此处的读取是否已有值”和“这次写入是否还需构造内存”。
不能解析的读取显示为 `mload(...)` 或 `memory[...]`，必要的写入显示为 `mstore(...)`、`mstore8(...)` 等。
已经恢复的读取继续使用具名值或完整字节表达式 `be32(...)`；后面的原始字节消费者不会抹掉前面已知的读值。
若写入同时供给两种消费者，先捕获值，再显式写内存，例如 `mem96 = v2885`、`mstore(0x60, mem96)`。
后续 `v774 = mem96` 引用已捕获的值，没有隐式读取内存；循环或不同入边通过可见赋值更新它。

复制循环还可以在写入时保存 `lastWordN`，让退出后的尾字清零直接引用最后一轮的值。分段字节需求可以消去已经被后续覆盖的旧字段写入。PR #19 将 WETH 的剩余原始读取从 6 处降到 4 处、写入从 19 处降到 18 处；动态字符串返回仍需更完整的内容关系。[PR #19 的实现与成本](MemoryLifting.md)

新增通用字节内容域，将动态复制、部分覆盖、切片、拼接和互补分支合流恢复成带明确语义的字节值。`bytesN` 在生产位置保存值，后续引用不会重新读取 storage 或已变化的 returndata。RETURN、REVERT、HASH、LOG、CALL 输入和 CREATE initcode 共用同一查询器；受检查的 memory/storage 生成循环可以直接提供整个字节序列。仍需物理内存的路径保留显式读写。这些是实现仓库的分析表达式，无须修改固定 HIR 或引入 Core IR。[通用内容恢复、证明边界与实测](ByteContent.md)

后续的闭合内容工作队列、完整字节图和后测循环摘要已使 WETH9 的两个阅读视图都不再包含显式内存读写或原始内存 RETURN。普通向后控制流、空/短/长内容合流、尾字覆盖及 256 位地址回绕都进入同一套通用分析。[内容分析、验证和代价](MemoryValues.md)

阅读版保留实际构造字节值的存储循环：先令 `bytesN = empty`，每轮计算 `be32(evm.sload(add256(firstKey, i)))` 再追加。复制一个完整的不可变整字序列则直接复用源值；`Builder.copy_checked` 将实际长度检查连接到复制恒等式。因此两个 WETH 视图各保留两个存储累积循环，消去两个纯拷贝循环。物理写入、gas 与目标回绕仍由原执行和内容关系处理。[循环展示](MemoryValues.md#保留显式的字节累积循环)

长查询先裁剪已证明无关或被覆盖的写入历史，再将路径事实支持的相邻字段恢复为拼接。有条件的连续布局显示实际自然数检查，成立时直接使用头字段与 payload；其余布局使用有限的 `overlay_slice` 覆盖列表，明确区分线性字节与模地址字起点，不再逐字节展开整个写入历史。长度公式和已经计算的标量复用实际源定义。普通代码仍以 160 列排版；最终文本与完整布局 checker 的验证边界分别记录。[长度、内容与返回字段](MemoryValues.md#恢复长度内容与返回字段)

字节内容恢复之后会再做结构化值化简和依赖清理：相同选择、完整切片、被覆盖的同形写入，以及可证明联合覆盖的常量窗口会恢复为字节拼接。范围域保留低位掩码下的已知下界，例如 `0 < n ≤ 31` 可推出 `n & 31 = n`，不再制造不可能的零余数分支。`ByteNormalize.normalize_bytes` 证明实际归一化函数保持成功、失败、长度和每个字节。[值流修复](MemoryValues.md#字节恢复后的值流化简)

Router 的后续内存工作分别处理共享 helper 的控制上下文、符号残留需求、CALL 的实际返回前缀和循环区域参数。比较旧 `input_offset/input_size` 与新 `input_data=memory[...]` 时，需要按仍使用物理输入窗口的 CALL 数统一计数；后者多出的窗口字面量不表示新增读取。两个原生二进制可以运行完整的 fixture/view/profile 对比矩阵，并保存输出哈希、指标、时间和 RSS。[能力与证明边界、预算含义和复现命令](RouterMemory.md) · [后续性能实现与实测](RouterPerformance.md)

[ByteBuilderFacts](Decompiler/Memory/ByteBuilderFacts.lean) 证明累积器的局部字节结果，前提包含源读取与快照一致、复制源具有完整整字长度。它不证明整个识别器或最终文本解释器。固定 HIR/base/EVM 与 `fullTrace` 界面保持原样，实际执行 soundness 和阅读文本的验证边界仍分别记录。

`prepareReading` 按需运行范围与来源分析；`Pass.propagateMemoryRanges` 也可显式调用。

阅读准备现在通过带版本依赖的协作调度器交换数值范围、字节内容和结构化布局事实。布局恢复后的依赖、单次使用与循环接口随后共同关闭；归一化会检查实际不动点，预算耗尽与闭包状态分别报告。`--stats` 的 `Reading cooperation` 显示本次协作状态。[协作机制、定理覆盖与验证边界](CooperativeReading.md)
WETH9 的 PC 774、783 能关联回 PC 2914，并实际显示为该写入处捕获的值，即使中间有动态分配写入和长字符串循环。
无法精确求值且不能排除 256 位地址回绕时，保守退回完整字范围；未完成固定点检查时丢弃本次计划。
失败仍保留原有认证读值和字节表达式。`--ssa`、`--ir` 跳过这项阅读专用分析。
阅读视图的 `--stats` 用 `Reading memory ranges` 单独报告这项分析，原有执行优化的统计仍单独保留。

范围运算和区间不相交有 Lean 证明，固定点证书检查入口与所有抽象后继。
完整的新分析到 EVM 的具体化证明及打印文本语义证明尚未建立。
这项计划只改变阅读元数据，保持实际 `.toHIR`、`prepare` 和原执行器不变；
实际执行 soundness 继续通过固定 base 独立验收。[表示规则、例子和边界](Memory.md#区域一致的阅读视图)

### 值流化简与固定语言

`Pass.simplifyValues` 分析单次使用、跨块来源、同块内存写读和重复掩码，
将计划存入实现层的 `Program.valueFlow`。它保持实际 `.toHIR` 不变。
阅读版据此内联单次使用的表达式、减少搬运参数和内存中转；共享结果仍可保留具名绑定。

字节捕获中的“依赖必须存活”与“依赖必须单独命名”分别处理。使用次数、实际显示操作数和内联位置共用一张阅读依赖图，避免物理 store RHS 与其字节捕获被计成两次。相同存储版本的重复读和已计算的复杂纯表达式保留源采样身份。GAS 只在物理相邻最终消费者处内联，RETURNDATASIZE 不跨调用或控制流边；原 EVM 指令和检查点不变。

实际执行器使用本仓库的 `IR.Optimized.Runtime` 和 `ValueId` 保存这些值。
`inlineAt` 携带的是在原检查点已经计算的字值；计费、异常和源状态检查点仍逐步保留。
固定语言的 `IR.Body`、`IR.Values` 和 `IR.Runtime` 没有改变。
新的状态对应证明保留完整观察、实际指令体和暂停调用者的指令体，
再与内存表示证明组合，得到实际执行器到固定 HIR 的双向轨迹对应。
[优化运行时](Decompiler/IR/Optimized/Run.lean) ·
[对应关系](Decompiler/Proof/Optimized/Relation.lean) ·
[轨迹证明](Decompiler/Proof/Optimized/Simulation.lean)

局部表达式变换各有适用条件；可执行 IR 的定理不自动覆盖最终打印字符串按普通语言语义重新执行的结果。
阅读视图仍通过具体回归检查，固定契约继续约束实际 HIR 对象及实际执行器。

## 内存操作的高级表示

显式选择 `--reading` 时，阅读视图会按范围证书的规模选择字节分析，并对具体读点补做有界的上下文查询。数组元素、按序 ABI 字段和完整错误字符串直接显示在伪代码和源顺序中。需要追踪跨循环的完整区域版本时，可使用 `decompile --reading --contextual-memory`。两种分析都支持 `evm64` 和 `unrestricted`。[算法、表示含义和冷进程实测](MemoryObjects.md) · [Router 回滚缓冲区、未写填充与剩余内存操作](MemoryFrames.md) · [两个打包哈希、游标重叠与分配效果](PackedMemory.md)

Router02 的 calldata 数组、跨块调用帧、短返回与循环输出带有逐 PC 诊断、参考执行和双版本冷启动测量。详见 [Router02 内存恢复](RouterMemoryRecovery.md)。

## 运行

要按代码哈希并行测试整个合约清单，可将本仓库构建的 Lean worker 交给共享调度器。[批量测试与断点续跑](Corpus.md)

构建和测试在本地执行；本仓库不配置自动运行的 GitHub Actions CI。

需要安装 elan，Lake 会根据仓库中的 `lean-toolchain` 和 `lake-manifest.json` 使用固定版本。

```sh
lake build
lake test
.lake/build/bin/decompile --reading 5f35600d5760425f5360015ffd5b00
```

这里显式选择了用于逆向分析的启发式阅读视图。它不持有高级语言的等价证明。这段代码读取 calldata 的第一个字。结果为零时走失败分支，构造一个字节的回退数据。若执行到 REVERT，返回 `0x42`。如果在构造数据时耗尽 gas，DSL 也保留该异常。命令的输出如下。

```text
require(evm.calldataload(0) != 0, failure_data = 0x42)
L13:
stop
```

也可用 `decompile --file runtime.hex` 或 `decompile --stdin` 读入十六进制文本。输入允许 `0x` 前缀和字节间空白。

用同一份 WETH 字节码查看启发式入口阅读版、按源 PC 排列的结构、物理源指令 SSA、可执行 IR 模板和统计。`--ir` 的块形参在每次到达时并行绑定，`?` 表示该实参在某些路径上可能缺失。缺参时在使用它的原检查点按该操作的规则处理。

```sh
.lake/build/bin/decompile --reading --file Tests/Fixtures/weth9.hex
.lake/build/bin/decompile --source-order --file Tests/Fixtures/weth9.hex
.lake/build/bin/decompile --ssa --file Tests/Fixtures/weth9.hex
.lake/build/bin/decompile --ir --file Tests/Fixtures/weth9.hex
.lake/build/bin/decompile --reading --stats --strategy code-duplication --file Tests/Fixtures/weth9.hex
```

在 Lean 中，`p := decompile fullTrace code` 生成同一份 `Program`。`p.successors pc` 给出帧内的正常后继偏移。`prepare p` 检查源布局并返回执行器，`m.start input` 将调用环境绑定到入口，`r.step` 执行一个源检查点，`r.observe` 可读取对应的完整状态。对上面的样例，切换 `--ir` 可以看到实际的 SSA 操作、基准 gas 和操作数要求；总 gas 还包括内存扩展等动态费用。[解释器接口](Decompiler/Semantics.lean) · [IR 运行状态](Decompiler/IR/Run.lean)

## 正式文本与离线核验

```sh
cli=.lake/build/bin/decompile
src=60026003015f5360015ff3
"$cli" "$src"
"$cli" --formal "$src" > sum.evm
"$cli" verify-text sum.evm --source "$src"
"$cli" --artifact "$src" > sum.json
"$cli" verify sum.json --source "$src"
python3 scripts/replay_formal.py sum.evm --source "$src" --save-proof Sum.lean
```

第一条命令打印 `return pack_bytes<uint8>((3 + 2))`。同一份文档的完整文本为

```text
evm-lang osaka message evm64
@gas(3, 3, 3, 2, memory(3, 0, 1, 0), 3, 2, 0) return pack_bytes<uint8>((3 + 2))
```

`memory(3, 0, 1, 0)` 记录从偏移 0 写入一个字节时的费用和已扩展内存大小。即使返回值只取一个字节，原有的内存检查仍要执行。

`--formal` 保留资源注解，末尾没有换行。每个检查点分别扣费，可以区分同样可见的计算在不同初始 Gas 下的失败位置。`verify-text` 使用文件首行声明的入口策略和外部字节码。小文件直接与重新生成的规范全文比较。达到 128 KiB 时，验证器并行解析外部文件和恢复源程序，核对整棵语法树及来源。[`verifyText_iff`](Decompiler/High.lean) 证明两条路径的接受条件都等价于正式导出逐字节匹配。默认正文是同一棵语法树的可读投影，单独存储它会丢失资源语义。

`replay_formal.py` 为外部字节码和文件的实际内容构造 Lean 定理，由内核核对 `FinalTextCorrect`。若模型中的不透明哈希阻止直接归约，重放器会尝试在相同的符号输入上证明等式。该证明依赖固定模型中的 Keccak 语义。它不验证本机密码库。内核资源不足或表达式无法归约时，脚本会报错。原生验证成功不会替代内核证明。

### 分支文件也能交给内核吗

```sh
src=34600557005b5f5ffd
"$cli" "$src"
"$cli" --formal "$src" > branch.evm
python3 scripts/replay_formal.py branch.evm --source "$src" --save-proof Branch.lean
```

阅读正文为

```text
if (evm.callvalue() != 0) { revert hex"" };
stop
```

从 PC 3 的 `JUMPI` 出发，取值非零时跳到 PC 5，随后回滚。取值为零时在 PC 4 停止。
[内核重放器](Decompiler/High/KernelReplay.lean)直接核对跳转目标是否为合法指令，
分别构造两条路径的证明，再用现有优化器和导出检查核对整份正式文件。
把 `@gas(3, 10)` 改成 `@gas(3, 9)`，正文看起来仍然相同，但原文件的证明已不适用。

对[22 字节的计数循环](ExecutableSimplification.md#什么时候能把-loop-写成-while)，
也可以核对完整文件，包括最后两条 POP 的费用。

```sh
src=345f5b8181101561001257600101610002565b505000
"$cli" --formal "$src" > counter.evm
python3 scripts/replay_formal.py counter.evm --source "$src" --save-proof Counter.lean
lake env lean Counter.lean
```

在这个例子里，PC 17 的 JUMP 回到 PC 2。当计数器不小于上界时，
PC 10 的 JUMPI 跳到 PC 18。脚本跳过 PUSH 的数据，提出循环头和出口的位置。Lean 逐条检查
跳转目标、每次进入时保留的栈后缀、下一轮计数器和退出值，最后核对原始
字节码与包含全部费用的文本。把回跳目的地改成 PC 3，无法沿用这个证明。

这里把计数器作为任意字传入。即使初始值是常量 0，也要证明第一轮接收了 0，
后面收到的值由真实的循环体计算。这样就不必在 Lean 内核里查询依赖平台位宽的
目标地址哈希表。[重放定理](Decompiler/High/KernelReplay.lean)对任意提示成立，
只有检查成功的文件才能得到证明。此处的搜索只覆盖单个变化字、保留栈后缀、
立即数回跳和紧随其后的退出标签。其他形状仍可尝试原先的重放方法。

前向分支中的 calldata 读取也调用[同一套偏移检查](Decompiler/High/Flow/Calldata.lean)。
下面这段的两个操作数来自第 0 和第 1 个参数。比例因子为 32，
因此读取可以写成 `abi.element(x1, abi.head(1))`。把乘数改成 31，
读取仍按原有的字节偏移表达，不能把它当成一个标准字间距。

```sh
src=346007575f5ffd5b60043560243560200201355f5260205ff3
"$cli" --formal "$src" > element.evm
python3 scripts/replay_formal.py element.evm --source "$src" --save-proof Element.lean
```

正式文件里的 `@gas(3, 5, 3)` 保留了压入比例因子、乘法和加法的扣费顺序。
读取本身仍由原有的 calldata 规则执行。

这条路径只为有限步数内可重建的前向条件分支提供额外的证明搜索。它避开了
本机哈希表索引中的平台字长。脚本发现 `JUMPI` 只影响尝试顺序，不能授权一次跳转。
所有路径都要证明同一份外部字节码与文件满足 `FinalTextCorrect`。

### 为什么原生核验成功后还可能无法保存证明

例如以下字节码连续选择同一对值，中间有一次可能失败的检查。

```sh
src=5f3560203581818181106100135790610014565b5b8061001d575f80fd5b9190929081811061002e579061002f565b5b60005260205260405260605260805ff3
"$cli" --formal "$src" > pair.evm
python3 scripts/replay_formal.py pair.evm --source "$src" --save-proof Pair.lean
lake env lean Pair.lean
```

这里有两种不同的哈希。`evm.keccak256` 是被分析程序中的运算。
[选择复用](Decompiler/High/Track/Choice.lean)用的 `mixHash` 则是 Lean 的内部索引。
后者没有可让内核展开的定义，原生程序仍能计算它。不开启函数共享时，
只做带证明的复用，连候选键也不用构造。开启共享时，键只负责寻找候选，
每次替换还要独立核对表达式、作用域和计费顺序。

[调度回归证明](Regression/ChoiceSchedule.lean)可以直接传入任意两份候选键列表，
包括空表和重复键，还可以给两次搜索不同的递归预算。`interchangeable` 证明，
对同一个带证据的程序，两次尝试得到的文档对任何调用都满足完整的观察等价。
搜索失败时保留原程序。代码大小和搜索时间仍可能不同。`unshared` 则用 `rfl`
核对关闭函数共享的生产路径恰好在第一轮复用后返回。

`let (x2..x4)` 的范围写法也需要原解析器的字符串切分。
[按文件复核](scripts/FileReplay.lean)通过自然数递归展开这一步，并证明它与原函数相等。
`decode_eq` 对任意字符列表证明与固定解析器相等，`checkText_iff` 对任意生产器
证明接受条件等价于完整发布请求得到同一个字符串。保存的文件包含这些定义，
内核还要核对字符列表与用户文件中的每个字节。改变条件费用、范围或末尾换行会被拒绝。

函数是否[可展开](https://lean-lang.org/doc/reference/latest/Definitions/Definitions/)影响归约。
定理的保证取决于命题、假设和允许的公理。这里没有把原生计算结果作为证明前提。
这条额外的复核路径只在脚本中启用。日常反编译不加载它，也不需要第二个 EVM 解释器。
[与官方解释器的独立对照](SoundnessBase.md#与-ethereum-执行规范交叉核对)另行运行。

### 核验完整制品

保存指令位置、分支和布局证据时，请保留完整的 `--artifact` 输出。下面的两个命令都用外部运行时代码重建制品。

```sh
cli=.lake/build/bin/decompile
src=Tests/Fixtures/weth9.hex
work="$(mktemp -d)"
"$cli" --artifact --file "$src" > "$work/program.json"
"$cli" verify-exact "$work/program.json" --source "$(cat "$src")"
"$cli" verify "$work/program.json" --source "$(cat "$src")"
```

- `verify-exact` 要求文件与当前版本的输出逐字节相同，包括最后一个 LF。它只需要在 Lean 内存里构造一份 JSON 树。默认入口为 `evm64`，核对无限制入口制品时，在命令末尾加 `--reading-context unrestricted`。
- `verify` 解析外部文件，从制品读取入口配置，并给出各部分的核对结果。用 JSON 工具重新排过版的文件可以用它核对。

两种命令都能确认一份仅含 HIR 和诊断的制品。提取高级程序前请检查结果为 `certified`。[`verifyArtifactBytes_spec` 和 `verifyArtifactBytes_sound`](Decompiler/High/Artifact.lean) 约束严格核验的实际字节、状态和两个文本字段。认证成功的正式文件满足 `FinalTextCorrect`。逐字节相等的保证对应本版本的序列化结果。第三方 JSON 解析器如何理解这些字节仍由该解析器决定。

### 一次取得两份输出

`batch-lang` 按行读取十六进制运行时代码，每次写出一行 JSON 并立即刷新。输入行号 `index` 从 0 开始。空行表示空字节码，最后一行可以没有换行。每条输入独立初始化，不复用上一份程序的分析事实。

```sh
cli=.lake/build/bin/decompile
printf '%s\n' 335f52600360205260405f20545f5260205ff3 5f3556 54 | "$cli" batch-lang
```

| `status` | 返回内容 |
|---|---|
| `certified` | `text` 是完整正式文件，`reading` 是配套阅读正文。写出文件时保留原字符串，不额外添加换行。 |
| `hir-only` | `pc` 和 `reason` 给出结构化恢复失败的位置和原因。可用 `--artifact` 获取实际 HIR。 |
| `invalid-input` | `reason` 给出输入格式错误。 |

失败记录没有 `text` 或 `reading`，后续行继续处理。需要任意入口 gas 时使用 `batch-lang --reading-context unrestricted`。批量调用和逐份调用共用生产路径，[commandPair_sound](Decompiler/High.lean) 证明两份字符串分别与逐份命令相等，完整文件满足 `FinalTextCorrect`。

[RuntimeInput.parse_eq](Decompiler/High/RuntimeInput.lean) 证明对任意输入字符串，连续十六进制的快速路径与原解析规则完全一致，包括前缀、大小写、空白、奇数个字符和错误消息。并发时，工作线程各自解析所属的输入行。[streamLine_eq 和 streamRecord_correct](Decompiler/High/Artifact.lean) 把原始行和行号联系到送给 JSON 编码器的实际对象，覆盖成功、仅有 HIR 和输入错误三种情况。换行、标准输入输出和操作系统的资源上限由原生测试检查。

默认逐条处理。使用正整数 `--jobs N` 时，最多有 N 行在计算或等待写出。计算可以并发，写出保持输入顺序。排在前面的大程序可能延迟后续结果。每行写完即刷新，交互式客户端只发一行也能读到结果。增大 N 会增加峰值内存。若上游连续发送大批量输入，客户端应同时读取标准输出，或将输出直接重定向到文件。

```sh
LEAN_NUM_THREADS=4 "$cli" batch-lang --jobs 8 < runtimes.hex > programs.jsonl
```

[streamJob_eq](Decompiler/High/Artifact.lean) 证明取出并发任务的结果与同一条请求的串行 JSON 字符串相等。线程调度、先后顺序和刷新行为由真实进程的管道测试检查。

### 入口 gas 与结构化字节

默认的 `evm64` 和 HIR 阅读器采用同一个条件，即新调用的入口 gas 严格小于 2⁶⁴。要允许任意非负整数，可以执行

```sh
"$cli" --formal --reading-context unrestricted "$src" > unrestricted.evm
"$cli" verify-text unrestricted.evm --source "$src"
"$cli" --artifact --reading-context unrestricted "$src" > unrestricted.json
"$cli" verify unrestricted.json --source "$src"
```

入口策略随文件、版本和证书一起重放。语言的 `runChecked` 在进入消息前检查预算。两个策略的逐步执行证明都覆盖任意初始 gas，耗尽 gas 的位置、子调用和原始费用检查点保持一致。[策略和证明](Decompiler/High/Entry.lean)

默认模式下，如果可达状态能负担一次非空内存扩展，那么访问的自然数终点严格小于 2⁴²。`formal.certificate.excludedAccesses` 列出结构化程序中违反该必要条件的常量区间，位置按完整文件和可读正文的 UTF-8 字节计。它不判断该位置是否可达，也不推断空区间的起点或动态指针的下界。可用 `34650400000000005200` 对比这两个模式。无上限模式仍逐项扣费。[内存扩展推导](Decompiler/Reading/Resources.lean)

结构化生成器直接复用 HIR 的错误帧、打包哈希和外部调用布局分析。扫描器只提出候选，生成器逐条核对写入顺序、费用、指针重读和继续执行的程序。对 Router02，`abi.packed_window<address, address>` 描述两个相邻的地址字段。`abi.packed_store<bytes4, uint256>` 表示一次选择器和参数的成组写入。字段可能互相覆盖，每个实际写入仍有 32 字节。调用的目标、实际起点和长度由原程序给出。

`abi.error_copy_window` 只复制消息内容，可能保留原缓冲区的尾字节。`abi.error_words_window` 写入补零后的完整字。若写入影响了游标，两个表达式都按重读后的起点和长度取值。单凭入口预算无法排除这种重叠。[错误帧验证](Decompiler/High/Flow/ErrorWindow.lean) · [合并写入](Decompiler/High/Flow/PackedCompile.lean)

### 简洁的高级语言

默认正文将相邻、只用一次的短表达式展开到消费位置。WETH9 的 `symbol()` 用 `storage.bytes_length(evm.sload(1))` 解码存储头，`abi.dynamic_size(n)` 给出含长度字的对齐大小。`abi.cursor(buffer)` 从快照取出偏移 64 处的游标，保留被其他写入覆盖的可能。

分支合并和循环中，`x3..x6` 包含两端的四个局部变量。`set x0..x2 = x3..x5` 依次完成三次赋值。完整错误帧可以写成 `revert abi.error_copy(buffer, ascii"BAD")`。正式文件通过 `@inline`、`@use` 和 `@frame` 还原原先的求值与收费顺序。旧版本的文件需由原版本复核。

例如 WETH9 存款路径中，存储键现在直接写成

```text
let x2 = evm.caller();
let x3 = slot.mapping(3, x2);
let x4 = evm.sload(x3);
evm.sstore(x3, (x4 + x1));
```

这里 `slot.mapping(3, x2)` 表示两个 32 字节字组成的确切哈希输入。后续读写仍使用同一个数值槽号。在这条分支上，后来的日志只读 `[96,128)`，所以可以省掉构造映射键时对 `[0,64)` 的临时写入。正式文件仍保留两次写入的资源检查。数组基址可写成 `slot.array(root, 0)`。这些表达式不为合约猜测源变量名，也不假设不同输入得到不同槽号。[字节证明](Decompiler/High/Flow/Packed.lean)

分支合并和循环可以省去已证明保持不变的操作数，直接引用仍在作用域内的值。每个实际到达点都要通过检查，否则保留传参或重试其他结构。旧式函数选择器除法可化简为 `evm.calldataload(0) >> 224`。直接消费调用结果的分支可写成 `if !(x19) { revert hex"" }`，即使原字节码先交换、复制或弹出了栈上的值。依次支付的 `@gas(3, 3, 10)` 仍有三个检查点，每个检查点都有自己的来源位置。

以 `346101008110600c575f5ffd5b60ff165f5260205ff3` 为例，合约先检查调用金额的范围，再取它的低 8 位。执行 `"$cli" 346101008110600c575f5ffd5b60ff165f5260205ff3` 得到

```text
let x0 = evm.callvalue();
if (x0 >= 256) { revert hex"" };
return pack_bytes<uint256>(x0)
```

到达返回语句时，`x0` 一定小于 256，取低 8 位不会改变数值。[分支证明](Decompiler/High/Flow/Predicate.lean) 将这个条件带到保留的同一个操作数上。把开头的 `34610100` 改成 `34610101`，金额 256 也能通过检查，输出就会保留 `255 & x0`。两份正式文件都保留 `AND` 的 3 gas。

[字级表达式](Decompiler/High/Flow/SmallConstants.lean) 可以把加上 `2²⁵⁶ − 32` 写成减去 32，把清除低 5 位的掩码写成 `evm.not(31)`。连续低位掩码可以写成 `cast<uint112>(x)`。这些运算在生成的高级程序内执行，普通加减仍然按 256 位回绕。位宽只说明这一处截断，无法据此断言原始函数的参数声明。

例如发起调用前，写入的字可能以 `0x23b872dd` 开头，其余 28 个字节全为零。生成器把它写成 `(0x23b872dd << 224)`，四字节值和对齐位置都可以直接读出。表达式必须重建整个原始字。即使下一条指令会覆盖末尾的字节，这里也不会提前省略非零位。

例如 Router02 的一条调用失败路径使用返回值 `x53` 控制回滚。

```text
let (x53, _) = evm.call_into(evm.gas(), x45, 0, buffer.view(x48, 100), buffer.view(x48, 32));
(x53 || revert f0(evm.returndatasize(), evm.returndata()));
```

这里的 `f0(x0, x1)` 返回 `slice(x1, 0, x0)`，长度仍是 EVM 的 256 位值。[返回数据证明](Decompiler/High/Flow/Reply.lean) 检查了严格的复制范围、两次读取长度的费用和退出时的内存扩展。如果复制起点、目标位置或实际退出长度不同，就保留原始字节操作。对于反复参与算术的长立即数，[局部绑定](Decompiler/High/Flow/WordNames.lean) 让多个使用点可以引用同一条 `PUSH` 的值。

[代数化简、语言缩写与论文](LangCoverage.md#reducing-the-program) · [当前覆盖率和耗时](ExecutableSimplification.md#如何读基准结果) · [早期结构化版本的测量](StructuredResults.md) · [旧版本对比](LangCoverage.md#timing-the-two-revisions)

### 控制流与范围

```sh
"$cli" 60606040526004361061000e57005b5f5ffd
"$cli" --artifact --file Tests/Fixtures/weth9.hex > weth.json
```

第一个例子能独立证明两个分支，得到

```text
if (evm.calldatasize() < 4) {
  revert hex""
} else {
  stop
}
```

- [直线恢复](Decompiler/High/Recovery.lean) 支持常量、栈操作、算术、比较、位运算、PC、JUMPDEST、局部内存、MCOPY、KECCAK256 和显式 STOP、RETURN、REVERT。候选表达式必须证明计算出源程序的精确结果。无法保留计算结构时可使用已证明的字节常量。
- [入口条件](Decompiler/High/Dispatcher.lean) 支持可变宽度的初始化与跳转目标。两个分支都必须在各自的 128 条指令分析预算内闭合。源侧使用初始化内容计算每个分支的返回值，高级程序只保留相应的资源检查点。分析预算不限制程序入口 Gas。
- [选择器表](Decompiler/High/Selector.lean) 识别除法、掩码和顺序等值比较产生的分派。WETH9 能恢复 11 组比较位置与跳转目标。入口和分派证明止于后续指令，未验证存储更新、日志或外部调用等函数体。Router02 的树形分派在入口摘要中只列出长度判断。

- [上下文相关的完整程序恢复](Decompiler/High/Flow/Compile.lean) 沿经过检查的后继翻译栈上的值、算术、分支、存储、字节值、日志、消息调用、合约创建和异常退出。调用使用有类型的输入和回写视图，完整返回值保持为独立的字节快照，子帧复用固定 Osaka 模型。普通分支、单侧提前终止、共享后继与循环都有相应的证明规则。

条件直接使用布尔比较，例如 `if (0x2751cec == x2)`。当运算需要数值结果时，`bool.word(test)` 将真假转为 1 或 0。带地址掩码的参数可以显示为 `cast<address>(x6)`。这些变换都保留原始收费检查点。

`abi.head(2)` 读取调用数据中从第 68 字节开始的 32 字节。头部按字编号，静态元组可能占多个字。`abi.element(data, i)` 与 `abi.field(base, i)` 按字索引数组元素区和记录字段。完整 JSON 中的 `layouts` 列出选择器、候选类型、推断证据和两种视图的字节位置。类型推断与执行证明分开，复核时会重新计算布局并拒绝被修改的结果。

从 `layouts` 阅读一个入口时，可以先看选择器比较，再看 `branch` 对应的语法树分支。共用的前置检查和返回路径可能在分支范围外。参数的 `conditional` 证据表示只在分支内发现了直接读取。数组的 `lengthRead` 指向长度读取。对步长超过一个字的数组，`fields` 记录相对于长度字的固定偏移，`elementFields` 记录相对于动态元素起点的偏移。比如步长为 160 字节，元素 i 的字段偏移 64 对应 `base + 32 + i × 160 + 64`。位置链接指向实际出现的表达式。未读取的字段不会自动填全。

`branch.shared` 表示其他路径也可能进入这段正文。多个入口可以保留各自的选择器比较位置，共用同一组读取。字节串里的 `fields` 表示从内容区进行的整字读取，偏移仍从长度字起算。它们不一定是结构体成员。

| JSON 中的证据 | 如何理解 |
|---|---|
| `mask` | 保留连续低位。例如 160 位可表示 `address` 或 `uint160`。 |
| `signextend` | 使用某个符号位扩展数值。例如 `evm.signextend(2, x)` 使用 24 位有符号数。 |
| `leftAligned` | 与保留高位的掩码结果做了同源比较。例如 `bytes4` 的末 28 字节应为零。 |
| `validated` | 找到原值和规范编码相等时才继续的检查。它仍不足以证明原始源码的类型声明。 |
| `nonzero`、`arithmetic` | 非零检测取用布尔结果，算术仍取原值。缺少布尔编码检查时保持 `unknown`。 |

可以用 [Typed.sol](Tests/Fixtures/Layouts/Typed.sol) 的 `uncheckedNarrow` 对照。源码参数声明为 `uint256`，返回时才取低 24 位并做符号扩展。常规与 via-IR 编译可以留下不同的转换证据。两份样本都没有验证传入的整字是否符合 24 位编码。

Router02 已能生成完整的高级语言程序。可以把导出的文件交给独立的语言解释器，或用以下命令核对它和原始字节码的对应关系。

```sh
cli=.lake/build/bin/decompile
"$cli" --formal --file Tests/Fixtures/router02.hex > router.evm
"$cli" verify-text router.evm --source "$(cat Tests/Fixtures/router02.hex)"
```

完整导出仍会保留共享字节缓冲区和重复的内部函数体。内部函数的返回地址、栈布局和调用点会影响能否合并。无法证明的程序返回具体诊断，并保留 HIR。算法、覆盖率、耗时与 Gigahorse 对照实验见[完整文档覆盖实验](LangCoverage.md)。

高级程序用 `pack_bytes` 与 `unpack_bytes` 表示编码和解码，用切片、不可变的字节值与显式共享的 `buffer` 表示跨语句的数据依赖。例如 `346040526002605efd` 写入一个字后，用末两个字节回滚，得到

```text
revert slice_zero_padded(pack_bytes<uint256>(evm.callvalue()), 30, 2)
```

若无法证明完整高级程序，默认命令和 `--formal` 返回非零，标准输出为空。`--artifact` 仍会提供 `hir-only` 诊断、精确 HIR、物理反汇编与字节码。入口匹配时，`formal.guard` 给出条件与后继位置，`selectors` 记录可用的选择器表。没有猜测的函数名，也没有填充未证明的分支。

### 来源和复核

给 `verify` 提供外部 `--source` 后，[verifyArtifact_sound](Decompiler/High/Artifact.lean) 将验证通过且声明为 `certified` 的 JSON 对象绑定到这份字节码。它同时保证正式文本满足 `FinalTextCorrect`，两份字符串来自同一个生成结果。验证器仍比较完整 JSON。对逐字节相同的正式字符串，验证器复用生成阶段的解析结果，[replayParse_eq](Decompiler/High/Artifact.lean) 证明布尔判断与独立整文解析相同。语法正确的另一份文件仍可能被拒绝，单看 `wholeTextParsed` 不足以判断来源。

`formal.text` 和 `formal.reading` 使用各自的 UTF-8 左闭右开区间。位置由同一语法树的路径决定。直线程序的值来源按最后一次写入回溯，重叠 MCOPY 读取旧快照。分支程序的证书行按入口、短输入分支和长输入分支排列，执行时只取实际路径。导航的保守关联可能包含额外指令。`verify` 从字节码重放并分别比对 HIR、行为和映射，任何一项被修改都会导致失败。详见 [正式契约](SoundnessBase.md#正式输出的额外契约)。

```sh
lake test
python3 Tests/formal_artifact.py
```

## 独立阅读器

[lean-evm-decompiler-web](https://github.com/evm-abstract-lab/lean-evm-decompiler-web) 负责网页、HTTP 服务、部署与浏览器测试。它作为下游依赖本仓库。构建反编译器无需安装前端依赖。

配套阅读器中的 `offline/export_page.py` 可以从十六进制文件生成单个 HTML。将 `web` 设为带有这个脚本的阅读器目录，从当前项目根目录运行下面的命令。

```sh
web=/path/to/lean-evm-decompiler-web
work="$(mktemp -d)"
python3 "$web/offline/export_page.py" --file Tests/Fixtures/weth9.hex --out "$work/weth9.html"
printf '%s\n' "$work/weth9.html"
```

脚本会用原始字节码重放完整 JSON 制品。打开页面后，先看第 4 至 9 行。点 `slot.mapping` 查看映射槽的计算规则，点存储写入行的行号查看关联的指令。点 `x2` 可以追到当前作用域的声明。按选择器进入分支后，还可以按参数、字段、PC 或行号定位。中文旁注可关闭，下载的 `.evm` 始终保留全部检查点。旁注、名称和高亮是阅读辅助。页面包含原始字节码，可以独立保存。

## HIR 阅读视图如何排列分支

同一段字节码可以按两种顺序阅读。在 `--source-order` 视图中，WETH 的 `0x095ea7b3` 选择器指向 L327，处理代码随后又从另一处进入共享段。`--reading` 视图沿这些源边放置代码，在该选择器下直接展示非支付条件、授权槽写入、Approval 日志和返回。公共后续可以放在分支汇合之后。源 PC、代码读取、gas 和字节码布局由底层 DSL 保留。

每次放置都核对原始指令区间。检查器核对分支方向、选择器次序、默认路径和内外层续点，循环回边只能重入对应的循环。超过复制预算或需要共享入口时可以输出有定义的具名标签。动态目标的命中分支可以内联具体代码，其余操作数通过同一份完整目标表选择后继，非法目标触发异常。主入口之外的可跳入代码和剩余源指令也包含在结果中。[源片段与字节对应](Decompiler/Reading/Source.lean) · [排列校验与目标定理](Decompiler/Reading/Layout.lean) · [路径规划](Decompiler/Reading/Plan.lean)

| 固定输入 | 源顺序 `goto` | 默认 `goto` | 源顺序显式 `phi` | 默认显式 `phi` | 独立标注的元数据 |
|---|---:|---:|---:|---:|---|
| WETH9 | 38 | 0 | 78 | 0 | 43 字节，Swarm |
| Uniswap V2 Router02 | 188 | 0 | 739 | 0 | 53 字节，IPFS 和 solc 0.6.6 |

`--stats` 的第一项统计物理 DSL 区域。第二项按所选文本统计具名跳转、动态目标检查或回退、原始跳转指令、循环转移、显式 `phi` 和元数据区间。一处源指令可以在多个内联位置出现，每次出现都计数。

## 如何核对块参数和合约尾部

WETH 的 `approve` 经过 PC 1644 回到调用点时带回常量 `1`。阅读版把该返回直接写成 `return_bytes(be32(1))`。WETH9 存款的日志数据同样直接显示为 `be32(msg.value)`。若两条分支带来不同值，就把赋值写在各自的分支里。字符串复制循环在进入时绑定初值，在继续下一轮之前同时更新内存位置和存储槽。并行赋值先读取右侧的所有旧值。外部调用产生的结果以原 SSA 名称传递。公共入口和未知跳转仍可读取该次到达时的物理栈。[块参数投影](Decompiler/Projection.lean) · [实际前驱与共享续点](Decompiler/Reading/Origins.lean)

默认视图跟踪每次实际到达跳转点时的栈值。例如 WETH 的 `approve` 在 PC 339 压入 `0x0187`，随后跳到 PC 1403，在 PC 1644 取栈顶作为跳转目标。这条路径上的值是十进制 391，阅读版直接接上 PC 391 的成功返回代码。多个调用点复用同一段代码时，分别核对各自的返回地址。由 calldata 或存储提供的未知目标仍按真实操作数转移。

`stack@1644[0]` 表示执行 PC 1644 前的栈顶。`in@313[1]` 表示进入 PC 313 所在基本块时，从栈顶数第二个值。WETH 的 `name()` 在两条分支中计算这个值，随后以它减去起点作为 `RETURN` 的长度，所以默认视图把它命名为 `returnEnd`。偏移差遵循 EVM 的 256 位算术。其他块参数可显示为普通局部变量。源顺序和逐指令 SSA 保留源地址与原始栈记法。

Lean 单步证明核对普通指令的入栈、出栈、复制和交换。CALL、CALLCODE、DELEGATECALL 和 STATICCALL 分别核对调用者立即继续，以及嵌套执行完毕后恢复同一栈帧这两种情况。汇合只保留共同的常量，循环的入口和整个回边都需要满足候选不变量。可执行 IR 保留正常入口可达的源步骤、gas 和异常。[源指令栈效果](Decompiler/Reading/Operand.lean) · [调用者栈帧与路径证明](Decompiler/Reading/CallFrames.lean) · [跳转判定](Decompiler/Reading/ProvenTargets.lean)

Router02 的 `removeLiquidityETH`（选择器 `0x02751cec`）会在流动性池的 `burn` 返回后再次比较两个代币地址。默认视图在 PC 533 捕获第一个 calldata 字，在 PC 535 取其低 160 位，所以第二次传参可以直接显示 `(WETH 地址, v535)`。不同入口复用同一段代码时各自传播来源。外部调用产生的新字和调用者原先保存的值分别追踪，再次执行同一个 PC 会使旧的结果引用失效。[SSA 来源证明](Decompiler/Reading/WordSources.lean) · [按调用路径传播](Decompiler/Reading/ProvenTargets.lean)

目标清单同时检查纯字运算、循环初次进入与各条回边。执行到终止指令的分支结束了当前路径，正常路径上的值可以继续传递。比如 PC 16142 对掩码运算的结果跳转，`0xffffffff & 0x51f3` 等于 20979。该 Router02 固定输入的默认视图中，原有的 226 行动态跳转检查或兜底均已消除。测试还执行由 calldata 改写目的地的合约，未列出的合法入口和非法目的地异常都保留。

在默认视图中，`valueN` 是沿控制流边传递的 SSA 值。有些代码段仍需要显式形参，清单末尾的 `source parameters` 给出每个 `argN` 所属的块入口，或每个 `operandN` 对应的指令操作数。元组按源操作数次序排列，`_` 跳过一项，`skip(n)` 跳过连续的 n 项。每次实际进入都重新绑定实参。`receive @PC(...)` 在到达该位置的边上同时接收列出的参数。点击变量可查看位置说明。这些声明和代码段之间的传参操作都可与逐指令 SSA 对照。[块形参的取值规则](Decompiler/BlockArguments.lean)

WETH 的 PC 3079 是无条件 `JUMP`，其后的 44 字节中没有可跳入的指令。PC 3080 的单字节 `00` 单独显示为 `data [3080, 3081) = 0x00`。接下来的 `metadata [3081, 3124)` 包含带 `bzzr0` 的 CBOR 映射和两字节长度。区间右端不包含在内。切换到 `--ssa` 可以查看原始解码，包括 PC 3101 的字节 `f4`。从正常调用入口执行 WETH 时，元数据里的这个字节不会发起调用。若源指令可顺序进入同一后缀，或后缀含合法跳转入口，阅读版保留相应代码。原始字节始终参与 `CODESIZE`、`CODECOPY` 和代码哈希。[区间检查和 CBOR 解析](Decompiler/Reading/Auxdata.lean) · [Solidity 元数据格式](https://docs.soliditylang.org/en/latest/metadata.html#encoding-of-the-metadata-hash-in-the-bytecode)

## 从抽象执行到伪代码

| 阶段 | 实现与边界 |
|---|---|
| 联合发现 CFG 与 SSA | 工作队列按块、栈高和栈中的返回地址区分上下文。传播入参会发现新边，新边会触发块的重新求值。数值组件包括有限集合、无符号区间、已知位和模同余。重复变化的回边可拓宽到未知值。 [值域](Decompiler/Word.lean) · [跨块传播](Decompiler/Graph.lean) |
| 堆和路径事实 | 按字和字节处理重叠写、CODECOPY、MCOPY 和已知字节的 KECCAK256。新帧分支一边写 `7`、另一边仍为零时，合流保留 `{0, 7}`。同基址不重叠的符号整字写入最多保留 16 条。调用返回时按输出区间使内存事实失效，零长度输出保留调用者内存。持久存储和瞬态存储独立，比较按真假分支细化。 [内存与存储](Decompiler/Graph/State.lean) · [符号地址](Decompiler/Graph/Alias.lean) |
| 分支、循环和分派 | 在图上计算支配点、后支配点、正常出口的汇合点和强连通分量，恢复可嵌套的单臂分支、双臂分支、前测和后测循环。字面值比较链可恢复为按原顺序匹配的 `match`，保留重复键的优先级和默认路径。 [图算法](Decompiler/Graph/Flow.lean) · [结构恢复](Decompiler/Structure.lean) |
| 多入口或共享代码 | 默认策略在合适的多入口区域生成局部分派器。`--strategy code-duplication` 还可拆分经验证的简单多入口环。小型共享终止块可以受限复制，各副本沿用原始 PC 和外部效果。其他布局保留显式转移和全部源标签。 [分派、环和复制的校验](Decompiler/Region.lean) |
| 表达式和效果 | 对活跃栈参数追踪前驱值，在结构化分支和回边上设置块参数，合并一致的值，折叠常量和条件取反。影响世界状态的操作按原顺序输出。CALL 结果可被多次引用，一次源调用只执行一次。 [表达式等价证明](Decompiler/Simplify.lean) · [phi 证明](Decompiler/Phi.lean) · [展示投影](Decompiler/Projection.lean) |
| 回退及其数据 | 支持单块、多块和共享失败路径。封闭失败图对条件跳转检查两个方向，所有完成的正常控制路径均落到 REVERT。支持精确的局部字节写入、返回缓冲区转发、标准 Panic 和 Error 编码。跨块推得的候选必须与实际回退字节匹配。 [失败区域证明](Decompiler/Failure.lean) · [字节证明](Decompiler/Payload.lean) |

`v9` 指 PC 9 产生的值，`in@13[0]` 指本次进入 PC 13 所在基本块时的栈顶。源顺序视图中的 `phi` 按实际前驱选择实参，`otherwise: stack[d]` 保留从其他路径抵达时的值。默认阅读版可以把这些块参数直接代入或放到传值的边上。沿多个块传递的栈尾仍可按入口和深度读取。结构内部的 `L…` 同样是可重新进入的源标签。`match value in destinations` 使用 SSA 实参选择合法目标。表中列出全部合法入口和非法地址的异常分支。

分析从常规的新调用帧提出候选，候选数、上下文、迭代、区域深度和复制量都有界。源码地址、异常、gas、嵌套调用和中间状态由可执行 DSL 保留。对完全由常量和纯字运算产生的目标，局部证书还证明该片段正常完成时会在任意原栈之上放置指定值。直接从片段中间进入时仍检查真实操作数。其他动态跳转的精确目标集合需要逐处证明。跨块回退数据的 `match_bytes(…, otherwise = original)` 表示按实际字节选择解释，内存中的非零填充仍会原样返回。[局部目标证明](Decompiler/Target.lean) · [跳转上下文](Decompiler/Dispatch.lean) · [执行与缓冲区投影](Decompiler/Semantics.lean)

## 固定字节码的回归结果

| 运行时 | 单臂分支 | 双臂分支 | 循环 | require | 匹配表与分支数 |
|---|---:|---:|---:|---:|---|
| WETH9，3,124 字节 | 6 | 2 | 4 | 14 | 1 张，11 个分支 |
| Uniswap V2 Router02，21,943 字节 | 73 | 12 | 4 | 200 | 8 张，24 个分支 |

这些数字按源字节码对应的 DSL 区域计数，循环里的退出条件和指向标签的条件跳转有各自的计数口径。WETH 的 PC 287 将 288–312 恢复成单臂分支，公共后续从 PC 313 继续。测试还执行 WETH 的存款、余额查询、两种授权路径的转账及余额不足时的回退。两份 runtime 和三个内存回退样本来自 Rust 仓库的固定回归语料。[输入](Tests/Fixtures) · [原始 Rust 版本](https://github.com/evm-abstract-lab/evm-abstract-lab/tree/25edfa87250b208c1a256a3eb9f6d484c24d309a)

Rust 版对一般不可约图的复制、跨循环的仿射内存不变量、任意 ABI 缓冲区构造和独立的全局精确跳转审计，仍有更广的覆盖。本实现的公开 IR 保持新帧单入口，内部共享块具有具名形参。

## 参考语义与验证

当前证明针对固定版本的 Osaka 执行帧模型。组织内的 fork 将 powdr-labs 的实现移植到
[Lean 4.37.1](SoundnessBase.md#lean-4371-的依赖和复核)。[与 EthLib 的比较](benchmarks/EthLib.md)
覆盖内存、截断的 `PUSH`、调用异常，以及从 `RETURN` 或 `REVERT` 到父帧恢复时的
栈、PC、Gas、返回数据和内存。它只在复核时引入第二套模型。
例如物理字节 `61 7f` 是只有一个立即数字节的 PUSH2，成功执行时应压入 `0x7f00`，代码长度仍为 2。本地适配与 Ethereum 执行规范的右侧补零规则对齐。模型与真实客户端的一致性仍是单独的验证问题。交易封装、手续费结算和整块验证处于这个定理的执行帧范围之外。[固定的 Lean 模型](https://github.com/evm-abstract-lab/evm-semantics/tree/65cdf23fd6287db4f0b8d6bcac3b6d6e0994d90c) · [本地适配](Decompiler/Osaka.lean) · [Osaka PUSH 规范](https://github.com/ethereum/execution-specs/blob/2d92885e23f40070289dbc69a4720d207850428f/src/ethereum/forks/osaka/vm/instructions/stack.py) · [字节读取规则](https://github.com/ethereum/execution-specs/blob/2d92885e23f40070289dbc69a4720d207850428f/src/ethereum/forks/osaka/vm/memory.py)

`lake test` 检查两种策略、非法与未列出目标、子调用回滚、源字节不匹配的副本、gas 和栈错误、完整回退数据、128 份确定性生成输入、所有单字节输入及长字节码。纯字运算与 Osaka 单步执行作差分检查。构建会审计主定理、单步等价、有限集合转移、表达式化简、失败路径及字节投影等声明的传递公理依赖，仅允许 Lean 的 `propext`、`Classical.choice` 和 `Quot.sound`。[执行回归](Tests.lean) · [阅读版与真实执行路径的对照](Regression/Reading.lean) · [算法回归与公理检查](Regression/Analysis.lean)
