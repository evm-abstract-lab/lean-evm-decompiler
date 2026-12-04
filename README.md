# Lean EVM Decompiler

用 Lean 4 将 EVM runtime 字节码恢复为有执行语义的 DSL，再从 DSL 打印伪代码。主定理覆盖实际的反编译入口和它接受的优化序列。[主定理](Decompiler/Soundness.lean)

## 定理保证什么

给定一份字节码、一种观察方式和任意 Osaka 初始机器状态，原始程序在任意有限执行前缀上产生的观察结果，都在反编译后 DSL 允许的结果里。两边使用同一份输入环境。可以选择保留每一步的完整机器状态，也可以只观察成功、返回字节、回退字节或异常原因。比如合约两次写同一槽，随后子调用回退，完整轨迹可以分别看到两次写入和调用者恢复后的状态。[SoundFor、Behaves、Allows 和预定义观察](Decompiler/Semantics.lean)

分析器提出区域树，校验器在源 PC 展开每个区域，核对指令、PUSH 宽度、跳转地址、标签、SSA 操作数和复制片段。构造连接到源机器的单步模拟后，Lean 对两种结构化策略和任意有证明的后续优化建立同一条定理。局部候选被拒绝时保留原始操作，整树校验失败时使用独立的逐字节回退。资源预算影响识别精度，回退仍覆盖完整输入。[恢复与准入](Decompiler/Recovery.lean) · [区域语义](Decompiler/Region.lean) · [单步语义](Decompiler/Control.lean)

未来的优化可以用另一种证明。一个 `Pass observe` 必须对同一个观察方式、同一份源字节码，证明变换后的程序依然覆盖真实行为。选择完整轨迹会保留 gas、源 PC 和中间状态。选择只看调用结果，可能允许更多变换。修改观察定义、DSL 执行语义或源模型会改变上述承诺，这些定义需要连同主定理一起审阅。CLI 当前使用完整轨迹口径，优化序列初始为空。顶层定理的对象是形式化 DSL，终端显示的字符串另有渲染测试。[优化接口](Decompiler/Pass.lean) · [渲染器](Decompiler/Render.lean)

## 运行

需要安装 elan，Lake 会根据仓库中的 `lean-toolchain` 和 `lake-manifest.json` 使用固定版本。

```sh
lake build
lake test
.lake/build/bin/decompile 5f35600d5760425f5360015ffd5b00
```

这段代码读取 calldata 的第一个字。结果为零时走失败分支，构造一个字节的回退数据。若执行到 REVERT，返回 `0x42`。如果在构造数据时耗尽 gas，DSL 也保留该异常。命令的输出如下。

```text
v1 = evm.calldataload(0)
require(v1 != 0, failure_data = 0x42)
L13:
stop
```

也可用 `decompile --file runtime.hex` 或 `decompile --stdin` 读入十六进制文本。输入允许 `0x` 前缀和字节间空白。

用同一份 WETH 字节码查看入口阅读版、按源 PC 排列的结构、逐指令 SSA 和统计。

```sh
.lake/build/bin/decompile --file Tests/Fixtures/weth9.hex
.lake/build/bin/decompile --source-order --file Tests/Fixtures/weth9.hex
.lake/build/bin/decompile --ssa --file Tests/Fixtures/weth9.hex
.lake/build/bin/decompile --stats --strategy code-duplication --file Tests/Fixtures/weth9.hex
```

## 为什么分支正文可以移到选择器下面

同一段字节码可以按两种顺序阅读。在源顺序视图中，WETH 的 `0x095ea7b3` 选择器指向 L327，处理代码随后又从另一处进入共享段。默认视图沿这些源边放置真正的代码，在该选择器下直接展示非支付条件、授权槽写入、Approval 日志和返回。公共后续可以放在分支汇合之后。源 PC、代码读取、gas 和字节码布局由底层 DSL 保留。

每次放置都核对原始指令区间。检查器核对分支方向、选择器次序、默认路径和内外层续点，循环回边只能重入对应的循环。超过复制预算或需要共享入口时可以输出有定义的具名标签。动态目标的命中分支可以内联具体代码，未列出的操作数走原始 EVM 转移，非法目标仍然触发异常。主入口之外的可跳入代码和剩余源指令也包含在结果中。[源片段与字节对应](Decompiler/Reading/Source.lean) · [排列校验与目标定理](Decompiler/Reading/Layout.lean) · [路径规划](Decompiler/Reading/Plan.lean)

| 固定输入 | 源顺序的 `goto` | 默认阅读版的 `goto` |
|---|---:|---:|
| WETH9 | 38 | 0 |
| Uniswap V2 Router02 | 188 | 0 |

`--stats` 的第一项统计物理 DSL 区域，第二项统计所选文本中的 `printedGotos`、发出的 EVM 动态替代路径、剩余 SSA 跳转、退出共享代码块和继续循环的次数。一处源指令可以在几条不同的阅读路径上出现，文本计数会包含各次出现。默认视图保留单入口、无合成函数的形式，因而内联共享代码有时会增加长度。

## 从抽象执行到伪代码

| 阶段 | 实现与边界 |
|---|---|
| 联合发现 CFG 与 SSA | 工作队列按块、栈高和栈中的返回地址区分上下文。传播入参会发现新边，新边会触发块的重新求值。数值组件包括有限集合、无符号区间、已知位和模同余。重复变化的回边可拓宽到未知值。 [值域](Decompiler/Word.lean) · [跨块传播](Decompiler/Graph.lean) |
| 堆和路径事实 | 按字和字节处理重叠写、CODECOPY、MCOPY 和已知字节的 KECCAK256。持久存储和瞬态存储独立，仅在键相同且写入仍有效时转发。比较按真假分支细化，可能别名的写入和外部调用会使相关事实失效。 [内存与存储](Decompiler/Graph/State.lean) · [符号地址](Decompiler/Graph/Alias.lean) |
| 分支、循环和分派 | 在图上计算支配点、后支配点、正常出口的汇合点和强连通分量，恢复可嵌套的单臂分支、双臂分支、前测和后测循环。字面值比较链可恢复为按原顺序匹配的 `match`，保留重复键的优先级和默认路径。 [图算法](Decompiler/Graph/Flow.lean) · [结构恢复](Decompiler/Structure.lean) |
| 多入口或共享代码 | 默认策略在合适的多入口区域生成局部分派器。`--strategy code-duplication` 还可拆分经验证的简单多入口环。小型共享终止块可以受限复制，各副本沿用原始 PC 和外部效果。其他布局保留显式转移和全部源标签。 [分派、环和复制的校验](Decompiler/Region.lean) |
| 表达式和效果 | 对活跃栈参数追踪前驱值并生成 phi，折叠常量，合并纯表达式和条件取反。影响世界状态的操作按原顺序输出。CALL 结果可被多次引用，一次源调用只执行一次。 [表达式等价证明](Decompiler/Simplify.lean) · [phi 证明](Decompiler/Phi.lean) · [展示投影](Decompiler/Projection.lean) |
| 回退及其数据 | 支持单块、多块和共享失败路径。封闭失败图对条件跳转检查两个方向，所有完成的正常控制路径均落到 REVERT。支持精确的局部字节写入、返回缓冲区转发、标准 Panic 和 Error 编码。跨块推得的候选必须与实际回退字节匹配。 [失败区域证明](Decompiler/Failure.lean) · [字节证明](Decompiler/Payload.lean) |

`v9` 指 PC 9 产生的值，`in@13[0]` 指本次进入 PC 13 所在基本块时的栈顶。`phi` 按实际前驱选择实参，`otherwise: stack[d]` 保留从其他路径抵达时的值。只有实际被指令读取的栈参数才生成具名 phi。沿多个块传递的栈尾仍可按入口和深度读取。结构内部的 `L…` 同样是可重新进入的源标签。`evm { jump(…) }` 读取实际的栈操作数，可以进入清单外的合法目标或触发非法跳转异常。

分析从常规的新调用帧提出候选，候选数、上下文、迭代、区域深度和复制量都有界。源码地址、异常、gas、嵌套调用和中间状态由可执行 DSL 保留。对完全由常量和纯字运算产生的目标，局部证书还证明该片段正常完成时会在任意原栈之上放置指定值。直接从片段中间进入时仍检查真实操作数。其他动态跳转的精确目标集合需要逐处证明。跨块回退数据的 `match_bytes(…, otherwise = original)` 表示按实际字节选择解释，内存中的非零填充仍会原样返回。[局部目标证明](Decompiler/Target.lean) · [跳转上下文](Decompiler/Dispatch.lean) · [执行与缓冲区投影](Decompiler/Semantics.lean)

## 固定字节码的回归结果

| 运行时 | 单臂分支 | 双臂分支 | 循环 | require | 匹配表与分支数 |
|---|---:|---:|---:|---:|---|
| WETH9，3,124 字节 | 6 | 2 | 4 | 14 | 1 张，11 个分支 |
| Uniswap V2 Router02，21,943 字节 | 73 | 12 | 4 | 200 | 8 张，24 个分支 |

这些数字按源字节码对应的 DSL 区域计数，循环里的退出条件和指向标签的条件跳转有各自的计数口径。WETH 的 PC 287 将 288–312 恢复成单臂分支，公共后续从 PC 313 继续。测试还执行 WETH 的存款、余额查询、两种授权路径的转账及余额不足时的回退。两份 runtime 和三个内存回退样本来自 Rust 仓库的固定回归语料。[输入](Tests/Fixtures) · [原始 Rust 版本](https://github.com/evm-abstract-lab/evm-abstract-lab/tree/25edfa87250b208c1a256a3eb9f6d484c24d309a)

Rust 版对一般不可约图的复制、跨循环的仿射内存不变量、任意 ABI 缓冲区构造和独立的全局精确跳转审计，仍有更广的覆盖。本实现的公开 DSL 保持单入口、无合成函数的形式。

## 参考语义与验证

当前证明针对固定版本的 Osaka 执行帧模型。模型来自 powdr-labs，并有一处小的本地适配。例如物理字节 `61 7f` 是只有一个立即数字节的 PUSH2，成功执行时应压入 `0x7f00`，代码长度仍为 2。本地适配与 Ethereum 执行规范的右侧补零规则对齐。模型与真实客户端的一致性仍是单独的验证问题。交易封装、手续费结算和整块验证处于这个定理的执行帧范围之外。[固定的 Lean 模型](https://github.com/powdr-labs/evm-semantics/tree/2f8714d6ba960a3de67720019b54513f5bc1a2e3) · [本地适配](Decompiler/Osaka.lean) · [Osaka PUSH 规范](https://github.com/ethereum/execution-specs/blob/2d92885e23f40070289dbc69a4720d207850428f/src/ethereum/forks/osaka/vm/instructions/stack.py) · [字节读取规则](https://github.com/ethereum/execution-specs/blob/2d92885e23f40070289dbc69a4720d207850428f/src/ethereum/forks/osaka/vm/memory.py)

`lake test` 检查两种策略、非法与未列出目标、子调用回滚、源字节不匹配的副本、gas 和栈错误、完整回退数据、128 份确定性生成输入、所有单字节输入及长字节码。纯字运算与 Osaka 单步执行作差分检查。构建会审计主定理、单步等价、有限集合转移、表达式化简、失败路径及字节投影等声明的传递公理依赖，仅允许 Lean 的 `propext`、`Classical.choice` 和 `Quot.sound`。[执行回归](Tests.lean) · [阅读版与真实执行路径的对照](Regression/Reading.lean) · [算法回归与公理检查](Regression/Analysis.lean)
