# Lean EVM Decompiler

用 Lean 4 将 EVM runtime 字节码恢复为有执行语义的 DSL，再从 DSL 打印伪代码。主定理覆盖实际的反编译入口和它接受的优化序列。[主定理](Decompiler/Soundness.lean)

## 定理保证什么

给定一份字节码、一种观察方式和任意 Osaka 初始机器状态，原始程序在任意有限执行前缀上产生的观察结果，都在反编译后 DSL 允许的结果里。两边使用同一份输入环境。可以选择保留每一步的完整机器状态，也可以只观察成功、返回字节、回退字节或异常原因。比如合约两次写同一槽，随后子调用回退，完整轨迹可以分别看到两次写入和调用者恢复后的状态。[SoundFor、Behaves、Allows 和预定义观察](Decompiler/Semantics.lean)

首版采用一个比行为包含更强、容易核对的构造。每个恢复出来的语句在其源 PC 展开，可以重建所消费的指令。Lean 证明整份结果能逐字节还原输入，包括 PUSH 的实际宽度、数据里的 0x5b 和截断的立即数。DSL 执行已恢复的跳转时核对实际操作数，并保留未列出目标的原始转移语义。再把每个原始单步对应到 DSL 的单步，就得到顶层的行为定理。[字节码恢复证明](Decompiler/Recovery.lean) · [DSL 定义和展开](Decompiler/DSL.lean) · [跳转语义](Decompiler/Control.lean)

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
evm {
    @0 v0 = PUSH0
    @1 v1 = CALLDATALOAD v0
}
require(v1 != 0, failure_data = 0x42)
L13:
stop
```

也可用 `decompile --file runtime.hex` 或 `decompile --stdin` 读入十六进制文本。输入允许 `0x` 前缀和字节间空白。

## 能恢复的结构

| 字节码形态 | 当前表示 |
|---|---|
| 条件跳过一个空数据或单字节字面量的 REVERT 分支 | `require`，带条件方向和回退数据 |
| 两个直线分支在共同标签汇合 | `if/else`，保留每条分支的操作和汇合点 |
| 单回边、直线循环体，循环头测试栈顶、CALLVALUE 或 CALLDATASIZE | `for (; 条件; )`，每次进入循环头重新取值 |
| 其他转移、计算及状态效果 | `evm { … }`，保留源 PC、操作码和 SSA 操作数；动态跳转可以继续执行到未列出的合法地址，也可以触发非法目标异常 |

`v9` 表示 PC 9 定义的值，`in@13[0]` 表示本次进入 PC 13 的基本块时的栈顶。DUP 可以引用同一个 CALL 结果多次，CALL 本身只打印一次。一个工作队列在传播块入口栈值时发现新的 CFG 边，并沿这些边重新计算 SSA 值。首版限制了传播的栈深、候选数和迭代次数。列出的目标只是发现的候选。完整、精确的目标集合需要额外证明。[栈值绑定](Decompiler/SSA.lean) · [控制流与值的联合发现](Decompiler/Graph.lean)

## 参考语义与验证

当前证明针对固定版本的 Osaka 执行帧模型。模型来自 powdr-labs，并有一处小的本地适配。例如物理字节 `61 7f` 是只有一个立即数字节的 PUSH2，成功执行时应压入 `0x7f00`，代码长度仍为 2。本地适配与 Ethereum 执行规范的右侧补零规则对齐。模型与真实客户端的一致性仍是单独的验证问题。交易封装、手续费结算和整块验证处于这个定理的执行帧范围之外。[固定的 Lean 模型](https://github.com/powdr-labs/evm-semantics/tree/2f8714d6ba960a3de67720019b54513f5bc1a2e3) · [本地适配](Decompiler/Osaka.lean) · [Osaka PUSH 规范](https://github.com/ethereum/execution-specs/blob/2d92885e23f40070289dbc69a4720d207850428f/src/ethereum/forks/osaka/vm/instructions/stack.py) · [字节读取规则](https://github.com/ethereum/execution-specs/blob/2d92885e23f40070289dbc69a4720d207850428f/src/ethereum/forks/osaka/vm/memory.py)

`lake test` 覆盖分支取反、回退数据、耗尽 gas、循环次数、跨块跳转、子调用回退、伪造的 SSA 操作数，以及每种单字节输入和长字节码。构建检查主定理与可执行单步等价定理的传递公理依赖，只接受 Lean 的 `propext`、`Classical.choice` 和 `Quot.sound`。这些测试没有测量主网合约的结构恢复率。[测试与公理检查](Tests.lean)
