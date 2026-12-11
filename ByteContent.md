# 通用符号字节内容恢复

> 本文记录 PR #21 完成时的实现与测量，以下“当前”“本轮”均指该版本。
> 后续已新增闭合内容工作队列、后测循环、允许目标回绕的时间顺序检查和完整字节图；
> WETH 两种阅读视图已消除显式内存操作，见 [后续实现与验证](MemoryValues.md)。
> 例如“只知道 32 字节时读取 33 字节拒绝”描述旧稀疏查询器；完整图只有在新帧的第 33 字节确实始终为零时才能恢复它。

本轮以 PR #19 的 `1eea3f8c52f3a1553482ea5c03580f411fe7de05` 为基线。
目标是恢复内存区域中的**内容关系**，供不同的字节消费者复用，而不是匹配某个合约的 getter。
算法不匹配 WETH 的 selector、PC、storage slot、地址或字节码哈希。

这次新增的是实现仓库里的阅读分析。没有引入 Core IR，也没有改固定 HIR、base、EVM 模型、Lean 版本或观察定义。
阅读视图不再出现某次内存操作，不等于删除了 `fullTrace` 中该检查点的内存、gas 或异常效果。

## 实测结果与代价

下表统计结构化展开文本中的出现次数；基线是 PR #19，不复用 PR #18 到 #19 的收益。
原始内存 REVERT 包括 `revert_bytes(memory[...])` 和仍使用内存的 `match_bytes`。

| 样本 | 指标 | PR #19 | 本轮 |
| --- | --- | ---: | ---: |
| WETH9 | MLOAD | 4 | 4 |
| WETH9 | MSTORE | 18 | 18 |
| WETH9 | 原始内存 RETURN | 2 | 2 |
| WETH9 | 展开行数 | 229 | 229 |
| Router02 | MLOAD | 1,585 | 1,585 |
| Router02 | MSTORE | 2,380 | 2,312 |
| Router02 | 原始内存 RETURN | 19 | 19 |
| Router02 | 原始内存 REVERT | 343 | 326 |
| Router02 | 显式字节捕获赋值 | 0 | 69 |
| Router02 | 展开行数 | 11,687 | 11,687 |

Router 的部分错误返回现在直接消费已捕获的字节拼接，因此可以隐藏相应的内存材料化。
新增值赋值替代了写入，总行数没有减少。WETH 的结构化文本逐字节保持不变。
Router 的新计划实际包含 18 个物理消费者位置和 69 个捕获位置；这是独立于展开文本的计数，不能把文本中少了 17 次内存 REVERT 直接说成消除了 17 个唯一源指令。

两个真实样本的新整段循环摘要数均为零。通用循环能力已经在不同来源、布局、索引单位和动态长度的参数化样例中实际接入并验证，但本轮没有完全恢复 WETH 的字符串 getter。
WETH 仍需要后测 storage 循环、空/短/长路径的完整内容合流，以及涉及极大长度和地址回绕的关系。
不能假定真实字符串总是很短，从而缩小固定 sound 契约的输入范围。

在同一 Linux x86-64 环境、没有同时运行构建和测试的情况下，交替运行预编译原生 CLI，每个版本/样本各三次，取中位数：

| 样本 | PR #19 时间 | 本轮时间 | PR #19 峰值 RSS | 本轮峰值 RSS |
| --- | ---: | ---: | ---: | ---: |
| WETH9 | 0.1158 秒 | 0.1132 秒 | 71.33 MiB | 73.07 MiB |
| Router02 | 8.2369 秒 | 8.2700 秒 | 201.96 MiB | 203.27 MiB |

Router 的中位数增加约 0.4%；三次样本不足以将这种差别解释为稳定的性能变化。WETH 也不能据此声称加速。
峰值 RSS 分别增加约 1.74 MiB 和 1.31 MiB。测量不含编译时间。
[原始数据](benchmarks/generic-byte-content.json)包含所有样本、环境、文本计数和两个可执行文件的 SHA-256；[脚本](Tests/bench_memory_reading.py)可复现同一口径。

## 从地址关系补到内容关系

PR #19 能回答哪些地址区间不相交、哪个字来自哪次写入，以及复制循环退出后的尾字来自哪次迭代。
这些事实不足以回答“这个动态长度区域的全部字节是什么”。

新增 `Decompiler.MemoryBytes.Value` 表示有限的符号表达式：

| 表达式 | 含义 |
| --- | --- |
| `word` / `byte` | 一个字的大端编码 / 低八位 |
| `zero` | 指定长度的零序列 |
| `source` | 在指定生产位置采样的 calldata、code、returndata 或外部代码切片 |
| `saved` | 使用前面已经保存的字节值 |
| `storageWords` | 在指定快照中，连续 storage key 对应的字序列 |
| `concat` | 两段字节拼接 |
| `slice` | 指定长度的切片；超出源序列部分为零 |
| `select` | 根据同一个已采样条件，惰性选择一个分支值 |

表达式有独立的 Lean 指称语义（denotational semantics）。`Sequence` 由长度和索引函数表示；分析不会为了表示一个很长的输入而分配同等大小的数组。
`slice` 的补零含义不能用于把未知内存当成零。查询器只有在证明请求窗口的全部内容已被覆盖后才返回结果；只知道 32 字节时，读取 33 字节会拒绝恢复。

这是一套分析表达式，并不是新的可执行 HIR 语言。精度迭代不需要因此修改固定语言仓库。

## 生产位置保存，消费位置引用

动态 `CALLDATACOPY → RETURN` 可以表示为：

```text
bytes5 = calldata[0, length=evm.calldatasize()]
return_bytes(bytes5)
```

`bytesN` 是在该位置捕获的字节值。它不会在后来使用时重新读取内存、storage 或 returndata。
例如第一次 CALL 的 returndata 被复制后，第二次 CALL 会改变当前 returndata，但不会改变已经捕获的 `bytesN`。
普通字写入与旧的 `memN` / `lastWordN` 捕获共存时，先求值一次，再从该捕获生成字节，避免重复执行 `SLOAD`。

returndata 与其他字节源有区别：`return_data_slice(offset, length)` 保留原 RETURNDATACOPY 的源越界检查，不做越界补零。
即使长度为零，起点超出 returndata 仍会触发异常。没有字节消费者、且物理写入可隐藏时，仍显示为 `check_return_data_range(offset, length)`，保留这个检查。

显示层为这些捕获保留实际标量依赖。若捕获引用旧的 `vN`，后面的 `SSTORE` 或 CALL 不会把它变成一次新的 `evm.sload(...)`。
网页变量说明解释 `bytesN`、`pad_slice` 的含义；两种阅读视图共用准备好的内容计划。

## 同一查询器服务所有消费者

`Heap.resolve(start, size)` 是共享查询入口，支持：

- 单个符号区域内的完整查询和切片。
- 固定字段与后面的动态区域拼接，例如两个 32 字节头字段加上长度为 `n` 的内容。
- 完整已知上界窗口内的动态长度切片。
- `n ≤ roundUp32(n)` 的受检查关系及对应的非回绕条件。
- MSTORE/MSTORE8 的部分覆盖，保留未被覆盖的具体片段。
- MCOPY 写入前的源快照，包括向前、向后和自身重叠。

MLOAD、RETURN、REVERT、KECCAK256、LOG0–LOG4、CALL/CALLCODE/DELEGATECALL/STATICCALL 的输入，以及 CREATE/CREATE2 的 initcode 都使用它。
CALL 的输出容量只有“可能写入”含义：分析使可能受影响的事实失效，不能据此断言整个输出区间已被覆盖。

控制流传播沿明确的前驱关系进行。同一个采样条件的互补两臂可以合流为惰性 `select`；未执行分支的捕获无需已经存在。
无法证明穷尽性的多路合流、未摘要的回边和未知别名会丢弃相关事实。
同槽重复 SLOAD 可以在未变化的 storage 版本内建立身份关系；可能改变状态的调用和写入会保守使其失效。

## 通用循环摘要

当前检测器支持受检查的前测循环：

```text
i = 0
while i < length:
    mstore(destination + i, mload(source + i))
    i += 32
```

以及从连续 storage key 生成字节的对应形状。既支持步长 32 的字节索引，也支持步长 1 的字索引。
来源、目的地址、长度和代码位置都可以变化；不是用固定常量识别合约。

检查内容包括实际源字节与 SSA 一致、与源字节匹配的保守控制流图（control-flow graph, CFG）、唯一入口、零初值、步长、基址与长度不变、无额外副作用，以及完整的退出栈关系。
另检查长度、索引与内存地址的非回绕条件。storage key 的加法明确按 256 位模运算解释。

普通逐字复制循环与 MCOPY 的语义不同。前向复制到源区间内部，前面的写入可能改变后面的读取。
因此整段源快照只用于已证明不相交或来源与目的相同的情况，不能覆盖任意重叠复制。

成功的摘要在循环入口捕获字节，循环后的消费者使用它。如果物理写入已没有消费者，阅读视图移除材料化循环，并保留后续需要的最终索引值。
如果 `MSIZE` 或未知读取仍需要物理内存，循环与写入继续显示，但每轮的已知读取可以使用快照切片。

## Lean 证明究竟保证什么

新增核心定理是 `MemoryBytes.Heap.resolve_sound`。其含义可概括为：

```text
heap 的每个区域事实都忠实于当前 memory
且 start、size 在当前环境中求值得到 p、n
且实际 Heap.resolve(start, size, fuel) 返回 value
⇒ value 在该环境中恰好等于 memory[p, n]
```

它证明的是实际递归查询器，包括直接命中、固定前缀拼接、动态余段和完整上界窗口切片。
数值界、距离、不相交、向上对齐等 Boolean 检查本身也有对应证明，并未把一个任意的布尔判断假定为可靠。
另外证明了字节切片/拼接与具体 `MachineState.readPadded` / `writeBytes` 的关系，以及字循环的任意次数递推性质。

**前提 `Heap.Holds` 仍需要由前端维护。** 本轮尚未完成控制流传递、动态捕获生命周期、结构检测器到具体 EVM 的整体模拟证明，也未完成打印文本的端到端语义证明。
具体执行回归对这些实现提供检查，但不替代所有程序的证明。

固定 base 的独立验收继续针对真实存储的 `.toHIR` 和与其绑定的实际优化执行器的完整状态轨迹。
这一验收不能扩大解释为最终伪代码文本已经获得同样的证明；本轮也没有通过改变 base 的 sound 定义来接纳新显示规则。

## 预算与退路

字节区域、表达式和控制流传播都有界。内容分析有独立的操作预算，覆盖循环检查估算、CFG 边和指令遍历；耗尽时返回空计划和 `complete=false`。
源字节、布局、规范 SSA 或已有范围计划不匹配时同样拒绝发布恢复结果。
不成功的查询保留现有表示，不会因为希望输出更短而补造内容关系。

当前仍保守保留后测循环、变换过的循环字内容、任意步长、复杂多路合流、不能排除的地址回绕与相互覆盖，以及复杂动态起点下跨多片段的拼接。
这些限制由程序结构和可证明的关系决定，不按合约名字决定。

## 本地复现

```sh
lake build
lake test
lake exe decompile 36805f6080376080f3
lake exe decompile --reading --stats --file Tests/Fixtures/weth9.hex
CHROMIUM_PATH=/path/to/chromium npm --prefix ../lean-evm-decompiler-web/Tests/browser test
python Tests/bench_memory_reading.py --baseline /path/to/pr19/decompile --candidate .lake/build/bin/decompile --rounds 3 --output /tmp/generic-byte-content.json
```

`Regression/ByteContent.lean` 对每个成功的字节查询，在实际 EVM 检查点读取 memory 并逐字节比较，同时检查捕获是否已经定义。
`Regression/ByteLoops.lean` 检查完整退出栈、不同布局、零次迭代、字节/字索引、memory/storage 来源、重叠拒绝，以及 MSIZE 强制保留循环的情况。
执行检查还逐步比较现有优化执行器与固定参考执行结果。

本轮 `lake build`（536 jobs）、完整 `lake test`、真实 Chromium 网页回归以及 `git diff --check` 均通过。
回归还覆盖未执行的分支快照、额外合流入口、未知别名、短 CALL 输出、越界 returndata、未覆盖区域、过期源/SSA/范围计划、预算耗尽及重复 DUP/ADD 导致的表达式膨胀。
既有 WETH 短/长字符串、Router、ABI 脏 padding 和完整执行检查继续通过。
新定理的公理闭包仅含现有允许的 `propext`、`Classical.choice`、`Quot.sound` 中的相应子集。
固定 base 独立验收的准确候选提交和结果记录在本 PR 描述中；不等待 GitHub CI。
