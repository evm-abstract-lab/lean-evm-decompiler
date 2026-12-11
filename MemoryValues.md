# 从字节内容分析到可阅读的返回值

PR #22 初版 `a14d0223aca48e5ef8fbaad9d8d6d29a9a25bb69` 基于 PR #21 的
`27246931654e57d6d51017fa595876b40916b67c`，继续完成 PR #19 之后的通用内容恢复。
阅读展示更新保留字节累积循环，并按查询窗口裁剪写入历史、共享重复表达式。算法不匹配 WETH 的
selector、PC、storage slot、合约地址或代码哈希；WETH 是端到端精度验收样本。

结构化与源码顺序阅读视图现在都能用已捕获的字节值表达 WETH 的读、写和返回数据。
`mload`、`mstore`、`mstore8`、`mcopy`、`memory[...]`、`cell[...]`、`word_at(...)`
在这两个视图中的计数均为零。两个视图各保留两个存储字节累积循环；两个完整值的纯拷贝循环
已按字节结果恒等式消除，原存储循环的结果仍由下游直接引用。
逐指令 SSA 和实际执行仍保留物理内存操作。

## 为什么上一轮的固定点不足以完成这件事

固定点（fixed point）是求解分析方程的方法；精度还取决于所求的方程、抽象域及汇合规则。
旧范围分析有自己的闭合检查，但字节内容传播仍按源 PC 顺序走一遍。
因此“范围已闭合”不能推出“内容也已经沿全部依赖传播”。普通向较小 PC 的跳转会丢失
内容事实，空、短、长分支也不能完整汇合，WETH 的后测 storage 循环尚无整段摘要。

新的 `MemoryBytes.analyze` 使用控制流图（control-flow graph, CFG）的工作队列：

1. 区分未到达的 bottom 与已到达但内容未知的状态。
2. 某个节点的输入变化就重新执行其转移，并重新调度后继；普通边不受 PC 大小限制。
3. 将满足检查条件的循环替换为摘要边。对剩下的强连通分量（strongly connected
   component, SCC）清除会跨动态迭代失效的内容与快照事实。
4. 保留有上限的路径分区，交换条件、范围和表达式关系。超过分区上限时保守汇合。
5. 完成后用最终输入重新执行所有可达节点，逐边检查后继输入已经覆盖传播结果，
   再发布恢复声明。预算耗尽、源绑定失败或闭合失败时返回空的内容计划。

这个最后的检查可以发现漏调度，不能把错误的转移函数变成正确函数。
`closed=true` 也不是完整分析器到 EVM 的 Lean 具体化定理。

实现与通用回归：
[ByteFlow](Decompiler/Memory/ByteFlow.lean)、
[ByteSchedule](Decompiler/Memory/ByteSchedule.lean)、
[ByteWorklist](Regression/ByteWorklist.lean)。

## 新增的内容能力

### 稀疏区域和完整字节图

先尝试已捕获字循环内的完整单字查询，再使用稀疏区域查询，恢复单字、切片及相邻的符号字段。部分写入只使真正覆盖的字节
失效；可证明独立的前缀、后缀继续保留。动态地址也可以按相对偏移拼接。

当稀疏区域不能给出简短表达式时，分析还可以查询一份完整的不可变字节图。
它只在实际新帧入口初始化为零，随后记录已知写入的内容与次序。未知内容的写入或
具有非零输出容量的 CALL 会使它失效；不能在任意块把未知内存重新解释为零。

例如，先写入 32 字节、再读取 33 字节：如果第 33 字节在真正的新帧上始终未写入，
完整图可以证明它是零；如果此前 CALL 可能写过它，则不能使用这条结论。
同样，未知地址的 `MSTORE(p, x)` 不必使整个图失效，因为写入的值和地址表达式都已知，
可以保留“地址落入这个窗口时取 x，否则取旧值”的精确条件。

完整图是长度加索引函数的符号对象，不会分配与巨大地址相等的宿主数组。
阅读输出优先恢复切片与连续字段拼接；剩余重叠窗口使用有限的不可变写入列表，
明确列出各片段及先后次序。列表引用已采样的字节值，不重新读取当前内存或存储。

### 后测循环及时间顺序

除了原来的前测复制循环，现在也识别满足结构检查的后测循环：

```text
do {
    write_word(destination_cursor, load_storage(storage_cursor))
    (destination_cursor, storage_cursor) =
        (add256(destination_cursor, 32), add256(storage_cursor, 1))
} while destination_cursor < stop
```

循环初始位置、长度和 storage key 均来自程序表达式。至少执行一次、不同的标量游标、
退出栈及最后一次迭代的实际更新都分别处理。memory-to-memory 复制使用循环开始前
的源快照，但只有已检查“早先的目标写入不会破坏后续源读取”时才能这样摘要。
这个时间顺序条件比要求整个源区间和整个目标区间完全不相交更精确。

物理内存循环改写为字节累积循环后，仍需处理后续使用的标量游标和退出块别名。
`loopFinalValues` 按原 `exitStack` 同时赋值，避免一个新游标影响另一个游标的计算。
不能在游标已经整体推进后，再把最后一轮的 `ADD` 内联一次；也不能留下原正文中的未定义变量。

阅读层的 [LoopDemand](Decompiler/Reading/LoopDemand.lean) 在替换循环后重新计算需求，
分别标记构造字节所需的初值和后续真正使用的最终值。旧循环正文、已消失的内存参数和
`changedDepths` 本身不再让全部游标保持活跃。其他阅读块已有的接口仍保守保留，并沿实际
入边追踪它们的依赖；仍被 SSTORE、CALL 输出地址或其他真实操作使用的最终游标继续赋值。
未知依赖、缺少入边或预算未闭合时退回原接口与全部最终赋值，不使用部分分析结果删变量。

### 保留显式的字节累积循环

循环摘要（loop summarization）仍用于分析：迭代次数是符号表达式，分析器不会按运行时
次数逐轮展开。PR #22 初版把摘要打印成 `storage_words_at(...)` 和最终游标赋值；
当前阅读版让循环本身产生字节值。存储来源的形式为：

```text
payload = empty
for (i = 0; i < wordCount; i += 1) {
    chunk = be32(evm.sload(add256(firstKey, i)))
    payload = payload ++ chunk
}
```

实际输出用 `bytesN`、`chunkN` 等名称区分循环，下游继续引用 `bytesN`。
每轮读取并追加一个字，`add256` 保留存储键的模加法；没有先生成整个
`storage_words_at(...)` 再留下空循环壳。循环索引和字节长度使用自然数。

`592cbb7` 和 `626cf32` 的复制来源先捕获一次不可变字节值，随后逐片追加：

```text
sourceBytes = captured_source
wordCount = length(sourceBytes) / 32
payload = empty
for (i = 0; i < wordCount; i += 1) {
    chunk = pad_slice(sourceBytes, 32 * i, 32)
    payload = payload ++ chunk
}
```

成功摘要请求的源宽度恰为 `32 * count`，且已经检查长度不回绕，因此除以 32 不会丢掉
尾部字节。条件捕获保持惰性选择，存储来源的不同候选各自在对应 `if/else` 内构造，
未选分支不会提前读取。后测循环的次数保留至少一次的约束；需要物理写入的循环继续使用
原来的快照和显式内存形式。

当前版本在 `ByteQuery.wordSized value` 成立时将上面的纯拷贝直接显示为
`payload = captured_source`。`Builder.copy_checked` 对实际检查器的结果证明整字复制等于
源字节值；无法证明长度时仍保留逐片追加。这个变换不删除原 EVM 的 MLOAD/MSTORE、gas
或回绕效果，也不消除产生源字节的新 SLOAD 循环。

局部共享只在当前字节查询内复用表达式，不跨条件分支提前求值；具体规则见下一节。

### 字节恢复后的值流化简

`626cf32` 的主要问题不只是长行：字节内容恢复可以产生新标量依赖，但该路径把所有依赖
都强制保留为独立定义，覆盖了旧的单次使用内联结果；原操作数和同一检查点的补充依赖还
可能被重复计数。上下文绑定把掩码化成一个普通别名后，又没有进一步消掉这个名字。

当前实现分别记录实际消失的原操作数、被同一捕获替代的操作数，以及新增字节表达式的使用
多重集。只对同一消费的两种描述取最大重数，保留 `ADD(x,x)` 和 `slice(x,x)` 的两次使用。
同一检查点也可能有独立消费：例如 CALL 的 `output_offset=x` 与 `input_data=be32(x)`
必须相加。EXTCODECOPY 的 `code_at(address)` 隐含地址同样保持活跃。

已经由字节值替代的 RETURN 偏移/长度、MLOAD 地址或隐藏写入的目标地址不再充当旧依赖。
被捕获的
纯运算保持存活但可以内联到原捕获点。SLOAD 等效果相关的依赖继续保存来源值。Router
的 `v20273 = v3374; bytes20278 = be32(v20273)` 因此化为 `bytes20278 = be32(v3374)`。
原写入仍被未知消费者需要时，`mstore(..., decode32(bytesN))` 只有在 RHS 已是字面量或
已捕获的普通标量引用时才直接使用 RHS；不能为减少一次转换而重复打印采样操作。

GAS 和 RETURNDATASIZE 不属于原来那次纯值优化的白名单。新增显示规则分别检查物理
相邻消费、同块内的实际最终使用和所有 CALL/CREATE 边界；也检查后来是否还有跨块表达式
内联。不能把“最终只显示一次”当作任意移动 GAS 的理由。原 SSA 引用与执行检查点保持不变。

[ByteNormalize](Decompiler/Memory/ByteNormalize.lean) 在内容查询和路径合并之后归一化实际
字节表达式，再重新计算捕获活性，而不是对最终字符串做正则替换：

- 相同选择、常量选择、完整切片和空拼接恢复为原值。
- 同地址、同放置方式、同长度的相邻写入可消去已完全覆盖的旧值，但保留失败条件和图的长度。
- 常量查询窗口按最新写入分成旧前缀、已知交集和旧后缀；覆盖它的多个写入可恢复为拼接。
- 未知别名、可能回绕的 word scatter、失败的原始 returndata 来源或越过地址模数的再分段保持原查询。

固定三遍的有限归一化只决定精度，不影响字节语义。`normalize_bytes` 量化任意环境和字节
表达式，保持 `Option` 结果、长度和每个字节；`normalize_resolves` 将它连接到既有内存值关系。

范围域同时保留低位掩码的已知下界，`maskUnder_sound` 在原有 `FactsHold` 前提下证明
冗余掩码可消除。例如短字符串路径 `0 < length ≤ 31` 不再产生虚假的零余数分支，且尾部
地址能化成常量，从而把返回窗口恢复为头部、长度和已清零的尾字拼接。这不是关于 storage
编码规范性的假设。长字符串存在的极端地址回绕仍然保留，尚未全面恢复成 Solidity 级字符串返回。

### 长表达式的分析与显示修复

循环恢复后的 `592cbb7` 版本仍有最长 6,408 字符的行。问题不仅是缺少换行：
最终查询会展开不相关写入，同一个长度或地址公式反复出现，尾字读取也没有复用复制结果。
本轮把内容化简和文本排版分别处理。

**按查询窗口裁剪历史。** [ByteQuery](Decompiler/Memory/ByteQuery.lean) 从最新写入
向前检查：可证明与查询区间不相交的写入被跳过；一个写入完全覆盖查询时，停止展开更早
历史。部分重叠、未知别名和可能回绕的字散布仍保留。它只精简本次查询，不修改供未来查询
使用的完整图。删除数据依赖还须保留求值失败：原始 returndata 源不被判为总能求值，
已保存的 `bytesN` 与其原生产检查点区分处理。`626cf32` 的覆盖检查针对单个写入，不合并多个部分
写入来证明整体覆盖。

**从字循环结果直接取尾字。** 最新写入若来自已捕获的完整 word run，32 字节查询可化为
对结果的切片。常量偏移检查字对齐、完整长度和模地址关系；符号尾字模式检查余数非零及
向上取整长度不回绕。例如 `(D + L) - (L & 31)` 在这些条件下指向最后一个完整写入字。
`L & 31 = 0` 时不能这样处理，因为它指向序列之后。该规则不越过后续写入；MSTORE8
覆盖等情况仍走一般查询。

**按表达式身份共享。** [ByteText](Decompiler/Reading/ByteText.lean) 先统计结构相同的
标量子树；重复的非原子表达式和过长表达式在当前计算点绑定为 `byteScalarN_M`。
键包含采样指令的位置，不能把不同时间的两个 SLOAD 仅因文本相同而合并。每个源检查点
单独构建缓存，分支退出时丢弃内部缓存，避免引用未执行分支中的局部变量。
嵌套分支直接赋给同一结果变量，减少仅用于搬运结果的别名。

**明确展示字节选择。** 大型三元表达式使用惰性的 `if/else`。当前版本不再把每个窗口
展开成逐字节的 `bytes_generate` 程序；连续字段和未被新写入覆盖的旧值有直接形式，
其余情况显示有限覆盖列表。最终排版在块参数解析完成后执行，以 160 列为普通代码的
目标宽度。字符串、长字节常量和 data/metadata 不拆开。网页支持角色说明和覆盖列表折叠。

## 恢复长度、内容与返回字段

`626cf32` 解决了单行数千字符的问题，但每个 WETH getter 仍有近三百行：精确内容图
被原样解释成了逐字节分支。新的处理分三层进行，不能只以“没有 MLOAD”作为完成标准。

**先处理真实路径事实。** `ByteNormalize.normalizeUnder` 使用该执行路径已有的范围事实，
把共同符号基址上的相邻头字段与动态尾段组合成 `concat`，或把已覆盖窗口恢复为 `slice`。
它不会额外假定合法 storage 编码或现实中的 gas 上限。WETH 的空、短字符串返回因此直接
显示为两个或三个字节字段的拼接；短分支不需要一般内存覆盖查询。

**再处理有条件的连续布局。** [ByteLift](Decompiler/Reading/ByteLift.lean) 从实际写入链
选择一个有限候选。条件检查使用自然数地址，明确验证整个 word run 不回绕、字段相邻、
返回起点及长度匹配；最后一个覆盖字可以替换 payload 的尾部。成立时结果只包含捕获值、
拼接和至多一个前缀切片。另一个规则在后续写入均不相交时直接复用较早的完整字段。
这使最终自由指针读取在通常布局中复用原值，而不删除允许极端回绕时的真实覆盖行为。

条件不成立时，`overlay_slice` 的含义为：

```text
overlay_slice(
    start=pointer, length=count,
    background=empty, writes=[
        linear(at=first, data=header),
        word_starts_wrap(at=second, data=payload),
        linear(at=last, data=tail),
    ]
)
```

`writes` 从旧到新排列，后写覆盖先写。`linear` 的字节地址使用自然数；
`word_starts_wrap` 仅将每个 32 字节字的起点按 `2^256` 取模，字内部不再逐字节取模。
查询越过已知内容时使用 background 的补零规则。所有原始数据求值与整字长度检查仍保留，
包括失败的 returndata 源。`lower_source` 证明这个有限表示可以重建原始查询语法。

[ByteLiftGuards](Decompiler/Reading/ByteLiftGuards.lean) 简化恒真条件，实际函数有
`simplify_eval` 全称定理。它保留可能失败的操作数求值，并且只把已有范围能证明不回绕的
word 加减转成自然数加减。没有证明的 payload 末端、返回指针和长度条件继续显示。

**最后复用已经计算的标量。** 内容分析记录每个实际消费者之前可用的复杂纯表达式，
合流只保留全部 incoming 都同意的采样身份；循环和未知入口清除不成立的关系。
名字可跨物理地址向后调用的 helper，依据执行流判断可用性，不能使用 `producerPC < consumerPC`
冒充支配关系。字节布局推理继续使用原算式，显示时再引用已经定义的 `lengthN` 等值。
同一 storage 版本的重复 SLOAD 也使用原样本；SSTORE、CALL/DELEGATECALL 等更新按版本失效。

[ScalarViews](Decompiler/Reading/ScalarViews.lean) 识别旧 packed-bytes 长度的具体算式，
显示为 `(head & 1) == 0 ? (head & 255)/2 : head/2`。识别包括 AND/MUL 的交换顺序，
而不匹配任何 selector、槽或 PC。`packedLength?_sound` 证明实际识别器对所有 256 位字
成立；flag 为短格式但长度超过 31 的非规范值也保留原程序行为。

Router 的重复变量则由统一阅读依赖图处理：`DefUse.operationInputs` 同时供使用次数统计、
需求传播和采样内联使用。被字节捕获替代的物理 RHS 不再重复计数；不同 CALL 字段、真正
重复使用的参数和隐含的 EXTCODECOPY 地址仍是独立依赖。GAS 只有物理相邻的最终消费者
可内联，RETURNDATASIZE 不跨调用或控制流边。

### 256 位地址回绕仍在语义内

固定契约允许任意 storage 内容，不能仅因为常见的 name/symbol 很短，就假定字符串
长度很小。令 `L` 为实际解码的长度，`R = 32 * ceil(L / 32)`；复制目的地与 `R`
有关，而复制末端在极大输入下可能越过 `2^256`，覆盖低地址中的自由内存指针。
固定模型中的 gas 是自然数，也没有在本次变更中增加“gas 不可能很大”的前提。

因此，最终 `MLOAD(0x40)` 不能无条件替换成最初保存的指针。
新的字节图按模 `2^256` 放置每个 32 字节字的**起始地址**，保留重叠时最后一次写入的
结果；一个字内部的后续字节仍按模型的自然数地址写入，不能把它们逐字节取模。
`word_scatter_index` 仍是底层有限字序列的纯索引定义，阅读版的有限覆盖列表直接说明其放置方式。

当前循环准入限制一次序列不超过一个地址周期，并要求用于保存字节序列的长度表达式
不会自身回绕为零。支持不了的形状和预算仍会保守退回显式内存。

累积器描述生成的字节顺序；目标的回绕、覆盖次序及后续观察仍由字节图表示。
因此不能仅因为循环使用 `payload ++ chunk`，就把整个返回区域无条件改成普通连续追加。

## 显示和完整执行的边界

源码顺序视图现在也复用 CBOR 尾部解析，并检查指令边界、前方实际控制流屏障以及
尾段不存在可跳入的 `JUMPDEST`。通过这些条件时，把尾部显示成 data/metadata。
普通落入、JUMPI 的未跳转路径、尾段中的 `JUMPDEST`、PUSH 立即数字节中的伪起点
均不能触发这种展示。原始 source、CODECOPY/CODESIZE 观察及逐指令 SSA 保持完整。

本轮修改的是实现仓库的分析、局部证明与阅读展示，没有新增 Core IR，也没有修改
固定 HIR/base/EVM 修订、Lean 版本、`fullTrace`、准入目标或公理政策。

| 保证 | 本轮的验证方式与范围 |
| --- | --- |
| 实际输出 `.toHIR` 满足固定 `SoundFor fullTrace` | 由固定 base 的 `all_modes`、`default_entry` 独立检查 |
| 实际优化执行入口对应同一 HIR 的完整轨迹 | 固定 base 的 `actual_execution` 独立检查 |
| 稀疏写入、查询、路径范围及字节图的局部语义 | 新增 Lean 定理，经内核检查 |
| 查询窗口的写入历史裁剪 | `ByteQuery.prune_query` 保持 `Option` 查询结果，包括失败；`resolvePruned_sound` 连接已有图不变量 |
| 归一化函数的字节结果 | `ByteNormalize.normalize_bytes` 对任意环境和表达式保持完整 `Option ByteArray`；`normalize_resolves` 连接内存查询关系 |
| 路径条件下的字段拼接与切片 | `normalizeUnder_bytes` 保持失败、长度及所有字节，前提为真实路径满足 `FactsHold` |
| 长度算式的具体显示 | `packedLength?_sound` 针对实际匹配器，对所有 word 值成立 |
| 已计算标量的复用 | `ScalarNames.scalar_eval/value_eval`，前提为可用名称与原样本一致；可用关系传播另有实际执行回归 |
| 有限覆盖列表与条件化字段候选 | `lower_source` 重建原式；`linear_checked`、`append_covered`、`tail_prefix`、`covering_checked`、`preserve_checked` 证明局部组合关系 |
| 条件化候选的完整 checker 到结果等价桥接 | **尚无完整 Lean 定理**；独立覆盖 oracle 与真实 WETH 检查点测试验证实际 checker 和 fast 结果，不能把局部定理当成整个 checker 的证明 |
| 删除恒真布局条件 | `ByteLiftGuards.simplify_eval` 对所有环境保持原 tests 的结果，包括失败 |
| 保留低位掩码内的已知范围、消去冗余掩码 | `Range.land_sound` 与 `maskUnder_sound`；后者仍要求既有 `FactsHold`，不假设任意路径事实正确 |
| 字循环尾字和模偏移读取 | `ByteWordQueryFacts` 证明数值地址及字节切片关系，带长度、对齐与范围前提 |
| 整段字写入与循环前源快照的对应 | 字放置、时间不破坏条件和 post-loop 算术的局部 Lean 定理 |
| 字节累积器与既有字节值的对应 | `ByteBuilderFacts` 中按迭代次数归纳的局部定理，带源读取及长度前提 |
| 真实 getter 中恢复字节的内容 | 在实际执行检查点逐个比较恢复值与 EVM 内存 |
| 整个分析器、结构检测器及最终文本重新执行的语义 | **尚无端到端 Lean 定理**；闭合检查和回归不能冒充这一保证 |

主要新增定理包括 `Heap.erase_sound`、`Heap.write_sound`、`boundsWith_sound`、
`ByteImage.resolve_sound`、`Sequence.imageWrite_words` 和
`Sequence.imageWrite_copyWords`。前提分别要求已有抽象事实成立、相应表达式能求值、
区间或时间顺序条件成立；不是没有前提的万能内存优化定理。

[ByteBuilderFacts](Decompiler/Memory/ByteBuilderFacts.lean) 的 `Builder.storage_sound`
证明逐字追加等于 `Sequence.storageWords`，包含存储键回绕；`storage_from_reads` 另要求
每次实际 SLOAD 与所用快照的对应键一致。`copy_sound` 证明逐片追加等于源的精确补零切片，
`copy_byLength` 在源长度能整除 32 时证明它重建整个源。它们只描述字节结果，
不包含 gas、异常轨迹，也没有证明结构识别器、完整分析器或最终文本解释器。

[ByteQueryFacts](Decompiler/Memory/ByteQueryFacts.lean) 中的 `prune_query` 是对实际
裁剪函数的全称定理；[ByteWordQueryFacts](Decompiler/Memory/ByteWordQueryFacts.lean)
则证明尾字规则用到的局部数值关系。后者没有把整个路径事实推导器和 `wordRunQuery`
识别过程连接成一条无前提定理。共享和排版同样没有新增最终文本的完整语义定理；作用域、
采样时机与实际内容另由回归检查。

## 本地回归

新增测试不仅检查最终文本里没有内存关键字，也检查真实内容计划存在并与实际内存一致：

- WETH name/symbol 共 52 个 getter 执行案例，长度涵盖 0、1、2、7、31、32、33、
  63、64、65、96、127、128、129；包含非规范 storage 编码、短/长 flag 和脏 padding。
- 7 种 post-loop 布局 × 9 种长度，共 63 次执行检查，覆盖不同初始游标和
  memory/storage 来源；另有回绕复制的正反例。
- 缩小地址环上的逐字写入 oracle，包含未对齐起点、多周期和溢出到模数以外的字内字节。
- 在真实 `2^256` 边界附近只查询少量字节，无巨大数组分配。
- 改变基本块物理排列的向后 DAG、三路合流、无法摘要的循环与预算耗尽。
- 部分覆盖、符号区间、真实未知 CALL 输出，以及循环改写后的直接/嵌套退出绑定。
- 字节累积循环的初始化、逐轮 chunk、追加和下游引用；源捕获一次、分支惰性及后测至少一轮。
- 在真实循环入口运行可执行累积器模型，独立收集每次 SLOAD/MLOAD 的 chunk，核对每次 MSTORE 和循环出口字节；同一检查覆盖全部 WETH getter 案例。
- 两个阅读视图的零显式内存断言；浏览器完整输出与 CLI 对照、变量说明和折叠交互。
- 可分离元数据正例，以及可达、可跳入和未对齐尾段的反例。
- 查询裁剪的独立逐字节 oracle：相离、完整/部分覆盖、符号基址、未知别名、回绕、失败和惰性选择。
- 可重定位的 memory/storage/self-copy 尾字夹具，包含不同长度和后续单字节覆盖；恢复值与实际内存逐次比较。
- 同一短地址公式多次使用、SLOAD 后修改 storage、两次 CALL 之间捕获旧 returndata，以及分支和生成器的局部绑定。
- 两个 WETH 阅读视图的 160 列普通代码、两个真实存储累积循环和零显式内存；纯复制复用源值，同一采样复用与不同采样位置不合并的对照。
- 字节归一化的 145 个表达式/环境组合，包含独立的部分覆盖拼接预期、失败、惰性选择和模边界反例。
- 字节捕获后的纯别名、真正重复的操作数、跨存储写入的旧值，以及 GAS/RETURNDATASIZE 的相邻、跨效果、跨块和重复使用反例。
- 循环初值与最终值分别使用、最后一次 ADD 别名、其他块转发、EXTCODECOPY 隐含地址、CALL 输入与输出地址，以及未知依赖退回旧接口。
- 两个真实 WETH getter 的 22 组额外执行，包含 0/1/7/31/32/33/63/64/65/95 字节及非规范短 flag；在实际消费者处比较简化候选与真实内存，并要求正常长路径确实命中候选，避免永远失败的展示条件。
- 条件化布局的独立有限写入 oracle，覆盖回绕、字内越过模数、源缓冲恰与返回字段相邻、旧字段保留、尾字覆盖、空值及失败源。
- 可用纯表达式在单臂分支、共同分支、storage 更新、DELEGATECALL、向低 PC 的 helper 和动态循环中的对照。

运行入口为 `lake build`、`lake test` 和 `CHROMIUM_PATH=... npm --prefix ../lean-evm-decompiler-web/Tests/browser test`。
`lake env leanchecker --fresh Decompiler` 额外复查公共模块及新增局部证明的完整依赖。
固定 base 的验收只检查固定执行契约的依赖闭包，与这条新增证明复查分别记录；
验收方式见 [SoundnessBase.md](SoundnessBase.md)。

## 结果与代价

### 本轮：从逐字节历史到字段与有限覆盖

以下数据来自 2026-12-08 最终 guard 修复后的 native 输出。每个单元格按
`626cf32 基线 → 本轮` 排列，两个阅读视图分别完整统计：

| 样本 / 视图 | 展开行数 | UTF-8 字节数 | `bytes_generate` | `word_scatter_index` | 实际 storage 循环 |
| --- | ---: | ---: | ---: | ---: | ---: |
| WETH 结构化 | 704 → 429 | 43,920 → 23,894 | 12 → 0 | 16 → 0 | 2 → 2 |
| WETH 源顺序 | 956 → 657 | 45,315 → 26,447 | 12 → 0 | 16 → 0 | 2 → 2 |
| Router 结构化 | 18,227 → 17,127 | 1,253,254 → 1,133,326 | 248 → 0 | 0 → 0 | 0 → 0 |
| Router 源顺序 | 5,658 → 5,353 | 260,493 → 232,410 | 62 → 0 | 0 → 0 | 0 → 0 |

WETH 两个视图的最长行仍为 160，显式内存标记均为零。每个视图的累积循环总数从四个降到
两个，删除的是两个完整字节值的纯复制；实际 SLOAD 循环保持两个。
WETH 每个视图保留八个有限 `overlay_slice`，分别处理两个 getter 的自由指针查询和
返回查询中的重叠 / 回绕回退。Router 则保留 248 / 62 个有限覆盖查询；它的显式内存标记
数量仍为 4,246 / 549。本轮没有把 Router 尚未恢复的内存消费者隐藏起来。

| 完整结构化 getter | 基线行数 | 本轮行数 | 基线 UTF-8 字节数 | 本轮 UTF-8 字节数 |
| --- | ---: | ---: | ---: | ---: |
| WETH `name()` | 292 | 155 | 18,950 | 8,947 |
| WETH `symbol()` | 292 | 155 | 18,957 | 8,954 |

每个 getter 的行数减少 46.9%；`name()` 的字节数减少 52.8%。这是完整展开文本的变化，
没有通过默认折叠省掉回退。读取头部、解码长度、构造 payload 和返回字段都能直接看到，
但 **155 行仍不是简洁的高层 getter**。以 `name()` 为例，41 行用于最后自由指针读取的
保留 / 覆盖判断，65 行用于返回布局的分支、条件、拼接、回退和最终 RETURN，合计 106 行；
其余 49 行是外层分支、头部、存储循环、字段准备和尾字处理。回绕与覆盖的语义必须保留，
不等于这些判断必须重复打印成 106 行。进一步共享条件、合并分支和清理循环退出别名仍有
改进空间，不能仅凭零内存关键字或零生成器就声称可读性目标已全部完成。

下面三个代码块分别是本轮 WETH `name()` 输出中的**连续原文摘录**，没有用手写
Solidity 或重新命名的理想化伪代码替代。第一段展示实际采样的存储头与长度：

```text
            storageHead1249 = evm.sload(0)
            length1266 = ((storageHead1249 & 1) == 0 ? ((storageHead1249 & 0xff) / 2) : (storageHead1249 / 2))
            wordCount1275 = evm.div((0x1f + length1266), 0x20)
            paddedLength1276 = (wordCount1275 * 0x20)
            mem64 = (0x60 + (0x20 + paddedLength1276))
            bytes1288 = be32(mem64)
            mem96 = length1266
            bytes1295 = be32(mem96)
```

第二段来自长度大于 31 的分支。payload 在真实循环体中通过 SLOAD 产生，而不是事先
计算后再留下一个空循环：

```text
                    firstKey1366 = v1364
                    wordCount1366 = wordCount1275
                    bytes1366 = empty
                    for (i1366 = 0; i1366 < wordCount1366; i1366 += 1) {
                        chunk1366 = be32(evm.sload(add256(firstKey1366, i1366)))
                        bytes1366 = bytes1366 ++ chunk1366
                    }
```

第三段来自长 payload 无需额外尾字覆盖的返回路径。原输出明确保留布局 guard，成立后
才拼接已经产生的 ABI 偏移字段、长度字段和 payload。`length(bytes241)` 查询已捕获值，
不会为了重算长度而重新展开其 storage 来源：

```text
                        if (nat(byteScalar326_7) + length(bytes241)) <= 2^256 &&
                            nat(v321) == nat(byteScalar326_9) &&
                            nat(byteScalar326_9) <= (nat(byteScalar326_7) + length(bytes241)) &&
                            nat((byteScalar326_8 - v321)) == ((nat(byteScalar326_7) + length(bytes241)) - nat(byteScalar326_9)) {
                            bytePart326_0 = (bytes217 ++ (bytes223 ++ bytes241))
```

这段摘录之后的实际 `else` 是有限覆盖回退；有尾部脏字节时另一路拼接 payload 前缀与
清零后的 `bytes307`。短内容和空内容直接拼接相应字段。不能将上面的成功分支描述成对
任意 storage 状态都成立的无条件 ABI 返回。

Router 的 `v20273`、`v20281`、`v20372`、`v20398` 在基线结构化输出中各有两处定义，
在源顺序输出中各有一处定义；本轮两个视图中，这四个名字的定义和引用都为零。
用户指出的结构化上下文实际输出为 `bytes20278 = be32(v3374)`、
`bytes20286 = be32(0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2)`、
STATICCALL 的 `gas=evm.gas()` 和 `require(evm.returndatasize() >= 0x20, failure_data = empty)`。
共享 helper 的源顺序视图仍使用 `be32((0xffffffffffffffffffffffffffffffffffffffff & in@20210[5]))` 与
`be32((0xffffffffffffffffffffffffffffffffffffffff & in@20210[4]))`；
没有把某一调用上下文的 `v3374` 或 WETH 地址全局替换进去。

另外，完整基线中的 `require(v3404 >= v13230, on_fail { ... })` 已在 EXPIRED revert 后
闭合，后续 factory STATICCALL 位于其外。字节码也对应 `TIMESTAMP`、`LT`、`ISZERO`、
`JUMPI`，失败落到 PC 13339 的 `REVERT`，成功跳至 PC 13340。这个分支结构不是本轮新修复的
问题；仅凭缺少中间失败正文及闭合符号的节选，不能认定 factory 调用被放进了失败分支。

### 本轮输出的统计口径与重跑方式

本轮以已构建、工作树干净的 `626cf329957cb3766ce5cb9279018772661e77e9` 为基线，
比较同一 fixture 的完整 native CLI 文本。行数包含空行、所有分支、回退和辅助段；
UTF-8 字节数包含末尾换行，不计网页折叠或软换行。getter 行数只统计结构化视图中
该 selector 的完整分支，从 `0x... => {` 到同层的 `}`，两行边界均计入。
源顺序视图的同一个 getter 分散在调用点和 helper 段中，因此表中对它报告完整文件，
不将一个连续片段冒充完整 getter。

“实际 storage 循环”必须在正文中同时包含 `chunkN = be32(evm.sload(...))`
和 `bytesN = bytesN ++ chunkN`。基线每个 WETH 阅读视图有四个累积循环，
其中两个读取 storage，另两个只是复制已有字节值；不能把本轮的四减二描述为删除了
两个真实存储读取循环。`bytes_generate` 和 `word_scatter_index` 按实际调用文本计数。
本轮只比较恢复结果与文本规模，没有在并发构建环境中测量或声称运行时间、RSS 改善。

两份 checkout 中的 fixture 文件 SHA-256 一致：

| Fixture | SHA-256 |
| --- | --- |
| `Tests/Fixtures/weth9.hex` | `9c364833caa02e018eceb88164356a2b79a883d6ca6190f1a6351f2444e1ac1a` |
| `Tests/Fixtures/router02.hex` | `873d992dbe66ae18fadd79e654f58b30fb65b75b6fc4ac1bfc4019f19281feae` |

在本轮 checkout 中执行以下命令；`baseline_dir` 指向上述基线的独立 checkout，
其中已经运行 `lake build decompile`。本轮可执行文件同样由 `lake build decompile` 产生。
基线二进制 SHA-256 为 `1a5b2c812d5ff795d85dff503c6e66f13b4dde6c3688fba92920c494fbe41e30`。
本轮最终测量二进制 SHA-256 为 `a40b7e187b7098be99f1407502ec4f0fb3f956581a2c3813877ad0e647d7516b`。

```sh
baseline_dir=../reader-baseline
output_dir=/tmp/reader-values-comparison
mkdir -p "$output_dir"
git -C "$baseline_dir" rev-parse HEAD

emit_readings() {
    "$1" --file Tests/Fixtures/weth9.hex > "$output_dir/$2-weth-structured.txt"
    "$1" --source-order --file Tests/Fixtures/weth9.hex > "$output_dir/$2-weth-source-order.txt"
    "$1" --file Tests/Fixtures/router02.hex > "$output_dir/$2-router-structured.txt"
    "$1" --source-order --file Tests/Fixtures/router02.hex > "$output_dir/$2-router-source-order.txt"
}
emit_readings "$baseline_dir/.lake/build/bin/decompile" baseline
emit_readings .lake/build/bin/decompile current
wc -l -c "$output_dir"/*.txt
```

下面的统计保留实际输出，不先删生成器、回退或“无趣”分支。完整 getter 使用同层闭合
花括号划定，循环还检查正文中的实际读取和追加，便于复核表中的口径：

```python
from pathlib import Path
import re

def block(lines, start):
    indent = len(lines[start]) - len(lines[start].lstrip())
    end = next(i for i in range(start + 1, len(lines))
               if lines[i] == " " * indent + "}")
    return lines[start:end + 1]

for path in sorted(Path("/tmp/reader-values-comparison").glob("*.txt")):
    raw = path.read_bytes()
    text = raw.decode("utf-8")
    lines = text.splitlines()
    loops = storage = 0
    for start, line in enumerate(lines):
        match = re.fullmatch(
            r" *for \(i(\d+) = 0; i\1 < wordCount\1; i\1 \+= 1\) \{", line)
        if not match:
            continue
        loops += 1
        pc = match[1]
        body = "\n".join(block(lines, start))
        storage += (f"chunk{pc} = be32(evm.sload(" in body and
                    f"bytes{pc} = bytes{pc} ++ chunk{pc}" in body)
    print(path.name, "lines", len(lines), "utf8_bytes", len(raw),
          "bytes_generate", len(re.findall(r"\bbytes_generate\(", text)),
          "word_scatter_index", len(re.findall(r"\bword_scatter_index\(", text)),
          "accumulator_loops", loops, "actual_storage_loops", storage)
    if "weth-structured" in path.name:
        for name, selector in [("name", "06fdde03"), ("symbol", "95d89b41")]:
            start = next(i for i, line in enumerate(lines)
                         if line.strip() == f"0x{selector} => {{")
            getter = "\n".join(block(lines, start)) + "\n"
            print(" ", name, "lines", len(getter.splitlines()),
                  "utf8_bytes", len(getter.encode("utf-8")))
```

### 历史：`626cf32` 长表达式修复

以下对比使用 `592cbb7` 与 `626cf32` 的 native 输出。此节保留历史测量，统计完整展开文本，包括分支、局部
绑定及辅助段；没有通过网页自动折行或默认折叠隐藏长行。

| 指标 | `592cbb7` | `626cf32` |
| --- | ---: | ---: |
| WETH 结构化最长行 | 6,408 | 160 |
| WETH 源顺序最长行 | 6,396 | 160 |
| 结构化视图超过 160 列的行 | 12 | 0 |
| 源顺序视图超过 160 列的行 | 14 | 0 |
| 单个 name RETURN 查询中的重复长度公式 | 23 | 1 |
| 结构化视图展开行数 | 240 | 704 |
| 结构化视图 UTF-8 字节数 | 37,190 | 43,920 |
| 源顺序视图展开行数 | 492 | 956 |
| 源顺序视图 UTF-8 字节数 | 44,173 | 45,315 |
| 每个阅读视图的字节累积循环数 | 4 | 4 |
| 每个阅读视图的显式内存操作数 | 0 | 0 |

更短的单行不等于更少的完整文本。分支块、缩进和显式局部名称增加了总行数与字节数；
真正消除的内容是无关写入、重复计算和尾字的完整图查询。仍然必须表达的极端回绕与覆盖
条件被展开为可逐层阅读的分支，最终 `return_bytes` 引用对应结果变量。

该次新增 82 个通用程序/输入案例：48 个尾字布局与覆写组合、16 个标量共享案例、6 个
跨 CALL 的旧 returndata 案例和 12 个条件来源案例。另有独立窗口字节 oracle、模边界
与拒绝规则对照、两个 WETH 阅读视图和真实浏览器回归；原有 getter 与循环执行回归保留。

使用预编译 CLI，同机交替各测三次；测量时没有并发构建、内核复查或回归测试：

| 样本 | `592cbb7` 中位时间 | `626cf32` 中位时间 | 原峰值 RSS | `626cf32` 峰值 RSS |
| --- | ---: | ---: | ---: | ---: |
| WETH9 | 0.2069 秒 | 0.2181 秒 | 71.58 MiB | 73.12 MiB |
| Router02 | 9.8062 秒 | 9.1859 秒 | 202.68 MiB | 206.24 MiB |

WETH 当时的中位数增加约 11 毫秒。Router02 的结构化 `mload` 数从 1,545 降为 1,529，
其 MSTORE、原始内存 RETURN/REVERT 数不变，说明同一套规则也改善了另一个合约的查询。
Router 展开文本从 988,622 增至 1,253,254 字节；其普通代码通过 160 列浏览器检查，
不可拆的字面量与数据仍可能更长，全文件最大行为 886。三次样本不能证明稳定加速或退化。
原始样本、二进制 SHA-256 和两种 WETH 视图的统计见
[历史长表达式基准](benchmarks/byte-readability.json)。

### 历史：恢复累积循环

以下是同一个 WETH fixture 的完整展开文本，不只统计单独的字符串 getter。
PR #22 初版为 `a14d0223`；累积循环展示为 `592cbb7`。这两列均为历史记录：

| 指标 | PR #21 | PR #22 初版（历史） | `592cbb7` 累积循环（历史） |
| --- | ---: | ---: | ---: |
| 结构化视图 MLOAD | 4 | 0 | 0 |
| 结构化视图 MSTORE | 18 | 0 | 0 |
| 结构化视图原始内存 RETURN | 2 | 0 | 0 |
| 结构化视图展开行数 | 229 | 216 | 240 |
| 结构化视图 UTF-8 字节数 | 10,381 | 54,932 | 37,190 |
| 源顺序视图显式内存标记合计 | 27 | 0 | 0 |
| 源顺序视图展开行数 | 479 | 468 | 492 |
| 源顺序视图 UTF-8 字节数 | 15,721 | 62,203 | 44,173 |
| 每个阅读视图的字节累积循环数 | — | 0 | 4 |
| 每个阅读视图的 `storage_words_at` 数 | — | 2 | 0 |

显式内存标记合计包含原始字节消费者，故不是唯一源指令数量。
源码顺序原有的三个尾部内存消费者位于经过检查的 metadata 中，改成数据注释；
其余变化来自真正的内容分析。底层 source 和 SSA 仍包含这段元数据。

当时用 PR #22 初版与 `592cbb7` 预编译 CLI 交替运行各三次，测量时没有并发构建或测试：

| 样本 | PR #22 初版时间 | `592cbb7` 时间 | 初版峰值 RSS | `592cbb7` 峰值 RSS |
| --- | ---: | ---: | ---: | ---: |
| WETH9 | 0.1814 秒 | 0.1937 秒 | 75.29 MiB | 72.23 MiB |
| Router02 | 9.0602 秒 | 8.6285 秒 | 207.18 MiB | 203.53 MiB |

WETH 当时的中位数增加约 12 毫秒；结构化输出从 54,932 降为 37,190 字节，最长一行从
9,867 降为 6,408 字符。Router02 当时的内容指标与初版相同。三次样本不足以把时间和 RSS
差异解释为稳定的性能改进或退化；该次主要改变循环展示与表达式共享。原始样本和二进制
SHA-256 见 [累积循环基准数据](benchmarks/byte-builders.json)。

以下运行时间、RSS 及 Router02 数据保留自 **PR #22 初版的历史测量**，不代表本次
累积循环展示的性能。比较使用 PR #21 与初版可执行文件，各样本交替运行三次，取中位数，
测量时不同时运行构建或测试。

| 样本 | PR #21 时间 | PR #22 初版时间 | PR #21 峰值 RSS | PR #22 初版峰值 RSS |
| --- | ---: | ---: | ---: | ---: |
| WETH9 | 0.1309 秒 | 0.1832 秒 | 71.85 MiB | 70.12 MiB |
| Router02 | 8.4082 秒 | 8.2047 秒 | 201.86 MiB | 203.41 MiB |

WETH 初版测量增加约 52 毫秒，约 40%；这是当时额外内容分析与更大文本的可见代价。
Router 的约 2.4% 时间下降不足以在三次样本下声称稳定加速；RSS 的小幅变化也不宜
解释为稳定改进。测量不含构建时间。原始样本、两个可执行文件的 SHA-256 与环境记录见
[基准数据](benchmarks/byte-content-fixpoint.json)，可用
[bench_memory_reading.py](Tests/bench_memory_reading.py) 重跑。

初版中，同一套规则也改善 Router02：MLOAD 从 1,585 到 1,545，MSTORE
从 2,312 到 2,272，原始内存 REVERT 从 326 到 318。其展开行数从 11,687 到 11,737，
字节数从 787,855 到 988,622；显式内存减少依然可能伴随更多值绑定和更长表达式。

消除显式内存并不自动使所有表达式更简短。以上历史输出中的逐字节生成式已由本轮的
字段拼接和有限覆盖列表取代；极端地址情况仍有明确回退。输出保留真实存储读取循环、
ABI 字段和尾字处理，并未声称可以对任意 storage 状态无条件还原成一行 Solidity getter。

还有一个通用精度限制：上下文不敏感的 CFG 可能把共享 helper 的调用关系组成保守的
循环。未获得摘要时，SCC 入口清除内容会损失精度。本轮没有为消除 WETH 的内存操作
而解除这种保护，也不声称所有合约都已经能消除显式内存。
