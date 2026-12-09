# Router 内存阅读：能力边界与可复现比较

本轮工作从 PR #35 的
`9bff02467b60786e3d2b806e9d3472cc0b89540e` 开始。目标是让字节内容关系、
控制流上下文和残留内存需求互相衔接，减少仍依赖物理内存的阅读表达式。
它不依赖 Router 的 selector、特定 PC、分配地址或代码哈希；Router02 和 WETH9
是实际精度与展示验收样本。

本页不记录尚未测量的最终输出数字。最终比较应使用冻结版本的原生二进制，
保留完整命令、二进制和输入哈希，以及全部 profile/view 组合的结果。

## 已知内容如何传到消费者

字节内容分析（byte-content analysis）需要同时保持地址、字节值和动态绑定的身份。
同一个物理 PC 在共享 helper 或下一轮循环中可以再次执行；两个名为 `bytesN` 的动态
值不能仅因 PC 相同就被当成同一个旧快照。

- [ByteControl](Decompiler/Memory/ByteControl.lean) 从匹配实际源程序的范围证书
  保留完整控制上下文，减少把不同 helper 调用拼成虚假循环的情况。最终发布仍将
  同一物理指令的全部实际上下文重新汇合，不能由最后处理的上下文覆盖其他结果。
- [ByteFrame](Decompiler/Memory/ByteFrame.lean) 在会重新绑定源定义的位置退休
  相关事实，循环投影保留有证明的独立区域。普通源快照与 region 参数版本使用
  不同的退休谓词，header 的数值 PC 不替代版本身份。
- [ByteCall](Decompiler/Memory/ByteCall.lean) 与
  [ByteRegionPatch](Decompiler/Memory/ByteRegionPatch.lean) 使用 CALL 真正返回的
  前缀更新内容。输出容量只约束最多复制多少字节，短返回仍保留原窗口的尾部。
  CALL 输入使用调用前的内存；输出快照在调用者恢复后才绑定。
- [ByteObservedWord](Decompiler/Memory/ByteObservedWord.lean) 记录成功 `MLOAD`
  已经观察到的 32 字节。原始读取仍在自己的检查点执行；已经恢复为字节表达式、
  但尚不能化成标量的读取，也保留其解码后的标量身份。后面的同址读取因此可以
  复用前一个采样值，让长度检查与分配长度指向同一个值。写入、可能的别名覆盖
  和再次执行同一个采样 PC 仍会使旧关系失效。它不是一次虚构的内存写入。
- [ByteLoopRegions](Decompiler/Memory/ByteLoopRegions.lean) 从已闭合的第一遍分析
  提出完整区域的坐标。第二遍使用固定参数，并重新检查每条入边的完整内容。
  [ByteRegionPhi](Decompiler/Memory/ByteRegionPhi.lean) 的参数传递先在同一旧环境
  冻结全部右侧值，再同时安装新版本；没有用任意内存读取补全缺失的字节。

区域参数（region parameter）只有在首次入口和全部回边都有真实来源时才可发布。
同一物理 header 的非循环上下文也属于这个检查范围。某条入边无法提供完整窗口，
或者不同上下文没有可表达的公共值时，分析会拒绝相应参数或回到已闭合的计划。
这项能力不意味着任意循环、任意别名关系或变化的区域长度都能恢复。

### 一般数组计算具体恢复什么

这里的“数组”是有完整内容来源、稳定基址和长度的字节区域。每轮的元素值可以
经过算术计算、取自另一个元素，或者依赖外部调用。分析不要求循环体只是原样复制。
在自然地址边界与下标范围成立时，`ByteIndexedRegion` 将读写表示为区域内的
32 字节元素操作；其他可能重叠的写入使用精确的有限覆盖表达式。无法满足前提时
保留物理读取，不凭合约名称假定内存布局。

前驱传参使用 `phi_bytes` 表示同时绑定。它先在所选前驱的旧环境中计算全部参数，
再一起绑定新区域版本。因而两个区域互换、CALL 恰好是回边的最后一条指令，以及
同一 helper 在不同调用点执行，都不能把旧版本误当成新版本。打印中的
`overlay_image`、`patch_window` 是这些不可变字节值的紧凑表达；它们的求值等式
由 [ByteImageView](Decompiler/Reading/ByteImageView.lean) 检查。

长度关系是另一个独立前提。例如，首次解码检查 `length >= 2` 后，再次解码相同
内存不能生成一个毫无关联的新长度。否则“零长度初始化分支”仍会参与合流，使
完整数组来源丢失。读取观察规则修复的是这一标量身份关系，不是把某个 Router
检查的含义硬编码进分析。

[ByteCoordinates](Decompiler/Memory/ByteCoordinates.lean) 进一步把已成功解码的
真实 `MLOAD` 作为共享坐标。多个调用者可以分别以不同的输入长度表达同一个
helper 的数组窗口；进入 helper 后，统一使用该处实际采样的长度与分配指针。
这个统一要求已有采样方程和可证明的自然数偏移，不凭不同调用者的 SSA 名字
猜测数值相等。旧采样失效、控制流合流和循环重新绑定仍按原规则退休这些方程。
这让完整数组区域能够跨多个调用者传递，但元素读还须单独满足长度与不相交条件。

### 地址回绕、路径条件和资源前提

EVM 的地址表达式按 256 位字计算，但内存窗口使用自然数区间。表达式看起来是
`base + 32 * i`，不代表加法一定没有回绕，也不代表 `i` 已在数组范围内。
[ByteWordOffset](Decompiler/Memory/ByteWordOffset.lean) 先给重结合和交换操作数的
地址计算提供共同的字语义；索引恢复仍要求整个区域的边界和严格的下标检查。

[ByteModularSeparation](Decompiler/Memory/ByteModularSeparation.lean) 另行处理
模偏移的分离关系。若 `q = (p + d) mod 2^256`、第一个窗口长度不大于 `d`，且
`d + 第二个窗口长度 <= 2^256`，两个自然数窗口可以证明不重叠。该结论允许起始
地址的加法回绕，却没有把跨过边界的内存窗口改成环形内存，也没有假定自由内存
指针总是大于 128。

[BytePredicate](Decompiler/Memory/BytePredicate.lean) 从实际成功求值的条件中
提取事实：按位 `OR(a, b)` 为零时，`a` 和 `b` 都为零；非零 OR 或零 AND
不具备这种推理规则。`ISZERO` 只归一化谓词的方向，原指令的求值和异常行为
保持不变。[BytePathFactsSound](Decompiler/Memory/BytePathFactsSound.lean) 将
这些条件连接到生产函数实际生成的 LT、GT、EQ 操作数范围。

[ByteResourceContext](Decompiler/Memory/ByteResourceContext.lean) 在 `evm64` 阅读
条件下使用已经完成的真实 `MSTORE`，为其后消费者提供地址上界。它要求入口 gas
约束、真实执行中的成功写入，以及仍是同一动态值的地址。当前操作自己尚未成功、
未来可能执行的操作、被重新绑定的旧地址都不能提供这个证据。`unrestricted`
上下文精确返回原有事实，不悄悄采用这个资源假设。

### CALL 的字节结果与执行 HIR

CALL、CALLCODE、DELEGATECALL、STATICCALL 都有独立的不可变返回数据绑定。
阅读层可以显示 `(ok, returndataN) = evm.call(..., input_data=...)`。完整返回数据
与调用的物理输出窗口仍是两个概念：实际覆盖长度是
`min(output_capacity, returndata.length)`。输出容量为零不表示返回数据为空。
当后续物理消费者仍需输出窗口时，offset/capacity 继续显示；已完全由字节值承接的
窗口可以省略这些显示参数，原执行中的写入、内存扩展与异常行为仍然保留。

这些绑定和区域参数属于分析与阅读接口。固定可执行 HIR 的 CALL 构造、程序语言
语义和实际公共 `toHIR` 对象没有因此改成另一套语言。

路径条件的 32 项预算也不再表示“清空全部已知内存”。
[BoundedHistory](Decompiler/BoundedHistory.lean) 只遗忘较早条件，并证明保留项来自
原有证据。新重叠的路径仍需合流，条件表达式不得使用已经遗忘的谓词。这项列表
定理不能替代整个分析状态对实际执行的覆盖前提。

## 残留读取如何决定保留哪些写入

[ResidualDemand](Decompiler/Memory/ResidualDemand.lean) 从仍需物理内存的真实消费者
反向传播字节需求。数值范围与稳定的符号基址分别保留；只有能够证明覆盖的写入才
切断其对应需求。跨过会重新绑定该地址来源的位置时，符号关系退回保守描述。

[ResidualControl](Decompiler/Memory/ResidualControl.lean) 将源范围证书中的每个实际
指令上下文及其转移映射为反向边。同一物理 reader 的全部上下文同时产生需求，
而不能挑一个调用者作为代表。动态绑定的退休仍使用实际源 PC，context 数组下标
不充当指令身份。图检查或预算失败时，使用原物理图或保留全部可能写入；没有通过
缺少前驱边来制造“无历史写入”的结论。

例如，后面的 `mstore(p + 32, y)` 可以在已证明自然地址距离成立时覆盖同一窗口的
旧值；不能仅凭 EVM 模加法的代数等式，就假设 `p + 32` 没有回绕。
CALL 的输出容量也不能作为必定覆盖整个窗口的证据。
内存扩展、`MSIZE`、gas 和异常仍由原执行路径处理，阅读中省略某个写入不等于
删除其 EVM 执行效果。

诊断来自生产管线中的实际消费者与反向传播：保留的 writer PCs、符号身份丢失、
需求切断和预算回退属于可检查的分析记录。它们不是另跑一个模拟分析后生成的解释。
查看当前 CLI 的报告可用：

```sh
.lake/build/bin/decompile --source-order --reading-context evm64 \
  --memory-diagnostics /tmp/router-memory-diagnostics.json \
  --file Tests/Fixtures/router02.hex
```

## 已省略的字节定义如何继续恢复标量

捕获定义的历史可用性与最终是否打印这个定义是两个不同问题。一个旧 `bytesN`
在早期分析时存在，后续被内联并删除后，不能仅凭历史可用列表再次引用它。
最终命名检查仍要求被引用的捕获实际存在于公开定义集合。

对可以安全展开的定义，[Presentation](Decompiler/Memory/Presentation.lean)
单独保存当前源程序生成的原始捕获方程。[Projection](Decompiler/Projection.lean)
先检查原右侧从生产者到消费者没有失效，再按生产者处的标量名字和别名准备右侧，
最后重新检查作用域、字节依赖和准备后表达式的生命周期。因此，已有的长度标量
可以重新出现，已删除的快照名字不会被复活。原始 source 采样、CALL 的实时返回
前缀和跨版本 region 都不能借这条路径移动采样点。

如果源码顺序视图的历史加载布局确实需要某个原始存储快照，
[CaptureDefinitions](Decompiler/Reading/CaptureDefinitions.lean) 只在原来的
`MSTORE` / `MSTORE8` 位置重新物化注册表中已有的字或字节定义。现有定义优先，
不存在的方程不会补成空字节；任意布局表达式、CALL 前缀或其他 region 值不能
冒充原始存储快照。恢复后仍经过最终定义和生命周期检查。

[ScalarCopies](Decompiler/Reading/ScalarCopies.lean) 则沿已经接受的常量与复制
关系寻找最终标量定义。例如，一个 PUSH 常量原本已经内联为 `7`，字节解码不能
把它重新打印成没有定义的 `vN`。复制链中的每一步都检查原采样是否仍可使用；
复杂表达式、环和预算耗尽拒绝新增别名。对应定理分别保证返回的 word 名称没有
尚待内联的 RHS，并在明确的源采样方程前提下保持解码数值。

## 命名、闭合与语义证明分别检查什么

[ByteDefinitions](Decompiler/Memory/ByteDefinitions.lean) 检查最终公共命名空间：
消费者、加载、capture RHS 和 region 入边 RHS 的 `saved` 依赖必须有定义，
需要的 CALL 快照必须对应实际源 CALL 及其原始输出操作数。
RETURNDATACOPY 可以在自己的复制检查点采样 live returndata，包括此前没有 CALL
而 buffer 为空的情况；不能因此把一个已捕获值改成之后重新读取 live returndata。

region 的定义存在与可用性还须单独检查。其数学求值器可以将默认空数组补零，
所以“表达式能求值且长度吻合”不能证明这个版本已经初始化。
最终阅读接口还需要正确的源边、标量作用域和同时赋值；检查拒绝时保留物理表示。

三个结论不能混用：

1. `closed = true` 表示生产工作队列的最终输入和每条传播边经过重新核对，
   不能单独推出转移函数的字节事实正确。
2. 字节查询、区域更新、同时绑定和生命周期定理说明实际实现函数在各自明确前提下
   的语义。源适配器必须提供真实 heap、路径事实、快照和边覆盖等前提。
3. 固定 HIR 的实际执行仍通过原有 `DecompilerBase.Correct` / `fullTrace` 边界
   独立验收。这些阅读能力没有新增整个打印文本到 EVM 的端到端等价定理。

## 预算计数不是 CPU 时间

`content.analysisCost` 是分析器显式累计的图构造、转移调度和闭合重放等工作量。
它不是秒数、CPU 指令数或所有内部操作的完整上界。表达式比较、查询、候选发现、
额外发布检查和实际分配等工作不一定各自计入这个数；不能用它代替原生运行测量。

上下文分析失败时，可以使用完整的物理图重新求解。region 精度尝试则从已闭合的
baseline 开始；每次 region 重试有独立的分析预算，不共享一个总额度。
`contextAttemptCost` 与 `regionAttemptCost` 保存相应额外尝试中已计量的成本。
因此单次 `analysisCost` 不代表整次 CLI 请求的总工作量，也不代表所有尝试都成功。
比较性能应同时查看尝试/失败状态，并测量墙钟时间、CPU 时间和峰值 RSS。

### 结果复用如何保持原有检查

性能改进优先保存精确函数结果，不减少控制边或闭合检查。
[CertifiedCache](Decompiler/CertifiedCache.lean) 将一次纯计算的结果与完整输入
和 `result = compute input` 证明一起保存。块转移复用的类型绑定源字节、范围表和
阅读条件；请求还包含实际块、摘要、上下文编号及全部输入状态。不同循环区域
精化轮次只有请求完全相同时才能复用结果。每次新的分析调用从空缓存开始，闭合
时的输出和全部前驱边仍重新核对，显式工作预算也按原规则计费。

阅读层的后继查询、采样屏障和成员查询同样证明与原函数精确相等。未知动态转移
继续表示未知，不能把它缓存为空后继；遍历顺序与 512 步生命周期预算保持一致。
这些等式说明优化没有改变相应函数的答案，实际节省多少时间仍须用原生测量说明。

## 可复现的原生比较

[Tests/bench_memory_reading.py](Tests/bench_memory_reading.py) 接受两个**已经构建好的**
CLI。默认矩阵是 WETH9、Router02 × structured、source × evm64、unrestricted，
每个版本每组重复三次，并在每组内交替运行两个版本。
它不构建程序，不包含 CI 或浏览器时间，也没有单独的预热阶段。

从各自冻结 checkout 构建完成后运行：

```sh
python3 Tests/bench_memory_reading.py \
  --baseline /absolute/path/pr35/.lake/build/bin/decompile \
  --candidate /absolute/path/candidate/.lake/build/bin/decompile \
  --baseline-revision 9bff02467b60786e3d2b806e9d3472cc0b89540e \
  --candidate-revision CANDIDATE_COMMIT \
  --rounds 3 \
  --save-outputs /tmp/router-memory-output \
  --output benchmarks/router-memory-comparison.json
```

脚本要求 Python 3.11+ 和 Unix `wait4`。`--views`、`--profiles`、`--fixtures` 可以
缩小矩阵；最终验收保留默认完整矩阵。版本标签由调用者提供，不自行证明二进制的
构建来源；报告中的 SHA256 才精确标识实际运行的文件。
应在其他 CPU 密集工作停止后执行性能比较，且不要在测量中重建二进制。

JSON 保存每个样本的完整命令、输入与二进制哈希、输出哈希、墙钟/CPU 时间、峰值
RSS 和文本指标，也保存各组中位数与 candidate 减 baseline 的指标差值。
每个完成样本都会写入报告；中断、二进制变化或重复样本输出不一致时，报告保持
`complete = false` 并记录错误。旧 benchmark JSON 仍保留原来的历史含义；新矩阵
报告使用 `schema_version = 2`，不能把不同 view/profile 的样本混为一组。

### 比较 CALL 输入时先统一含义

旧输出可能显示：

```text
ok = evm.call(..., input_offset=p, input_size=n, ...)
```

同一个尚未恢复的输入窗口现在可以显示为：

```text
(ok, returndataN) = evm.call(..., input_data=memory[p, length=n], ...)
```

后一种形式多了一个 `memory[...]` 字面量，原来的 CALL 本来就要从同一个内存窗口
读取输入。这是显示方式改变，不能报告成“新增一次内存读取”。同理，`returndataN`
结果绑定描述调用返回的完整不可变 buffer，不是一次额外 CALL 或物理内存写入。
旧参数若已是字面零长度，改为 `input_data=empty` 也不意味着恢复了更多字节。
脚本分别记录这种已知空输入，不自行计算任意符号表达式的真实长度。

| JSON 指标 | 含义与比较方式 |
| --- | --- |
| `mload` / `mstore` / `mstore8` / `copies` | 完整输出中的显式操作出现次数；不把字符串注释中的名字算成操作 |
| `call_input_offsets` / `call_input_sizes` | 旧 CALL 输入参数的出现次数，按完整多行 CALL 的顶层字段解析 |
| `call_legacy_raw_input` | 同时存在旧 offset/size 字段的 CALL 数 |
| `call_legacy_zero_input` / `call_input_data_empty` | 字面零长度的旧输入窗口，以及直接显示为 `empty` 的新输入；不能将二者的格式迁移算成新增恢复能力 |
| `call_input_data_memory` | `input_data` 中至少包含一个物理 `memory[...]` 窗口的 CALL 数 |
| `call_input_data_memory_windows` | 这些输入表达式里的窗口字面量总数；条件分支可以使一个 CALL 有多个窗口 |
| `call_raw_input` | 上述两种原始输入格式的 CALL 并集，同一个 CALL 只计一次；包含旧字面零长度窗口，比较时另看空输入指标 |
| `call_input_data_without_memory` | 输入字段不含 `memory[...]` 的 CALL 数；单独这个词法指标不构成恢复正确性证明 |
| `call_input_unclassified` / `call_mixed_input_notation` | 未分类或混合输入格式，帮助发现计数规则无法直接解释的输出 |
| `memory_windows` | 全输出的窗口字面量数；必须结合 CALL 输入格式变化解释 |
| `returndata_tuple_bindings` | 显式 `(status, returndataN)` CALL 结果绑定数 |
| `call_output_offsets` / `call_output_sizes` | 仍显示的输出窗口参数；容量不是实际返回长度 |
| `overlay_slices` / `region_names` | 覆盖查询的出现次数，以及不同 region 参数名字的数量 |

源码顺序视图与结构化视图分别比较。结构化恢复可能把共享 helper 显示在多个调用
位置，出现次数不等于不同源 PC 的数量，更不等于一次执行中的动态读写次数。
脚本保留完整输出供复核，不凭更短的文本或单一正则计数证明语义正确。

计数器自己的多行参数、嵌套窗口、字符串注释和格式迁移边界可独立验证：

```sh
python3 -m unittest discover -s Tests -p 'test_bench_memory_reading.py'
```
