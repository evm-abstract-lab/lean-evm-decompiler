# Router 内存阅读：能力边界与可复现比较

本轮工作从 PR #35 的
`9bff02467b60786e3d2b806e9d3472cc0b89540e` 开始。目标是让字节内容关系、
控制流上下文和残留内存需求互相衔接，减少仍依赖物理内存的阅读表达式。
它不依赖 Router 的 selector、特定 PC、分配地址或代码哈希；Router02 和 WETH9
是实际精度与展示验收样本。

本页中的 Router 数字来自单独的原生语义验收，不是最终输出或性能矩阵。
尚未测量的最终输出数字不作推断。最终比较应使用冻结版本的原生二进制，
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

### 长度与分配指针如何跨计算循环保持关系

完整区域参数解决“这一轮数组里有哪些字节”，还不能单独回答“helper 是否改写了
数组长度”或“新的 scratch 写入是否位于数组之后”。
[ByteCellInvariant](Decompiler/Memory/ByteCellInvariant.lean) 为此维护当前物理内存的
单元不变量（memory-cell invariant），其地址和谓词中的表达式都必须有有效的
动态采样身份。它支持两类谓词：

| 谓词 | 对当前内存的具体含义 |
| --- | --- |
| `equal(value)` | 对该地址执行实际 32 字节 `MLOAD`，结果等于 `value`；可用来保持 `path.length` 与 `amounts.length` 的同一长度身份 |
| `between(lower, upper)` | 当前读取结果按自然数满足 `lower <= result <= upper`；下界可以是初始化时采样的表达式，当前指针可以在循环中继续前进 |

候选来自第一遍已闭合分析中的完整 32 字节单元，不来自合约名称或约定的内存布局。
发现阶段检查同一物理 header 的所有实际外部前驱状态，并要求地址和谓词中的采样
在该循环中稳定。[ByteWordDecoder](Decompiler/Memory/ByteWordDecoder.lean) 只从
真实完整字节内容及当前有效的捕获方程提取标量；一个看起来相同的旧 source PC
不能代替这个方程。`between` 候选目前只在 `evm64` 条件下提出，其资源上界仍须
在每条实际入口和回边上重新验证，不能由阅读配置直接宣布为不变量。

第二遍求解先检查旧状态是否满足每一个候选，再安装该 header 的参数和断言。
回边可以通过已经保持的断言，或者通过当前完整内存字重新建立断言；它不能查询
“希望成立的候选列表”来证明自己。最终发布再次检查全部传播边。
每次真实 `MLOAD` 完成后，才可把 `between` 的关系附到它的实际标量结果上。
这些已学习标量事实（`provenFacts`）在每个查询中重新加入，不进入只依赖历史
guard 的缓存，也不用于证明该次读取自身的执行成功。

维护规则针对实际写入和重新绑定分别处理：

- 完整 `MSTORE` 写入同一地址时，必须验证新存储值仍满足谓词。写到其他位置时，
  只有可证不相交才保留；例如前进后的分配指针可满足范围谓词，但不能继续满足
  “等于初始指针”的错误常量谓词。
- `MSTORE8`、各类复制和 `MCOPY` 会丢弃可能被其目的窗口覆盖的断言。来源先读取、
  目的后写入的执行次序不变；无法排除别名时不会假定元数据保持原值。
- CALL 只在断言与整个可能输出窗口可证分离时保留它。对应证明使用真正复制的
  返回前缀，空返回不改写内存，短返回不覆盖容量的其余部分；静态分析无法排除
  别名时仍可保守丢弃断言，不能把容量当成必定写满的长度。
- 重新执行源定义时，地址或谓词引用这个旧采样的断言退休；已学习标量事实也按
  自身采样依赖退休。普通内存写入不会改变一个已经采样的标量值。
- 摘要宏会退休隐藏执行区中的采样依赖。若 word 循环的模起点可能回绕，不能用
  一个自然区间代表所有写入，cell 域与普通 heap 一样保守清空。未知转移清空
  cell 和已学习事实，普通合流只保留所有来路共有的断言。

因此，数组长度保持不变和 allocator 持续前进可以同时成立，而不必把计算循环
误认为复制循环。数组当前版本仍由区域参数承接，外部调用、算术、循环次序和
每次实际写入仍由原执行路径保留。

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

[ByteOrder](Decompiler/Memory/ByteOrder.lean) 进一步连接经过检查的自然地址次序。
它可利用范围、可证明不回绕的模位移，以及实际 false-LT 事实，推出一个窗口
结束于另一个窗口之前。false-LT 的两端必须可以求值，窗口端点还要单独通过
不回绕检查。allocator 的上界不能自动充当下界；只有已验证的下界关系加上
所需的自然地址边界，才能排除 scratch 写入覆盖数组或其长度单元。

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
2. 字节查询、区域更新、同时绑定、cell 保持和生命周期定理说明实际实现函数在
   各自明确前提下的语义。`ByteCellInvariantFacts` 连接当前物理内存的 `MLOAD`、
   完整 word 写入、实际 CALL 返回前缀、宏 word scatter、坐标改写及采样退休。
   `FactsHold`、`Heap.Holds`、`ByteWordDecoder.Holds` 等前提仍须由源适配器提供，
   包括真实路径事实、有效的动态捕获方程和完整边覆盖；这些条件证明
   （conditional proofs）不能单独证明整个 `ByteFlow` 适配器正确。
3. 固定 HIR 的实际执行仍通过原有 `DecompilerBase.Correct` / `fullTrace` 边界
   独立验收。这些阅读能力没有新增整个打印文本到 EVM 的端到端等价定理。

## 预算计数不是 CPU 时间

`content.analysisCost` 是分析器显式累计的图构造、转移调度和闭合重放等工作量。
它不是秒数、CPU 指令数或所有内部操作的完整上界。表达式比较、查询、候选发现、
额外发布检查和实际分配等工作不一定各自计入这个数；不能用它代替原生运行测量。

上下文分析失败时，可以使用完整的物理图重新求解。精度尝试从已闭合的 baseline
开始，分成两个独立的有界阶段：

1. 先尝试联合 cell 与 region 的闭包，最多八次；每次仅删除被拒绝的候选。
2. 若该阶段没有成功，使用原始 region 候选重新开始区域分析，保留它原有的最多
   八次重试额度。这个阶段不导入失败 cell 阶段的右侧值、guard 或候选断言。

两个阶段均只发布完整闭合结果。坏 cell 不会用尽原区域分析的额度，但额外尝试
确实会增加工作量。诊断分别记录：

| 字段 | 含义 |
| --- | --- |
| `contextAttemptCost` / `contextFailure` | 上下文分析回退前的成本与失败信息 |
| `cellAttempts` / `cellAttemptCost` | 联合 cell/region 阶段的实际尝试数与已计量成本 |
| `cellCandidates` / `cellInvariants` / `cellRejected` | 提出的单元谓词、最终接受的谓词、重试中被拒绝的谓词 |
| `cellRegionRejected` / `cellFailure` | 联合阶段拒绝的区域，以及该阶段记录的失败信息 |
| `regionAttempts` / `regionAttemptCost` / `regionRejected` / `regionFailure` | 独立区域阶段的相应记录 |

每次重试有自己的分析预算，不共享一个总分析额度。阶段成功时，其成本也包括
最后成功的一次，再加最终 `analysisCost` 会重复计算这部分。失败字段也可能记录成功重试
之前的失败，不能据此判定最终计划未闭合。协同分析还可能执行多轮字节分析，
所以这些返回计划中的字段不是整次 CLI 请求的总工作量。比较性能应同时查看
尝试/失败状态，并测量墙钟时间、CPU 时间和峰值 RSS。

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

## 已完成的 Router 数组语义验收

[Regression.RouterRegionChecks](Regression/RouterRegionChecks.lean) 使用实际
`Tests/Fixtures/router02.hex`，以一次生成的程序和协同分析计划执行
`getAmountsOut`、`getAmountsIn`。路径含四个 token，三次实际外部调用的 reserve
均为 100/200，输入金额为 10。独立小整数递推给出最终数组；测试还逐步比较固定
HIR 与参考 EVM，并验证完整 ABI 返回载荷。

已通过的原生 `evm64` 验收得到原始计划 **213 个 load claim、174 个 consumer claim、
6 个 region φ、10 个 cell invariant**。这些是 `Cooperative` 返回的内容计划计数，
不是 `Presentation` 过滤后的 claim 数，不是 source/structured 文本里的显式
`mload` 次数，也不是一次执行中的动态读取次数。它们不能与其他 profile 或最终
展示计数混合比较；冻结候选的完整矩阵仍按下一节另行验收。

原先八个区域参数变成六个，按实际角色检查如下，测试没有仅放宽总数下限。
下表的 FMP 指自由内存指针（free memory pointer）：

| 角色 | 严格检查的结果 |
| --- | --- |
| 两个已有全局 FMP 区域 | header 15291、15673 的 `start=64,size=32` 参数仍存在 |
| 两个已有 amounts 数组 | Out/In 各保留完整的 `start=P+32,size=N*32` 参数 |
| 四个已有长度元数据参数 | 分别由 `memory[128]=N`、`memory[P]=N` 的已闭合 cell 等式承接，且 16441、16515、18197、18236 四个实际读取均发布为相应的 `.word N` |
| 两个新增 path 数组 | Out/In 各有完整的 `start=160,size=N*32` 参数，所有实际入边经过闭包检查 |

因此是 **八个旧参数减去四个由 cell 等式承接的元数据参数，再加两个 path 参数**。
此处的 PC 和具体布局只用于实际 fixture 的回归角色检查，生产规则不识别这些
常量，也没有据此假定任意输入都遵循某种 Solidity 源码类型。

两处核心读取 16531、18252 已分别恢复为对应 amounts 参数的精确
`imageSlice(region, entry[0]*32, 32)`。测试要求具体的 amounts 参数引用、实际
header 索引和 32 字节窗口全部匹配；引用 path 参数或残留 scratch 覆盖都不通过。
两处计算仍保留真实外部调用和逐轮写回。

| 实际调用 | 已对照的字节检查点 | 循环入口 | 核心元素读取 | 独立最终数组 |
| --- | ---: | ---: | ---: | --- |
| `getAmountsOut` | 42 | 4 | 3 | `[10,18,30,46]` |
| `getAmountsIn` | 40 | 4 | 3 | `[3,4,6,10]` |

每次真实循环入口都核对全部已接受 cell 谓词，并将来自实际前驱的完整 φ 元组
逐字节与当前 EVM 内存比较。执行到的所有发布字节值也在各自物理检查点比对。
本次联合阶段尝试五次，`cellAttemptCost=2863707`，最终
`analysisCost=805387`；联合阶段成功，因此 `regionAttempts=0`。这些数字只说明
该次语义验收的分析记录，不提供性能收益结论。

可重跑同一门：

```sh
lake build router_region_checks
.lake/build/bin/router_region_checks --diagnostics
```

通用回归另外覆盖动态基址、动态长度、空/短 CALL 返回、可能别名的输出窗口、
采样重绑定、宏 word 起点回绕，以及 cell 重试失败后仍保留原区域能力的情形。
本节所列实际 Router 核心恢复结论限定于 `evm64`；新的 `unrestricted` Router
完整验收及两种展示视图的最终数字不能从这一结果推断。有限执行检查也不能
替代上节所述条件定理和源适配器前提。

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
