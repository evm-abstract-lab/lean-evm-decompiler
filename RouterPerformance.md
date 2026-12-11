# Router 内存分析的性能工作

本报告承接 [RouterMemory.md](RouterMemory.md) 的内存恢复结果。该文末尾的完整
fixture/view/profile 矩阵和独立验收属于 `2275dd34` 检查点。这里单独记录后续
性能工作，避免把旧 SHA 的验收、不同配置的时间和未采用实验混在一起。

本次验证的已发布生产源码检查点是 `45d1af468c648f2c74eca8808521a186b3dac982`，与本地
`dd6349af5a6c87f9eaf932a4a3e5f3ffb06be456` 的完整 tree
`e2cd63030cd90c0d2b72087c79758dfd87389947` 一致。其完整 `lake build` 已通过
884 jobs，完整 `lake test` 和实际 Router `evm64` 数组角色/执行 oracle 也已通过。
原 48 个 Router PC 的逐点保留检查由这次 `lake test` 覆盖。最终生产源码固定在
此检查点；完整 fixture/view/profile 矩阵及全文检查已完成，**原浏览器回归失败：
Router 仍超过 30 秒响应等待时限**。PR 保持草稿。
本报告及两份 JSON 的后续提交只包含文档和测量数据。独立验收将针对该报告提交的
准确远端 SHA 执行，最终结果记录在 [PR #38 正文](https://github.com/evm-abstract-lab/lean-evm-decompiler/pull/38)。

第七轮资源索引测量使用独立分支 `9a67379bf60f26924f565a161e2ed67d1f37793b`。
它与上述主线的完整 tree 不同：主线另有 README、性能文档、筛选脚本和结果 JSON
四个路径的变化。除此之外，全部 373 个受版本控制的条目一致，涵盖生产源、
运行资源、构建配置、依赖 pins 和工具链。主线完整构建后冻结的 `integrated-resource`
也与测量使用的 `resource-index` 二进制逐字节相同，SHA-256 均为
`612a664b2e0f216e41039c873147dba915b76addc71c903cf0d8e687566d9f5f`。
JSON 分开记录完整 tree 映射、生产输入对照和实际二进制身份。

## 从论文到本实现，需要先确认瓶颈

[Shrnkr：The Incredible Shrinking Context... in a Decompiler Near You
（ISSTA 2025）](https://doi.org/10.1145/3728935) 的收缩上下文敏感性
（shrinking context sensitivity）会在匹配调用与返回时裁剪历史，使有限上下文
能够继续区分调用者。论文还结合块克隆和预分析。其超过 99.5% 的指标是基准合约
的处理覆盖，不是 MLOAD/MSTORE 恢复率，也不是本仓库已经达到的结果。
具体规则见[作者版本](https://sifislag.github.io/assets/papers/shrnkr-full.pdf)第 4 节。

本仓库的 [MemoryRangeFlow.key](Decompiler/Memory/RangeFlow.lean) 和
[Graph.Frame.context](Decompiler/Graph.lean) 保存当前栈高度及仍在栈上的确定
JUMPDEST 值及其位置，并不是固定长度的调用历史。返回时已经被消耗的 continuation
不会继续留在这个 key 中。因此，不能直接添加一个截短历史的操作并声称实现了
论文中的优化。任何额外合并还必须保留完整边覆盖，并检查内存传播的精度。

一个未采用的控制图商图实验要求每条合并后的边对每个原成员都有对应边，以便
保留路径。Router 的节点从 2,753 减少到 2,553，边从 3,017 减少到 3,012。
更强的双模拟分区没有进一步缩减。这个结果只针对该实验阶段的图，没有接入
生产 ByteFlow，更不能用节点比例推算整个反编译器的提速。

实际插桩发现，内存分析会在三个不同的范围表上求解；相邻表分别改变 138 和 7
个 PC 的范围。最后七项也涉及实际读取前的地址表达式。不能因为表大小相同或
多数条目未变，就直接复用整轮分析结果。

在旧检查点的这一次 profile 中，三个基线加 19 次候选重试构成 22 次核心求解，
触发 83,816 次块转移和 1,202,915 次指令步骤。缓存已有 34,295 次完整请求命中，
但队列、到达处理、检查和元数据仍会工作。这说明需要区分控制图构建、实际
局部转移、重复的队列前缀、事实查询和最终发布，而不是只统计重试次数。
插桩时间未混入下表的原生二进制测量。

## 已采用的等价优化

| 改动 | 避免的工作 | 实际实现的证明边界 |
| --- | --- | --- |
| 复用控制准备 | 每次候选重试重新构造相同的控制图、宏与调度数据 | `analyzeCorePrepared_eq` / `analyzeCoreResolved_eq` 包括结果、memo 更新、失败和预算信息 |
| 跨协同轮次复用控制准备 | 范围表变化时重复构造仍由固定源证书决定的数据 | `ControlCache.analyze_eq` 和 `Cooperative.analyze_eq_fresh`；每轮范围表与字节状态仍独立求解 |
| 共享值的精确相等比较 | 对实际共享的 FlowState 字段和 Graph.Block 重走深层结构 | `sameStateFields_iff`、`sharedStateDecEq_eq`、`sharedBlockDecEq_eq`；非共享值仍执行完整比较 |
| 延迟未使用的局部发布合并 | 临时队列结果只消费状态时，仍计算随后丢弃的合并表 | `mandatoryMergeCheck_eq`、`deferredMerge_force`、`transferDeferred_force_eq`；定义拒绝检查仍立即执行 |
| 复用 guard 索引和原始事实尾部 | 同一块状态的每次查询重复插入 guard 事实、重复提取 guard 原子 | `Index.eq_of_same_facts`、`Context.eq_of_facts`、`Prepared.select_eq`、`Prepared.query_eq`；完整上下文及事实顺序不变 |
| 复用资源地址查询的现有索引 | evm64 的递归 ADD 不回绕检查重复扫描原事实列表 | `indexedAddressFacts_eq`、`extend_eq_reference` 保留完整有序事实及 Context；`extend_unrestricted` 保留 unrestricted 的恒等分支 |

这些改动保留实际分析结果，未修改固定 HIR、资源前提、候选数量、工作预算和
浏览器时限。它们的等价定理不是完整 ByteFlow 对 EVM 的通用语义证明；原有
读取定理的源执行、当前动态样本与资源条件仍然需要成立。

guard 索引从标准 HashMap 的表示切换为 ExtHashMap，以便证明查询含义相同的
索引相等。证书对每个表达式、每个初始区间成立；仅比较通常的 word-top 查询
不足以区分缺失条目与显式 top 条目。查询最终保留原来的事实列表顺序，缓存的
guard 尾部也保留去重前的原始顺序。

资源地址查询也复用当前上下文已有的索引。递归检查的所有子表达式使用同一个
输入索引，生成的资源事实保持原来的父节点、左子树、右子树顺序；新生成的事实
不会反馈给自身的推导。原 `extend_sound` 的源执行、有效原事实及资源见证条件保留。

## 原生筛选结果

第一至第八轮的原始记录及本地/远端 source tree 对照见
[router-performance-followup.json](benchmarks/router-performance-followup.json)。

下表各行来自独占窗口中的新 CLI 进程，启用相同的 production memory diagnostics，
配置分别列明。每个变体在每个窗口只有一个样本。基线和第一组在第三、四轮分别
测量；guard 检查点在第四、五、六、八轮有 unrestricted 样本；资源索引在第七轮只有
一个 evm64 样本。这些观察能够暴露明显波动，仍不构成统计分布或稳定中位数。
第一至第四轮以 `2275dd34` 为基线，第五至第八轮以 `7ba8873e` 为各轮基线；
不同轮次、不同配置的百分比不相加。

| 测量轮次 | 配置 | 二进制 | 墙钟秒 | 用户 CPU 秒 | 峰值 RSS MiB | 完整输出 / 完整诊断 JSON |
| --- | --- | --- | ---: | ---: | ---: | --- |
| 第三轮 | source/unrestricted | `2275dd34` 基线 | 127.421 | 125.359 | 833.1 | 基线 |
| 第三轮 | source/unrestricted | 已发布第一组 `13f0628f` | 100.136 | 98.983 | 792.5 | 均相同 |
| 第四轮 | source/unrestricted | `2275dd34` 基线 | 124.881 | 122.962 | 831.2 | 基线 |
| 第四轮 | source/unrestricted | 已发布第一组 `13f0628f` | 100.325 | 98.810 | 784.8 | 均相同 |
| 第四轮 | source/unrestricted | 加入 guard 复用 `7ba8873e` | 95.563 | 94.090 | 788.9 | 均相同 |
| 第七轮 | source/evm64 | guard 检查点 `7ba8873e` 基线 | 184.143 | 181.942 | 909.7 | 基线 |
| 第七轮 | source/evm64 | 资源索引测量分支 `9a67379b` | 171.671 | 169.802 | 916.9 | 均相同 |

第四轮中，当时的第一组和 guard 复用相对本轮基线减少约 23.5% 墙钟时间；guard
两项在第一组基础上再减少约 4.7%。完整 source/unrestricted 输出 SHA-256 为
`d595218bdf3c54eb51f59ce303d42c0977199dbffb6c7d488be807c98b751c99`，完整诊断 JSON
SHA-256 为 `8cfa44fbb8b0e8a821bbd4142e48efb2cc4e63f2919121d4bd0262854aeaed48`。
这保留了该配置的 157 个 MLOAD、258 个 MSTORE、38 个 copy 的文本出现次数。

第七轮中，资源索引相对同轮 guard 基线减少约 **6.77%** 墙钟时间，峰值 RSS 增加
约 0.79%。该改动已合入并发布。完整 source/evm64 输出 SHA-256 为
`c11ee8ba404555cc75121c9359f00dc0d576abcd9a2dba58fe8522f44b00fc65`，完整诊断 JSON
SHA-256 为 `04e5a45a186ac98170f7298991809876cff5747bbeaec32e960f802c846f7b36`。
该配置仍为 131 个 MLOAD、258 个 MSTORE、38 个 copy。6.77% 只对应这次
source/evm64 筛选；资源索引的 unrestricted 分支仍按定理返回原上下文。

这些 CLI 筛选尚未消除浏览器性能问题。PR 保持草稿，原 30 秒响应等待和 60 秒
总门限继续有效。后文完整 native 矩阵已经覆盖 structured；浏览器结果和最终
报告提交的独立验收分别记录，不由 CLI 筛选通过推导。

### 未采用的方向

| 实验 | 实测或审查结果 | 决定 |
| --- | --- | --- |
| 双槽局部转移缓存 | 第一轮 124.077 → 114.429 秒，但峰值 RSS 增加约 33% | 未合入 |
| 边到达缓存 | 第一轮 124.077 → 126.076 秒，且增加内存 | 未合入 |
| 全图临时参数批量拒绝 | 第三轮最终重试 7 → 4 次，但 127.421 → 155.501 秒 | 未合入 |
| 只继续严格到达路径的批量拒绝 | 第四轮最终重试 7 → 4 次，但 124.881 → 151.970 秒 | 未合入 |

两个批量版本都生成了相同的完整 source 输出，但改变了重试成本和拒绝顺序。
更少轮数没有抵消每轮继续遍历的成本。逻辑预算计数不是 CPU 时间；某个候选
在当前分析中未获证明，也不是它在所有后续候选集合下都不可恢复的数学反例。
失败轮禁止发布的定理不能代替恢复精度等价。

第五、六轮进一步尝试调整 operand 求值，两项均未采用。以下数值均为同一轮的
guard 基线 → 候选，配置为 source/unrestricted；两项的完整输出和完整诊断 JSON
都与各自基线相同。

| 轮次 | 实验 | 墙钟秒 | 用户 CPU 秒 | 峰值 RSS MiB | 决定 |
| --- | --- | ---: | ---: | ---: | --- |
| 第五轮 | 七槽按需 getter `23a80b01` | 99.172 → 160.208 | 97.600 → 158.500 | 784.5 → 789.6 | 慢约 61.5%，未合入 |
| 第六轮 | 直接按需 operand `a0fd8cf3` | 96.998 → 95.567 | 95.633 → 94.380 | 783.9 → 790.1 | 单次约快 1.48%，未合入 |

直接按需版本保留了原 getter，只移动纯 let 的求值位置，并有全部 instruction
结果相等的证明。但作出该决定时，第四至第六轮的 guard 基线为 95.563–99.172 秒；
这一次 1.48% 的差异尚不能排除窗口波动，未据此扩大或继续筛选 operand 变体。
两个实验的源码、证明和 C 检查记录保留，均不是已发布的分析能力。

第八轮另测量严格队列前缀复用（strict queue-prefix reuse），候选提交为
`5cb69225a0671c1143ab7dffb5794f85fbfb6100`，配置仍为 source/unrestricted。
它在候选被排除后的重试中复用已证明仍有效的前缀，并按原顺序重放 transfer memo
写入。完整 solver 与原始 reference body 的结果、最终闭合、失败、诊断和 memo
更新由 `analyzePreparedCached_eq` 证明相等；`analyzeCorePreparedWithCache_eq`
将该等式接到实际重试入口。任意输入都必须使用与该输入绑定的合法缓存证书。
证明构建、原生预编译（ahead-of-time compilation，AOT）和生成 C 的检查均已通过；
生成代码没有执行证明中保留的 reference solver。

| 轮次 | 实验 | 墙钟秒 | 用户 CPU 秒 | 峰值 RSS MiB | 决定 |
| --- | --- | ---: | ---: | ---: | --- |
| 第八轮 | 严格队列前缀复用 `5cb69225` | 91.917 → 89.821 | 90.689 → 88.677 | 783.7 → 789.6 | 单次约快 2.28%，RSS 增加约 0.75%，未合入 |

该轮完整输出和完整诊断 JSON 均与基线相同。单独的命中诊断构建
`0415fe6328520f9305253bf56e24c6967c132d9c` 记录到：19 次有记录的 solver 调用中，
13 次选中了非空前缀，累计复用 4,716 个队列迭代并重放 4,716 条 memo 写入；
单次最长前缀为 804 个迭代，最多保留 3 个快照。累计迭代不是不同源 PC 的数量。
该诊断构建的完整输出和诊断也与生产候选相同，但它带有额外 trace，**不计入性能样本**。

这些记录证实实际发生了前缀复用。采用决策仍为拒绝：一次 2.28% 的墙钟下降不足以
支持相对 guard 检查点新增 1,443 行、修改三个文件所带来的维护成本。保留的原始
production/diagnostic manifests 和实际命中报告见 JSON；manifest 中冻结时尚未运行
测量的说明保持原样，后续第八轮和命中报告记录了实际执行结果。该实验未进入主线。

## 最终完整 native 矩阵

原始测量记录原样保存在
[router-performance-final-matrix.json](benchmarks/router-performance-final-matrix.json)。
本轮基线是冻结的 PR #35 `9bff0246`，候选是当前生产检查点 `45d1af46`；两个
fixture、两个视图、两个 profile、两个版本合计 **16 个新进程**，在同一独占窗口
完成。每格只有一次测量，没有预热，也未启用筛选使用的 memory diagnostics。
这里所有箭头均表示本轮 **PR35 → 当前候选**，没有拼接旧 `2275dd34` 的运行时间。

### Router 的时间、资源与输出大小

| 配置 | 墙钟秒 | 用户 CPU 秒 | 峰值 RSS MiB | 完整文本字节数 |
| --- | ---: | ---: | ---: | ---: |
| structured/evm64 | 14.706 → 190.668 | 14.412 → 188.650 | 218.9 → 912.6 | 1,086,550 → 1,322,516 |
| structured/unrestricted | 14.306 → 108.280 | 14.107 → 106.840 | 218.7 → 783.3 | 1,124,359 → 1,377,188 |
| source/evm64 | 8.799 → 174.736 | 8.573 → 173.089 | 209.7 → 913.9 | 289,766 → 309,412 |
| source/unrestricted | 8.492 → 97.175 | 7.996 → 95.998 | 211.2 → 781.0 | 297,679 → 330,954 |

相对本轮 PR35，Router 墙钟仍为约 **7.57–19.86 倍**，RSS 和完整文本也增加。
前面相对内存恢复检查点的提速没有消除这项端到端回归。四种配置的显式操作变化为：

| 配置 | MLOAD | MSTORE | copy | `memory[...]` 窗口 | 含原始内存输入的 CALL |
| --- | ---: | ---: | ---: | ---: | ---: |
| structured/evm64 | 1529 → 1235 | 2272 → 2187 | 217 → 203 | 445 → 500 | 94 → 79 |
| structured/unrestricted | 1529 → 1320 | 2272 → 2187 | 217 → 203 | 445 → 502 | 94 → 81 |
| source/evm64 | 229 → 131 | 285 → 258 | 42 → 38 | 35 → 49 | 30 → 21 |
| source/unrestricted | 229 → 157 | 285 → 258 | 42 → 38 | 35 → 51 | 30 → 23 |

四种配置的 MSTORE8 均为 0。上述数值是排除字符串/注释后的打印出现次数；结构化
视图会重复展示共享 helper，因此不能当作不同源 PC 或动态执行次数。`memory[...]`
增加也包含 CALL 从 offset/size 参数改成 `input_data=memory[...]` 的显式拼写。
统一按原始输入含义计数后，CALL 从 source 的 30 个降到 21/23 个，structured
的 94 个降到 79/81 个。不能把格式迁移算成新恢复的读取或额外引入的内存读取。

### WETH 与全文保留检查

WETH 的四种配置在两个版本中，MLOAD、MSTORE、MSTORE8、copy 和 `memory[...]`
打印数都为 0。其本轮时间与大小如下；完整 CPU/RSS 原始数据也保存在矩阵 JSON。
每份输出中唯一的 CALL 已知零长度输入改写为 `input_data=empty`，不算额外的字节恢复。

| 配置 | 墙钟秒 | 用户 CPU 秒 | 峰值 RSS MiB | 完整文本字节数 |
| --- | ---: | ---: | ---: | ---: |
| structured/evm64 | 3.606 → 3.898 | 3.596 → 3.874 | 77.1 → 80.5 | 7,938 → 7,858 |
| structured/unrestricted | 1.763 → 1.440 | 1.747 → 1.408 | 77.8 → 81.3 | 15,243 → 15,163 |
| source/evm64 | 0.857 → 0.650 | 0.832 → 0.636 | 77.7 → 80.0 | 15,278 → 15,234 |
| source/unrestricted | 0.910 → 0.561 | 0.896 → 0.555 | 77.1 → 80.7 | 20,091 → 20,047 |

八份候选完整 stdout 与冻结的 `2275dd34` 检查点八份输出逐字节相同，八份 PR35
baseline 也与原冻结输出逐字节相同；fixture 哈希一致。这个检查证实本轮性能工作
保留了既有展示结果，不把旧检查点的时间并入新矩阵，也不替代任意输入的语义证明。
八份候选文本的定义存在、宽度检查，以及两份 Router structured 的 CALL20373
顺序/来源检查也全部通过；检查的具体边界列在下节。

### 原浏览器回归的实际结果

使用原支持的 `CHROMIUM_PATH=/tmp/chromium` 运行完整原测试；实际版本为
Chromium 158.0.8127.0。测试源码、30 秒响应等待与 60 秒主测试总门限均未改变。
结果为 **退出码 1，1 个 test 通过、1 个 test 失败**。通过的是 bindings 自检；
主浏览器测试中，WETH 的完整 CLI 对比、两种 profile、交互、空地址恢复和历史
导航在约 13.195 秒前完成。随后发起 Router 请求，在原 `page.waitForFunction`
处超过 30 秒等待，主测试耗时 43.340 秒，Node 总耗时 43.916 秒。

日志中的 Router expected CLI 在约 43.338 秒显示 failed，发生于超时后的测试
清理；本次 gate 的实际错误是页面等待超时，未据此另报一个 CLI 崩溃。
Router 后续 UI 断言没有完成。已通过的完整文本静态检查不能代替这项失败的
浏览器门，当前仍不能宣称浏览器性能问题已经解决。

此前 `/usr/bin/chromium` wrapper 因缺少 `/usr/lib/chromium/chromium` 而无法启动，
Playwright 官方下载也返回 403；两份失败日志均另行保留。这两次基础设施尝试
没有产生 Router UI 结果。最终 gate 使用上述可运行的 Chromium 完成原流程，
记录了真实 Router 超时。具体日志身份和完整结果见跟进 JSON 的最终 gate 记录。

## 当前生产源码的验证状态

以下结果绑定到本地 `dd6349af`、远端 `45d1af46` 的同一完整 tree。JSON 保留
早期 `performance-resource-gates.json` 和完整 `performance-resource-final-gates.json`
的原始记录、命令完成状态及日志哈希；后者更新了矩阵和浏览器的实际结果。

| 验证目标 | 当前结果 | 范围 |
| --- | --- | --- |
| 完整 `lake build` | 通过，884 jobs | 当前生产源码与原有默认构建目标 |
| 完整 `lake test` | 通过，退出码 0 | 含原 48-PC 的逐点 claim/projection 检查、11937 死读、11958 活快照及预算失败回退 |
| 实际 Router 数组角色和执行 oracle | 通过，默认 `evm64` | `router_region_checks --diagnostics`；Out/In 共用一次实际联合分析计划 |
| 完整 native 矩阵 | 完成，16 个样本，退出码 0 | WETH9/Router02 × structured/source × evm64/unrestricted；PR35 与最终候选同窗比较 |
| 完整输出保留与文本检查 | 通过 | 8 份候选与旧 `2275dd34` 逐字节相同；8 份 baseline 与旧 PR35 相同；全部候选文本静态检查通过 |
| 原浏览器回归 | 失败，退出码 1；1 pass / 1 fail | WETH 阶段通过，Router 超过原 30 秒响应等待；60 秒总门限未改变 |
| 最终报告提交的独立验收 | 本报告提交后执行，结果见 PR #38 正文 | 对准确远端 SHA 运行原固定 base 验证、反例门和 reading-module audit；旧 `2275dd34` 验收不替代本次 |

当前实际数组计划有 213 个 load claims、174 个 consumers、6 个 region phis 和
10 个已接受 cells。Out/In 分别检查 42/40 个字节检查点，各实际执行 4 个完整区域
入口和 3 个元素读取，最终 ABI 数组与独立 oracle `[10,18,30,46]` / `[3,4,6,10]`
一致。检查同时要求精确 amounts/path/allocator 角色、已发布的 length identity
和 amounts 区域下标读取，并逐执行点核对物理内存。这些是该 `evm64` 输入的
有限执行证据；一般读取语义仍依赖原 Lean 条件定理的前提。

最终矩阵的八份候选完整输出已与冻结 `2275dd34` 检查点的八份 stdout 逐字节
比较通过；旧检查点时间没有并入新同窗数据。完整文本检查只验证标量/字节/region
名字的定义存在、普通代码 160 列限制（保留原字面量/注释豁免），以及 structured
CALL20373 的实际顺序和返回数据来源。定义存在是必要条件；作用域与生命期语义由 Lean 条件证明和实际
区域执行检查分别支持，不能由该文本脚本推导。

独立验收绑定整个提交，因此在本报告及原始矩阵提交后执行；结果记录在
[PR #38 正文](https://github.com/evm-abstract-lab/lean-evm-decompiler/pull/38)，不为回填
本文件再次改变已验收的 SHA。本节的本地构建、执行和输出结果都绑定上述 `45d1af46`
生产源码；后续报告提交只增加文档与数据，不能据旧 `2275dd34` 的 accepted 状态
宣称新提交已通过。

## 复现筛选

[Tests/screen_router_performance.py](Tests/screen_router_performance.py) 接受已冻结的
原生二进制，不在测量时构建程序。第一个标签必须为 `baseline`，各二进制必须有
对应 revision 标签。标签来自调用者；实际运行的文件以保存的 SHA-256 标识。

```sh
python3 Tests/screen_router_performance.py \
  --variant baseline=/absolute/path/baseline-decompile \
  --variant candidate=/absolute/path/candidate-decompile \
  --revision baseline=2275dd34c7a0e870e7c4f3a2e968e05e7967d96a \
  --revision candidate=CANDIDATE_COMMIT \
  --directory /tmp/new-router-screen \
  --profile unrestricted --view source
```

报告同时保存二进制、fixture、完整输出和诊断哈希，实际命令、`wait4` CPU/RSS
以及可见文本指标。报告目录必须是新的；完成的样本不会被覆盖，中断的样本
不会根据墙钟时间伪造 CPU 或峰值内存。正式跨版本矩阵仍使用
[bench_memory_reading.py](Tests/bench_memory_reading.py)。

第一、二轮来自较早的固定检查点筛选程序，原报告没有 `schema` 或 `script_sha256`
字段；这里完整保留其原始字段，没有补造脚本身份。第三至第八轮都使用上述脚本，
记录的脚本 SHA-256 均为
`5e602070db02c77372af89b59037c6c9d74c84c4912d3b72771484ce6344e3c2`。

## 内存论文与后续表示工作的关系

[Precise Static Modeling of Ethereum “Memory”（OOPSLA 2020）](https://doi.org/10.1145/3428258)
以分配器相对地址、数组及有序内存消费者参数建立高层关联。本仓库已有精确字节
区域和 checked version transfer，但还没有完整的数组对象层或一般的有序参数
元数据。论文的内存操作分类覆盖也包含未知下标与分配器操作，不能直接当作本
仓库的文本删除率。详见[作者版本](https://www.nevillegrech.com/assets/pdf/ethereum-memory-oopsla.pdf)
第 4、6 节，以及 [RouterMemory.md](RouterMemory.md) 中当前数组恢复的实际边界。
