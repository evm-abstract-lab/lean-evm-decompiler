# Router 内存分析的性能工作

本报告承接 [RouterMemory.md](RouterMemory.md) 的内存恢复结果。该文末尾的完整
fixture/view/profile 矩阵和独立验收属于 `2275dd34` 检查点。这里单独记录后续
性能工作，避免把旧 SHA 的验收、不同配置的时间和未采用实验混在一起。

当前已发布的性能检查点是 `7ba8873e28c32a715c8f4e9000580bb302590943`，与本地
`b7d9884aa600b6aca45b06a41866f4580a580b32` 的完整 tree
`c5c97824e1317d06775fae08e2b644d3e8f11e8d` 一致。其完整 `lake build` 已通过
884 jobs。后续实验和最终验收继续记录在 PR 正文；本检查点没有提前宣称通过
新的完整测试矩阵、浏览器回归或最终 SHA 独立验收。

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

这些改动保留实际分析结果，未修改固定 HIR、资源前提、候选数量、工作预算和
浏览器时限。它们的等价定理不是完整 ByteFlow 对 EVM 的通用语义证明；原有
读取定理的源执行、当前动态样本与资源条件仍然需要成立。

guard 索引从标准 HashMap 的表示切换为 ExtHashMap，以便证明查询含义相同的
索引相等。证书对每个表达式、每个初始区间成立；仅比较通常的 word-top 查询
不足以区分缺失条目与显式 top 条目。查询最终保留原来的事实列表顺序，缓存的
guard 尾部也保留去重前的原始顺序。

## 原生筛选结果

原始记录及本地/远端 source tree 对照见
[router-performance-followup.json](benchmarks/router-performance-followup.json)。

下表各行来自独占窗口中的新 CLI 进程，启用相同的 production memory diagnostics，
使用 source/unrestricted 配置。每个候选每轮只有一个样本；第二轮复测能够检查
明显波动，但仍不是统计分布或稳定中位数。不同轮次的百分比不相加。

| 测量轮次 | 二进制 | 墙钟秒 | 用户 CPU 秒 | 峰值 RSS MiB | 完整输出 / 完整诊断 JSON |
| --- | --- | ---: | ---: | ---: | --- |
| 第三轮 | `2275dd34` 基线 | 127.421 | 125.359 | 833.1 | 基线 |
| 第三轮 | 已发布第一组 `13f0628f` | 100.136 | 98.983 | 792.5 | 均相同 |
| 第四轮 | `2275dd34` 基线 | 124.881 | 122.962 | 831.2 | 基线 |
| 第四轮 | 已发布第一组 `13f0628f` | 100.325 | 98.810 | 784.8 | 均相同 |
| 第四轮 | 加入 guard 复用 `7ba8873e` | 95.563 | 94.090 | 788.9 | 均相同 |

第四轮中，全部已采用改动相对本轮基线减少约 23.5% 墙钟时间；guard 两项在第一组
基础上再减少约 4.7%。完整 source 输出 SHA-256 为
`d595218bdf3c54eb51f59ce303d42c0977199dbffb6c7d488be807c98b751c99`，完整诊断 JSON
SHA-256 为 `8cfa44fbb8b0e8a821bbd4142e48efb2cc4e63f2919121d4bd0262854aeaed48`。
这保留了该配置的 157 个 MLOAD、258 个 MSTORE、38 个 copy 的文本出现次数。

95.6 秒仍不能满足原浏览器等待。PR 保持草稿，原 30 秒响应等待和 60 秒总门限
继续有效。这个筛选结果也不能直接替代 evm64、structured 或端到端浏览器数据。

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

## 内存论文与后续表示工作的关系

[Precise Static Modeling of Ethereum “Memory”（OOPSLA 2020）](https://doi.org/10.1145/3428258)
以分配器相对地址、数组及有序内存消费者参数建立高层关联。本仓库已有精确字节
区域和 checked version transfer，但还没有完整的数组对象层或一般的有序参数
元数据。论文的内存操作分类覆盖也包含未知下标与分配器操作，不能直接当作本
仓库的文本删除率。详见[作者版本](https://www.nevillegrech.com/assets/pdf/ethereum-memory-oopsla.pdf)
第 4、6 节，以及 [RouterMemory.md](RouterMemory.md) 中当前数组恢复的实际边界。
