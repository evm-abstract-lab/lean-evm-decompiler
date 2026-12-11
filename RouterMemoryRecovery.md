# Router02 的内存操作恢复

本次比较从 #48 的 `f887877` 开始。输入是主网 Router02 的 21,943 字节运行时代码，地址为 `0x7a250d5630b4cf539739df2c5dacb4c659f2488d`。基准程序同时测 Router02 和 WETH9，包含源顺序与结构化视图、`evm64` 与 `unrestricted` 两种阅读假设。`evm64` 使用 Osaka、新调用入口和小于 2⁶⁴ 的入口 gas。默认的自适应分析与显式要求完整上下文的 `--contextual-memory` 各有独立入口。

## 实际恢复了什么

| Router02，evm64 | #48 普通读 / 写 | 本分支普通读 / 写 | 裸复制 | 直接使用物理输入窗口的调用 | 显式带缺口回退的循环输入（CALL / RETURN） |
|---|---:|---:|---:|---:|---:|
| 源顺序 | 94 / 172 | 22 / 1 | 21 → 0 | 23 → 0 | 5 / 1 |
| 结构化 | 444 / 610 | 96 / 1 | 59 → 0 | 81 → 0 | 40 / 8 |

| 完整冷 CLI，单位为秒 | #48 两轮 | 本分支两轮 |
|---|---:|---:|
| 源顺序，unrestricted | 6.128 / 6.318 | 6.157 / 6.190 |
| 源顺序，evm64 | 6.365 / 8.385 | 7.024 / 7.822 |
| 结构化，unrestricted | 9.961 / 8.451 | 9.449 / 8.679 |
| 结构化，evm64 | 8.586 / 8.780 | 8.364 / 8.862 |

8 次候选 Router 冷进程为 6.157–9.449 秒。源顺序 evm64 从 5,032 行减少到 4,411 行，结构化从 9,550 行减少到 8,309 行。四种 WETH9 配置的完整输出 SHA-256 均与 #48 相同。完整的 32 次 CLI 样本、峰值内存、输出摘要及指标口径见 [测量数据](benchmarks/router02-memory-recovery.json)。

普通 `mload`、`mstore` 与显式复制按完整输出统计。源顺序视图中的一次表示基本对应一个物理位置，结构化视图会沿不同控制流重复展示同一位置。物理 SSA、EVM trace、内存扩展和 gas 锚点均保存在执行程序中。下面的对象表示有的直接提供值，有的仍观察特定版本的内存。

- 15 次 `CALLDATACOPY` 恢复为 `memory.copyCalldataWords`，包括槽 `0x40` 的更新、长度头、按模 2²⁵⁶ 计算的 `32 * count` 和尾部整字清零。另有 3 处从 `CALLDATASIZE` 复制并用于清零。模型保留极大输入使长度字回绕时的原始切片。3 次 `RETURNDATACOPY` 构造返回字节对象，使用原调用的返回数据、长度与对齐。
- 5 个长度前缀分配恢复为 `memory.reserveWords`。这类构造先写长度头再写游标，和 calldata 构造的顺序相反。`word_array_at(p).length` 与 `word_array_at(p)[i]` 分别读取当前内存头和当前元素。元素地址是 EVM 字运算下的 `p + 32 + 32*i`。只有实际的长度读取、索引比较和步长访问能对应时才命名长度头。
- 固定长度的调用或返回恢复成字段帧。PC 7425 的 `balanceOf` 有三个不同的前驱构造点，三个游标重读 PC 分别是 7403、11602、18762。每条入边独立检查字段写入、顺序、最终宽度与栈传递，最终调用使用所选的同一个帧。对特定执行上下文可证明游标未被覆盖时，`abiFrame.data` 等于列出的 ABI 编码。`cursorFrame` 保留写入可能碰到游标时的精确切片。
- 两个带选择器的 `bytes` 构造在 `15268`、`16955` 完成。它们先写参数、长度与新游标，最后用掩码替换首字的高四字节。生成器保留低 28 字节。`swap` 的两个动态 ABI 头在 `17752`、`19045` 完成，四参数头的最后一个字是实际校验出的尾部偏移 `0x80`。
- 10 个调用后游标读通过调用前的值与实际写回的字节重建。12 个读取从调用结果或调用前的帧取字。对于 `returndata` 长度 `r`、输出容量 `c`，只覆盖 `min(r,c)` 个字节。`abi.returnWordOrFrame` 在整个查询字被覆盖时直接取返回数据，部分覆盖时按字节从旧帧补齐。返回失败标志同样可以伴随数据。另有 4 个读通过前驱选择返回字节对象，空返回分支借用 `0x60` 的原始内存版本。这个分支也可能含有非零字节。
- 6 个循环输出对应 `RETURN 911` 与 `CALL 15403/15784/17090/17882/19199`。每个整字、尾掩码写和 ABI 字段进入当前输出版本。查询完全位于连续覆盖区间时可以从捕获值取出。出现间隙时，`on_gap=memory` 使用实际内存窗口。记录每一轮实际写出的字，可以处理目标覆盖下一轮源地址的正向复制。

例如在 PC 7113，调用输入是 `balanceOf(address)`。调用输出从帧游标开始，容量为 32。假设调用前的游标为 `0x80`，实际返回了 32 字节，槽 `[0x40,0x60)` 保持原值，随后对 `0x80` 的读直接取得返回字。若返回 12 字节，其余 20 字节保留调用前内容。若输出从 `0x50` 开始，它还会覆盖一半游标字，随后按该游标取结果时必须使用重建的地址。这三个情况共用同一输出算子。见 [ReturnWords](Decompiler/Memory/ReturnWords.lean) 和 [EIP-211](https://eips.ethereum.org/EIPS/eip-211)。

局域网服务在主网节点上首次请求 Router 时，后端分析为 8.795 秒，完整 HTTP 为 9.098 秒。重复请求命中缓存，HTTP 为 0.310 秒，页面沿用原始分析耗时。WETH9 首次分析为 2.933 秒。前端同时显示执行 IR 的物理读统计和源顺序视图的普通内存操作计数。

## 剩余依赖

源顺序视图剩 22 个普通读，全部读取分配游标槽。其物理 PC 为 574, 653, 836, 3300, 3798, 4712, 4845, 5691, 7017, 7329, 7979, 8029, 9086, 10285, 11528, 13063, 13546, 14665, 15619, 16601, 16821, 18945。另保留 22 个当前数组头视图、24 个下标读、4 个下标写、25 个可能受游标别名影响的固定字段帧。8 个固定字段帧已能完全按 ABI 编码确定其输入。

用户示例中的 PC 16601 有 42 个已接纳上下文实例。11 个确定游标是 0x80，5 个确定是 0x13d，其余 26 个在这一步没有单一数值。选择相符的结构化路径可以直接生成两地址的打包哈希；统一的源顺序表示需要采样这次实际游标。对 #48 的 38 个裸游标读另做了简单缓存实验，仅用固定槽的整字读写和数值不相交性做失效判断，只有 1 个物理读点在全部实例上绕过未知写入，4 个只能在部分路径做到。

入口的 `mstore(0x40, 0x80)` 建立真实分配游标。把未知游标固定为 `0x80` 或把无覆盖证明的 `mem64` 沿所有 CFG 边传递，都可能改变后续字段和调用字节。`cursorFrame`、带头数组、复制循环以及带 `on_gap` 的输出窗口具有各自的内存依赖。直接用不可变返回值取数、用对象记录副作用、以及带回退的字节恢复，在基准 JSON 中有各自的指标。

`--memory-diagnostics report.json` 的 `memoryObjects` 列出构造、字段重读、输出写入与调用的物理 PC。稀疏读查询只从仍缺少来源的物理 `MLOAD` 出发，在已有闭合图上重绑栈入口。跨过一个写入需要数值区间不相交或模地址距离证明。当前 Router 执行 59,672 步查询，4 个物理 PC 取得所有上下文一致的候选来源，22 个仅在部分上下文取得候选。渲染局部常量还要求当前视图涵盖的全部实例一致。遇到不明写入、循环重新进入或查询预算用尽时保留已有表示。

## 从字节表达式折叠 INVALID_PATH

在 `cafb615` 的 Router02 中，`getAmountsIn` 的长度检查读取 PC 17934，失败出口是 `REVERT 18042`。字节分析已经找到了 17979、17986、17993、18031 四次写入。捕获值传播后，四个字段都是字面量。选择器取首 4 字节，随后是 32 字节的偏移 `0x20`、32 字节的长度 `0x1e`、30 字节 UTF-8 消息以及 2 个零填充字节。失败输出合计 100 字节。`getAmountsOut` 的对应出口是 `REVERT 16338`。

原来的错误解码器接收固定地址窗口分析产出的字节。这两个 PC 在该表中均无结果。对最终字节表达式运行旧的规范化规则，两处都在第一次比较时报告 `stable=true`，拼接和选择器切片保持原形。规则可以消除空拼接和整段切片，无法把这棵非空拼接树求值为字节串。增加迭代次数也会得到同一棵树。

现在消费点对捕获替换后的类型化布局求值。能证明对所有合法环境结果相同，且最终窗口不超过 1024 字节时，才物化结果。解码得到的字符串还要重新编码，逐字节相等才能显示 `revert Error("UniswapV2Library: INVALID_PATH")`。路径长度继续在运行时检查。把 `PUSH32` 立即数的最后一个填充字节（字节码偏移 18026）由 `00` 改为 `ff`，输出仍能折叠为完整十六进制串，保留末尾的 `00ff`。把消息字改成 `CALLDATASIZE`，输出会保留 `be32(evm.calldatasize())`。实现与定理见 [常量字节求值](Decompiler/Reading/ConstantBytes.lean) 和 [ABI 字节校验](Decompiler/Memory/ConstantWindow.lean)。

对两个入口分别传入长度 0 和 1 的路径，主网区块 26,604,485 的四次只读调用都返回上述 100 字节。与 `cafb615` 逐行比较，源顺序的两个失败体、结构化的八个失败体变成直接的错误字符串。替换这些失败体后，两种阅读假设下的全部其余文本均与基线一致。WETH9 的四种输出也逐字节相同。此轮 Router 八次完整冷 CLI 用时 6.199–9.260 秒。

## 为什么过去花费很多时间

同机先前保存的源顺序 `unrestricted` 两轮测量中，#38 用时 98.88 / 99.74 秒，#41 为 45.17 / 43.60 秒，#45 为 33.07 / 33.18 秒。#45 的物理 SSA 用时 3.41 / 3.45 秒。高成本集中在读取视图的上下文传播、重复的覆盖关系查询和字节表达式生成。一个未知游标会让同一读点始终面对多个可能来源，即使继续细分上下文，最终也可能只能输出同一种覆盖表达式。此次按消费点识别对象，在已有 CFG 上做有界查询，保留难以证明的路径及其旧内存。历次剖析见 [Router 性能记录](RouterPerformance10s.md)。

同一份 Router 字节码上，Gigahorse 的既有同机实验用预构建的 Soufflé 可执行文件、1 个 worker，带内存模型的两次运行用时 8.46 / 8.34 秒。输入输出是 TAC 和关系事实。将输出用 `TAC_Statement_OriginalStatement` 对回物理位置后，`ArrayLoadAtIndex` 有 34 行、27 个位置，`CallToSignature` 有 42 行、30 个位置，`MemoryStatement_ActualArgNew` 有 79 行、31 个位置。这里的行数和物理位置都与我们结构化文本中的出现次数使用不同口径。源码检查固定在上游 `96a8bb7a419851396835f0f568bc8070c1dd18b7`。见 [地址推导](https://github.com/nevillegrech/gigahorse-toolchain/blob/96a8bb7a419851396835f0f568bc8070c1dd18b7/clientlib/memory_modeling/memory_addresses.dl)、[数组规则](https://github.com/nevillegrech/gigahorse-toolchain/blob/96a8bb7a419851396835f0f568bc8070c1dd18b7/clientlib/memory_modeling/arrays.dl) 和 [按消费点归组的定义与使用](https://github.com/nevillegrech/gigahorse-toolchain/blob/96a8bb7a419851396835f0f568bc8070c1dd18b7/clientlib/memory_modeling/uses_defs_abstractions.dl)。

## 研究如何对应到实现

| 研究或规范 | 本次采用或检验的内容 |
|---|---|
| [Precise Static Modeling of Ethereum “Memory”, OOPSLA 2020](https://www.nevillegrech.com/assets/pdf/ethereum-memory-oopsla.pdf) | 用相对游标的偏移识别数组和 ABI 字段，把多个写入归入同一 CALL、RETURN 或哈希消费点。实现同时保留 32 字节物理写入和有用字段的字节宽度。 |
| [Inferring Needless Write Memory Accesses on Ethereum Bytecode, TACAS 2023](https://arxiv.org/abs/2301.04757) 和 [Harnessing heap analysis for the synthesis of superoptimized bytecode](https://doi.org/10.1016/j.jss.2024.112284) | 从分配点、访问偏移和后续读取判断内存作用。已有残余写需求分析先执行，新模板仍为未解析读保留物理效应。 |
| [Practical Verification of Smart Contracts using Memory Splitting, OOPSLA 2024](https://doi.org/10.1145/3689796) | 分区的可用前提是排除跨区副作用。这直接对应游标与 ABI 帧的重叠检查、短返回前缀和未知背景。 |
| [Elipmoc, OOPSLA 2022](https://www.nevillegrech.com/assets/pdf/elipmoc-oopsla22.pdf) 与 [Shrnkr, ISSTA 2025](https://arxiv.org/abs/2409.11157) | 上下文用于区分共享代码。这里只在消费点需要时重绑入边，并给反向查询设置预算，避免扩大所有路径上的字节状态。 |
| [SUPA](https://arxiv.org/abs/1701.05650)、[LLVM MemorySSA](https://llvm.org/docs/MemorySSA.html) 与 [LLVM DSE](https://github.com/llvm/llvm-project/blob/main/llvm/lib/Transforms/Scalar/DeadStoreElimination.cpp) | 按需求逆查 reaching definition，跨过已证不相交的写，遇到未知 clobber 即停。前驱对来源不一致时，单一全局替换不成立。 |
| [SigRec](https://doi.org/10.1109/TSE.2021.3078342) 和 [Solidity ABI](https://docs.soliditylang.org/en/latest/abi-spec.html) | 编码形状需要真实操作数、步长、长度和消费窗口支持。四字节选择器单独不足以恢复某个源类型。 |
| [Solidity 内存布局](https://docs.soliditylang.org/en/latest/internals/layout_in_memory.html)、[EIP-211](https://eips.ethereum.org/EIPS/eip-211) 与 [EIP-5656](https://eips.ethereum.org/EIPS/eip-5656) | 编译器惯例用于形成候选。空路径的哨兵字、CALL 的旧尾部及手写正向复制的重叠行为依据实际 EVM 写入保留。 |

## 正确性与复测

固定语言 HIR、源程序、执行器及全轨迹观察仍走仓库的独立验收。新对象位于反编译的读取层。Lean 定理分别覆盖数组的完整后继字节和 extent、重叠 ABI 字段、截短返回、整字移动、输出覆盖与原始窗口回退。原始 SSA、CFG 和展示模板之间的连接还由真实字节码回归检查。Router 的 `getAmountsOut(1,[1,1])` 通过参考 EVM 与实际执行器逐步运行，检查复制出的两个参数字及最后一次整字清零后的全部内存。

另外对主网区块 26,601,123 做了三次只读 `eth_call`。`quote(2,3,9)` 返回 6，`getAmountsOut(10¹⁸,[WETH,USDC])` 返回四个 ABI 字 `[32,2,10¹⁸,1463631984]`，重复 WETH 的路径返回完整的 `Error("UniswapV2Library: IDENTICAL_ADDRESSES")`。区块哈希为 `0x71ad22fdf4c26e41487a59f8dd1e5e0a85c2ce4c639651e3d4ed496d5a6c094e`。这些调用核对的是部署合约的外部行为。

基准以 8 个 Lean 工作线程、CPU 32–40 交替执行两个版本，记录完整 stdout 摘要。CLI 读入、分析、渲染、输出和退出均计时；两轮是这台机器的观测范围。可在两个检出目录各完成一次构建后复测。

```sh
env LEAN_NUM_THREADS=8 taskset -c 32-40 python3 Tests/bench_memory_reading.py \
  --baseline "$BASELINE/.lake/build/bin/decompile" --candidate .lake/build/bin/decompile \
  --fixtures Tests/Fixtures/router02.hex Tests/Fixtures/weth9.hex \
  --views source structured --profiles unrestricted evm64 --rounds 2 \
  --save-outputs /tmp/router-object-listings --output /tmp/router-object-bench.json
.lake/build/bin/decompile --source-order --reading-context evm64 \
  --memory-diagnostics /tmp/router-object-sites.json --file Tests/Fixtures/router02.hex
```

CLI 候选二进制来自 `7a6a438d3e7d0ca9b95e219aa4f69b9fe6fa7124`，SHA-256 为 `9c84888936fef84e49d88d096e24af9766ae0b4729ab82dfe624b1ea61014659`。阅读层还通过原有上下文模式、自适应模式下两种阅读视图、物理 SSA 以及 WETH9 的浏览器集成回归。
