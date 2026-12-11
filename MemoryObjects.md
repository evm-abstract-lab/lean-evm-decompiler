# Router 内存恢复与反编译耗时

对同一笔字节码，用户可能想知道调用的参数，也可能想追踪循环每条入边传来的完整字节版本。CLI 和网页现在提供两种分析。默认自适应模式对不超过 4,096 个范围证书状态的输入使用完整上下文分析。更大的证书使用物理基本块上的范围、字节和布局协作求解，并用原始上下文图检查具体的内存消费点。没有匹配的范围证书时沿用原有回退。这个阈值是状态数，对不同合约的运行时间没有统一上界。

`--contextual-memory` 或网页的「完整调用上下文」保留 #45 的全图字节求解器。阅读配置 `evm64` 与 `unrestricted` 仍分别表示有、无入口 gas 假设。

## 如何解读输出

| 表示 | 实际恢复的事实 |
| --- | --- |
| `word_array_at(base)[i]` | 一个长度头之后、间距 32 字节的元素。读写仍发生在原 EVM 地址，地址算术保留 256 位回绕语义。这个形式本身不推断 Solidity 类型或下标合法性。 |
| `words32(region, byte_length=n)[i]` | 读取已绑定的不可变区域版本，使用原字节长度和索引。 |
| `word_after_stores(old, slot=p, writes=[...])` | 从同一基本块的真实采样或完整写入出发，按执行顺序合并可能重叠的字节。未获处理的复制或调用写入会终止这条局部推导。 |
| `abi.encodeWithSelector(...)` | 完整输入已恢复。选择器占四字节，后面是顺序确定的整字。捕获值在实际存储位置绑定。 |
| `abi.match_static(memory[...], selector=..., words=k, otherwise=original)` | 源码中的缓冲区构造提供候选。实际输入须匹配选择器和精确长度才能按顺序解读这些字，否则返回原字节。性能统计仍把它计入使用原始内存的 CALL。 |
| `revert Error("...")` | 所有已接纳上下文得到相同的完整字节。重新编码选择器、偏移、长度、字符串和补零后必须逐字节相同。 |

Router02 的 `getAmountsOut` 和 `getAmountsIn` 在 PC 16531 和 18252 体现两种模式的差别。自适应模式能识别原内存的数组元素访问。完整上下文模式在 `evm64` 下还能指出元素来自哪一版循环区域，保留原有区域 φ 和单元不变量。PC 20373 的 STATICCALL 可以显示完整的 `0xe6a43905` 和两个参数。PC 21331 的 `0x0902f1ac` 带有原始内存回退。四字节选择器单独不能确定外部目标的实现。

## 恢复和校验

- 已闭合范围表中，某个 MLOAD 的结果在所有源上下文具有同一个数值时，直接使用这个值。借助实际写入和这个结果，可以重建原本只剩 offset/size 的调用帧。
- 对小而有界的读取窗口，从消费者的每个证书实例向上查找实际前驱。更新只填充尚未确定的字节，支持 MSTORE、MSTORE8 和 CODECOPY。交叠的未知写入、未解决的分支或超过搜索上限都会拒绝这项恢复。写入范围的闭包可以证明此前未写过的尾部仍为零。最终要求所有上下文逐字节一致，输入上限为 256 字节，每个实例最多回查 192 步。
- 独立验证跨度、源范围分析、反向控制图和结构化布局准备共用不可变输入。提交包含并行检查与顺序谓词的等价证明，以及字节包、索引地址、单块字更新和精确字面量的校验。源端的具体采样、到达边和写入语义仍是各读取定理的前提。
- 全量回归用真实 Router 执行比较 PC 19736 和 19837 的 REVERT 载荷。测试覆盖不同缓冲区基址、部分覆盖、未知覆盖、未写字节和非规范补零。完整上下文模式另行运行原有循环数组与 EVM 的核对。

按内存消费者关联相对写入位置、区分数组下标与调用参数的思路参考了 Gigahorse。以上实现在本仓库的原生 Lean 可执行文件中运行。[Gigahorse 内存模型](https://github.com/nevillegrech/gigahorse-toolchain/tree/96a8bb7a419851396835f0f568bc8070c1dd18b7/clientlib/memory_modeling) · [Precise Static Modeling of Ethereum “Memory”](https://doi.org/10.1145/3428258)

## 与 Gigahorse 的逐 PC 对照

两边使用同一份 21,943 字节的 Router02 runtime。对 Gigahorse 的 `ArrayLoadAtIndex` 和 `CallToSignature` 连接 `TAC_Statement_OriginalStatement` 并按原始 PC 去重。再对照本仓库完整 `source/evm64` 输出中的数组与调用操作数。

- Gigahorse 在 27 个物理 MLOAD 上给出索引数组事实，本实现识别了其中 24 个位置。这些位置在自适应模式下仍读取物理内存。
- 本实现给 25 个物理外部调用显示了选择器。其中 10 个输入完整重建，15 个保留动态匹配和原始窗口。这 25 个选择器与 Gigahorse 在相同原始 PC 上给出的签名相符。

这是两个静态结果的一致性检查。动态匹配、完整字节值、源码级函数名有不同的证据要求。[原始 PC 和选择器明细](benchmarks/router-memory-object-sites.json)

## 同机冷进程比较

在同一台 AMD EPYC 7B13 上固定 CPU 32–40、8 个 Lean 线程，交替运行 #45（`70f0ee4`）和本次原生二进制（`08231f7`）。每个合约、视图、配置、版本各启动两个独立进程，落盘完整输出并检查两次的 SHA-256 一致。下表给出每组中位数；最后一列是本次版本的两个实测值所覆盖的区间。[全部 32 个样本、二进制与输出哈希](benchmarks/router-memory-objects.json)

| 合约 | 视图 | gas 配置 | #45 | 本次 | 本次实测区间 |
| --- | --- | --- | ---: | ---: | ---: |
| Router02 | 源顺序 | unrestricted | 32.96 s | 6.30 s | 6.19–6.42 s |
| Router02 | 源顺序 | evm64 | 55.92 s | 6.56 s | 6.55–6.57 s |
| Router02 | 结构化 | unrestricted | 41.63 s | 8.77 s | 8.62–8.91 s |
| Router02 | 结构化 | evm64 | 66.63 s | 8.95 s | 8.87–9.03 s |
| WETH9 | 源顺序 | unrestricted | 0.51 s | 0.50 s | 0.50–0.51 s |
| WETH9 | 源顺序 | evm64 | 0.54 s | 0.52 s | 0.52–0.53 s |
| WETH9 | 结构化 | unrestricted | 1.13 s | 1.11 s | 1.10–1.12 s |
| WETH9 | 结构化 | evm64 | 2.48 s | 2.46 s | 2.45–2.47 s |

Router02 四组加速 4.75–8.52 倍，进程峰值 RSS 的组内中位数从 1,084–1,653 MiB 降至 290–292 MiB。WETH9 完整上下文求解仍保留在默认路径，源顺序输出中的显式读、写和物理 CALL 输入窗口均为零；其进程峰值 RSS 从 80–81 MiB 增至 95–98 MiB。

Router02 在两种 gas 配置的源顺序输出中各有 128 个显式 `mload`、24 个索引读、247 个显式 `mstore`、8 个索引写和 36 次复制。两个配置均有 10 个精确 ABI 调用帧、15 个带回退的调用帧和 26 处完整错误字符串。带回退的帧仍计入 23 个读取物理输入窗口的 CALL。#45 的 `evm64` 则有 119 个显式 `mload`、21 个读取物理窗口的 CALL，能保留部分跨循环的值来源；在此类查询上可选完整上下文模式。结构化输出会重复共享 helper，物理位置比较使用源顺序视图。

以上时间覆盖从本地字节码文件启动 CLI 到完成整个视图的输出。网页一次生成结构化、源顺序和逐指令 SSA，使用单调时钟记录服务端准备与生成时间；RPC 取码、HTTP 传输和浏览器绘制不计入 `analysisMs`。命中缓存时显示首次生成的耗时及缓存标志。

## 复现

```sh
lake build
.lake/build/bin/decompile --source-order --reading-context evm64 --file Tests/Fixtures/router02.hex
.lake/build/bin/decompile --reading --contextual-memory --reading-context evm64 --file Tests/Fixtures/router02.hex
.lake/build/bin/decompile --source-order --memory-diagnostics /tmp/router-memory.json --file Tests/Fixtures/router02.hex
```

同机比较需要保留两个版本的原生二进制。下面的路径分别指向本地构建的 #45 和当前候选。

```sh
env LEAN_NUM_THREADS=8 taskset -c 32-40 python3 Tests/bench_memory_reading.py \
  --baseline /path/to/pr45/decompile --baseline-revision 70f0ee403da5604eb12fb642a3d53eff2d5c4c24 \
  --candidate .lake/build/bin/decompile --candidate-revision "$(git rev-parse HEAD)" \
  --fixtures Tests/Fixtures/router02.hex Tests/Fixtures/weth9.hex \
  --views source structured --profiles unrestricted evm64 --rounds 2 \
  --save-outputs /tmp/memory-objects-stdout --output /tmp/memory-objects.json
```

诊断中的 `constantWindows` 带有原始 PC 和精确字节，`localWordReads` 列出样本来源和中间写入数，`callShapes` 记录候选选择器和参数写入位置。打印统计分别计数显式内存操作、仍访问物理内存的索引操作、不可变区域读取以及有回退的调用帧。
