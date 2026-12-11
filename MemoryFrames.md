# Router02 的回滚内存

在 Uniswap V2 Router02 的 `removeLiquidityETH`（选择器 `0x02751cec`）中，传入 WETH 自身作为 token，会走到 `sortTokens` 的地址相等分支。这条路径的结构化输出如下。

```text
require(v535 != 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2, on_fail {
    revert Error("UniswapV2Library: IDENTICAL_ADDRESSES")
})
```

对以太坊主网 Router02 做只读 `eth_call`，参数取 `(WETH, 1, 0, 0, 0x80, UINT256_MAX)`，得到 132 字节回滚数据。原生回归在独立 EVM 执行的 PC 20006 逐字节比较了这同一个结果。[运行时语义回归](Regression/MemoryObjectReading.lean)

## 这段内存究竟装了什么

令 `p` 为 PC 19929 从 `[0x40,0x60)` 取出的字。区间均是左闭右开，偏移相对于 `p`。

| 源 PC | 写入的区间 | 对回滚数据的作用 |
| ---: | --- | --- |
| 19964 | `[0,32)` | 写入以四字节 `08c379a0` 开头的大端字。后续写入会覆盖其后 28 字节。 |
| 19977 | `[4,36)` | 写入字符串数据相对于 ABI 参数区的偏移 32。 |
| 19981 | `[36,68)` | 写入 UTF-8 字节长度 37。 |
| 19992 | `[68,105)` | 从这份 runtime 的 `0x5400` 复制 37 个字节。 |
| 无 | `[105,132)` | 这 27 个填充字节来自先前的内存。 |

PC 20001 再次读取 `0x40` 得到 `q`。PC 20006 取从 `q` 开始、长度为 `sub256(add256(p,132),q)` 的字节。若写入触及游标槽，`q` 可以不同于 `p`。在测试中把初始游标设为 60，真实 EVM 会把它改成 32，同类编码器实际回滚 160 字节；另一条夹具让未写的填充保留 `0xff`。[别名和非零填充的执行检查](Tests.lean)

## #46 的第一个精度损失

#46 按物理 PC 发布绝对字节值。PC 20006 由 65 个已验证的源图上下文共享。其中 41 个失去了单点起始地址或长度；另外 24 个地址和长度精确。13 个基址为 128、5 个基址为 317、3 个基址为 506 的实例能证明相同的全部 132 个字节。还有 3 个基址同为 317 的实例恰好只缺最后 27 字节。改进后的视图在这些位置拼接编码前 105 字节和 `memory[0x1a6, length=27]`。在该数值证书上逆向查询，分别遇到 PC 5180、6508、12674 的潜在重叠写。候选清单里已有完整字符串，但在所有调用者上逐字节成立的条件没有满足。

结构化视图沿布局中实际选中的源边传播可达上下文。独立标签、循环头、合流和无法检查的片段从该位置的全部上下文重新开始。只在相关实例非空、全部有结果并且一致时发布确定字节。图的每条已验证反向边必须存在于新的前向索引。Lean 证明一次成功的路径筛选保留了经过这些源边的每一个上下文。源顺序视图可用来查看所有调用者共用的结果。[路径传播与覆盖证明](Decompiler/Memory/ContextWindow.lean)

## 缓冲区相对写入

识别器从真实 SSA 的两次游标采样、相对地址、写入顺序和末端减法恢复编码器。代码复制必须来自同一份原始代码，写入列表要与候选的选择器、参数偏移、字符串长度、内容及写入宽度逐项相等。分支、外部调用、未知字段或未处理的覆盖会阻止这项识别。只对以回滚结尾的已识别后缀进行值恢复，保留它前面的独立操作。

`abi.errorFrame("…", cursor_slot=0x40, body=copy, padding=preserve(27), background=memory)` 表示一个有可执行定义的字节值。它读取入口游标，按真实覆盖关系从该旧字推导写入后的游标，再从最新写入或未改变的入口内存取回结果字节。每个结果字节都按需计算。每条写入的起点使用 256 位地址运算，单条写入内部的字节按自然地址连续。即使游标损坏、地址回绕或填充非零，`Frame.value_source` 仍证明这个操作数等于源写入序列及最终重新读取所得到的字节。这个定理的对象是已提取的写入序列。当所有相关上下文的起点及长度一致时，模减等式还能证明两次游标的值相等。`Encoding.observed_byte` 逐字节验证前缀写入和其后未写的字节。源端绑定和最终渲染另由真实字节码及浏览器回归覆盖。[求值器与证明](Decompiler/Memory/ErrorFrame.lean)

## 仍保留的内存

源顺序按完整输出计数，每个物理 helper 只列一次。结构化视图会按调用路径多次展开同一 helper。参数化错误帧仍可能读取入口内存；它与完全独立于内存的 `revert Error(...)` 分开计数。原始 SSA 继续显示每条 EVM 指令及其 PC。

| 视图 | 版本 | 显式 MLOAD | 显式 MSTORE | 显式复制 | 完整 Error | 参数化错误帧 | 仅余填充切片 | 候选匹配 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 源顺序 | #46 | 128 | 247 | 36 | 26 | 0 | 0 | 9 |
| 源顺序 | 本次 | 94 | 182 | 21 | 26 | 20 | 0 | 0 |
| 结构化 | #46 | 873 | 2,146 | 191 | 53 | 0 | 0 | 251 |
| 结构化 | 本次 | 460 | 1,150 | 59 | 72 | 260 | 3 | 0 |

识别器在 48 个物理 REVERT 位置找到编码器。源顺序中有 26 个完整字符串，20 个结果依赖入口内存，还有两个 `INVALID_PATH` 位置（PC 16338 和 18042）复用此前已经得到的完整字节值。#46 的 20 个物理回滚窗口中，9 个显示候选字符串，11 个只显示原始窗口。

两个源视图中还有 24 个索引物理读、8 个索引物理写和 23 个仍依赖物理输入窗口的外部调用。其余 21 次显式复制是 18 次 CALLDATACOPY 和 3 次 RETURNDATACOPY。源顺序下仍可见的普通 MLOAD 中，38 处读取 `0x40`，51 处读一个变量给出的地址，5 处读计算出的地址。普通 MSTORE 中，20 处写游标槽，45 处写其他字面地址，88 处写由变量给出的地址，29 处写计算出的地址。这里按地址拼写统计；要进一步消除它们，需要证明读点的到达写入、重叠和跨调用的值来源。[每个回滚位置的写入、宽度和覆盖](benchmarks/router-error-frames.json)

## 耗时

同一台 AMD EPYC 7B13，两个原生二进制共用 CPU 32–40 与 8 个 Lean 工作线程。按 AB/BA 次序启动新进程，完整输出落盘，每个配置及版本的两次 stdout 哈希必须一致。Router02 与 WETH9、两个视图和两种 gas 配置共 32 个样本。没有清空操作系统的文件缓存。WETH9 的四组中位数为 0.50–2.43 秒。[原始样本、哈希、耗时和 RSS](benchmarks/relative-frame-performance.json)

| Router02 | gas 配置 | #46 中位数 | 本次中位数 | 本次两次实测 |
| --- | --- | ---: | ---: | ---: |
| 源顺序 | unrestricted | 6.73 s | 6.98 s | 6.94–7.03 s |
| 源顺序 | evm64 | 6.70 s | 6.58 s | 6.41–6.76 s |
| 结构化 | unrestricted | 8.97 s | 8.57 s | 8.32–8.83 s |
| 结构化 | evm64 | 8.72 s | 9.15 s | 9.02–9.29 s |

网页一次生成结构化、源顺序、逐指令 SSA 和分析计数。在首次局域网部署中测到一次 **10.908 秒**。随后将 SSA、代码哈希与分析计数的生成安排在两个阅读视图渲染期间，完成所有产物后才停止计时。在两种 CPU 亲和设置上用 systemd 交替启动新服务，调整前的四次分析为 8.922–9.121 秒，调整后的四次为 **8.462–9.109 秒**；三个文本的 SHA-256 和分析计数全部一致。局域网服务先后两次冷启动分别用了 8.923 秒和 **8.827 秒**。最终版本的首次 HTTP 请求为 9.106 秒，缓存请求为 0.303 秒，页面显示首次分析耗时 8.83 秒。单次试验受主机负载影响。[全部网页冷请求、超时样本与缓存记录](benchmarks/relative-frame-viewer.json)

## 研究依据

- Albert 等人在 *Inferring Needless Write Memory Accesses on Ethereum Bytecode* 中先分析分配点形成的内存区域，再检查后续读取。这个区别用于界定何时能折叠整个终止块，何时必须保留先前写入。[TACAS 2023](https://arxiv.org/abs/2301.04757)
- *Harnessing Heap Analysis for the Synthesis of Superoptimized Bytecode* 进一步追踪区域内部的偏移。这里采用基址加字段偏移，额外检查真实写入的先后顺序、部分末字和 256 位地址运算。[Journal of Systems and Software](https://doi.org/10.1016/j.jss.2024.112284)
- *Practical Verification of Smart Contracts using Memory Splitting* 用保守的指针分析决定哪些内存可以独立处理。本例中的游标槽与输出缓冲区可能相交，原有 32 字节样本足以按覆盖关系重建游标。[OOPSLA 2024](https://johnadtoman.com/assets/oopsla-2024.pdf)
- Gigahorse 的内存建模把同一消费点的写入按相对偏移归成高级参数。这里用相同的关系恢复字段，输出还需要给出不规范填充时的确切字节。[Gigahorse 内存建模](https://github.com/nevillegrech/gigahorse-toolchain/tree/96a8bb7a419851396835f0f568bc8070c1dd18b7/clientlib/memory_modeling)

## 复现

```sh
lake build
.lake/build/bin/decompile --reading --file Tests/Fixtures/router02.hex
.lake/build/bin/decompile --source-order --memory-diagnostics /tmp/router-frames.json --file Tests/Fixtures/router02.hex
env LEAN_NUM_THREADS=8 taskset -c 32-40 python3 Tests/bench_memory_reading.py \
  --baseline /path/to/pr46/decompile --candidate .lake/build/bin/decompile \
  --fixtures Tests/Fixtures/router02.hex Tests/Fixtures/weth9.hex \
  --views source structured --profiles unrestricted evm64 --rounds 2 \
  --save-outputs /tmp/frames-stdout --output /tmp/frames.json
```
