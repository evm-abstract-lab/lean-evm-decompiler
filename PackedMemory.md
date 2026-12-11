# Router02 的打包内存与交易对地址

在 `removeLiquidityETH` 的成功地址分支，Router02 调用 `pairFor`。源程序先对排序后的两个代币地址做 Keccak，再对固定前缀、factory、前一个哈希和 init-code hash 做第二次 Keccak。取第二个哈希的低 20 字节就是交易对地址。这两条物理指令位于 PC 16682 和 16808。[UniswapV2Library.pairFor](https://github.com/Uniswap/v2-periphery/blob/ed24991304291297c3b4a52818d02f46a17aa9a2/contracts/libraries/UniswapV2Library.sol) · [EIP-1014 的 85 字节地址公式](https://eips.ethereum.org/EIPS/eip-1014)

## 为什么看见了掩码和两层内存覆盖

PC 16601 读出槽 `0x40` 的游标 `p`。以 `p` 为起点，编译器预留一个 32 字节的长度头。PC 16650 的 MSTORE 从 `p+32` 写第一个地址，PC 16660 的 MSTORE 从 `p+52` 写第二个地址。SHL 左移 96 位，把输入字的低 160 位放到大端字的前 20 字节。AND 选中同样的高 20 字节。第二个 MSTORE 覆盖前一个字的末 12 字节。两个写入各有 32 字节，哈希却只消费 40 字节。阅读版的 `address(x)` 表示取输入字的低 20 字节。

此前的执行器已经能在具体运行时验证两组候选哈希片段，阅读版仍需覆盖所有被接纳的调用路径。

PC 16662 随后重新读取 `[64,96)`。旧阅读版必须判断字段写入是否碰到这个槽，才知道两次游标读取是否相同。因此它把写入历史展开为 `patch_window` 和 `overlay_slice`。这个比较在普通交易路径上可以静态消去。某些合法输入确实可以覆盖游标。测试把初始游标设为 44、两个地址的低位设为 1 和 2，真实 EVM 重新读取到 1，实际哈希输入长 83 字节，下一游标为 116。[反例及逐指令 EVM 核对](Regression/PackedHashReading.lean)

## 实际恢复的两个对象

| KECCAK PC | 普通分配时的头地址 | 字段宽度与含义 | 数据长度 | 初始游标为 128 时的下一游标 |
| ---: | --- | --- | ---: | ---: |
| 16682 | `p` | 20 字节地址、20 字节地址 | 40 | 200 |
| 16808 | `p+72` | 1 字节 `ff`、20 字节 factory、32 字节 salt、32 字节 init-code hash | 85 | 317 |

阅读版对这个具体调用显示 `abi.encodePacked(address(value120), address(value119))`。第二个编码包含相同调用上下文中已知的 factory 地址。分配结果的 `.data` 直接作为 Keccak 输入，`.next` 是实际写回的游标。原基本块随后返回，调用者继续从 `mem64` 构造外部调用。

`memory.allocatePacked` 表示带内存效果的已验证打包分配。它保留实际的长度头、所有字段写入和游标更新。第一次分配的最终整字写入还覆盖新游标之后 12 个字节。回归会先在那里写入 `ff`，再检查 12 个字节确实变成零，并比较整个输出内存的长度及内容。只把两段改写为纯哈希并删除分配，会丢掉这些后续可观察的效果。

不同调用者共享同一段物理代码。数值证书中有 42 个上下文，其中 11 个初始游标为 128，5 个为 317，其余 26 个没有单点值。结构化视图在选中的源图路径上，再用已恢复的块入口字面操作数和上下文栈范围排除不可能的调用者。只有剩余的每个上下文都同意同一基址，并且字节覆盖检查通过时，才使用普通打包表示。完整源顺序必须覆盖所有调用者。

这项提升只接管原来仍需读取物理窗口的哈希。先前已知的完整输入保留原有值。反向需求计算结束后，再丢弃被取代的游标和长度读布局。

当基址仍不确定时，`memory.packWords` 显示相同的字段与顺序，并按真实写入重建头地址、长度、哈希窗口和下一游标。`Packet.forward_source` 从原游标样本与相交的写入恢复第二次游标读取，同时证明输出内存、实际哈希字节、长度、头地址及下一游标与源写入序列一致。每个写入起点按 256 位算术回绕。一次 MSTORE 内部的字节按自然地址连续。实际 SSA 的操作和 gas 检查点由原执行器处理。[求值、完整内存及普通 ABI 字节的证明](Decompiler/Memory/PackedHash.lean) · [字段截断与补零的证明](Decompiler/Memory/PackedFieldFacts.lean) · [SSA 识别条件](Decompiler/Memory/PackedHashScan.lean)

## 实测

对同一份 21,943 字节的部署代码，主网指定区块的 factory `getPair(USDC,WETH)` 返回 `0xb4e16d0168e52d35cacd2c6185b44281ec28c9dc`。独立计算 40 与 85 字节的预像得到相同地址，仓库内参考 EVM 也确认了两个原始读点的字节、哈希结果及后续内存。上游 Gigahorse 的同一合约记录在 `MemoryStatement_ActualArgNew` 中为第一个哈希的 22 个 TAC 克隆各给出两个有序参数。第二个哈希在该关系中没有行。`StatementUsesMemory_ActualMemoryArg` 则为其每个克隆记录一个内存参数。[物理位置、字段和固定区块查询](benchmarks/packed-hash-sites.json)

源顺序中两个物理哈希的原始内存窗口都已恢复。结构化视图把同一 helper 展开 54 次，16 次能确定普通打包，38 次使用精确的别名处理。这对应两条哈希的 32 个普通打包和 76 个依赖内存的打包。用户示例从初始游标到第二个哈希的完整输出从 52 行变成 8 行。普通形式和别名形式均保留分配效果，计数没有把它们当成物理内存消失。

| Router02 默认阅读 | 普通 MLOAD | 普通 MSTORE | 原始内存哈希输入 | 已证实的打包分配 | 保留别名的分配 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 源顺序 #47 | 94 | 182 | 2 | 0 | 0 |
| 源顺序 本次 | 94 | 172 | 0 | 0 | 2 |
| 结构化 #47 | 460 | 1,150 | 108 | 0 | 0 |
| 结构化 本次 | 444 | 610 | 0 | 32 | 76 |

同一台 AMD EPYC 7B13 使用 CPU 32–40 和 8 个 Lean 线程，两个已构建的二进制分别以新进程输出完整结果，按 AB/BA 顺序交替运行。Router 四组八次最长 8.97 秒。WETH9 四组中位数 0.53–2.45 秒。每一组的两次输出 SHA-256 相同。[32 个样本、输出哈希与资源用量](benchmarks/router-packed-memory.json)

| 视图 | gas 配置 | #47 中位数 | 本次中位数 | 本次两次区间 |
| --- | --- | ---: | ---: | ---: |
| 源顺序 | unrestricted | 6.73 s | 6.92 s | 6.38–7.45 s |
| 源顺序 | evm64 | 6.74 s | 6.79 s | 6.76–6.81 s |
| 结构化 | unrestricted | 8.44 s | 8.64 s | 8.32–8.97 s |
| 结构化 | evm64 | 9.17 s | 8.60 s | 8.58–8.62 s |

网页一次生成结构化、源顺序和 SSA 视图。最初部署的 Router 冷请求分析耗时 9.987 秒，HTTP 用时 10.261 秒。移除已替代的局部读布局后，同机 systemd 冷进程按 AB/BA 顺序测得调整前 9.208 和 9.011 秒，调整后 8.780 和 8.372 秒，三个视图的 SHA-256 都一致。最终局域网冷请求分析用时 9.143 秒，HTTP 用时 9.416 秒，命中缓存后用时 0.324 秒并显示原始耗时。[局域网验证与哈希位置记录](benchmarks/packed-hash-sites.json)

复现时分别运行以下命令。诊断中的 `packedHashInputs` 列出源 MSTORE、逻辑宽度、数值证书的基址与上下文数。

```sh
lake build
.lake/build/bin/decompile --reading --file Tests/Fixtures/router02.hex
.lake/build/bin/decompile --source-order --memory-diagnostics /tmp/packed-router.json --file Tests/Fixtures/router02.hex
env LEAN_NUM_THREADS=8 taskset -c 32-40 python3 Tests/bench_memory_reading.py \
  --baseline /path/to/pr47/decompile --candidate .lake/build/bin/decompile \
  --fixtures Tests/Fixtures/router02.hex Tests/Fixtures/weth9.hex \
  --views source structured --profiles unrestricted evm64 --rounds 2 \
  --save-outputs /tmp/packed-stdout --output /tmp/packed-bench.json
```
