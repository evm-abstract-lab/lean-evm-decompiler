# 内存值提升的范围和验证

默认反编译入口依次执行 `Pass.specializeMemory` 和 `Pass.propagateValues`。优化后的程序仍从 PC 0 的 Osaka 新帧运行。调用环境、gas、账户、已有存储和字节码可以任意选择。取 `fullTrace` 时，Lean 证明两个解释器在每个源检查点的完整状态相等，包括字节数组的实际长度、活动字数、异常优先级、子调用与回滚。CFG 契约也随 pass 保持。[顶层定理](Decompiler/Soundness.lean) · [单步模拟](Decompiler/Proof/Activation.lean) · [组合证明](Decompiler/Proof/MemoryPass.lean)

## 什么时候可以直接使用一个值

WETH9 的存款分支在 PC 4 把 `0x60` 写进 `[0x40, 0x60)`。哈希的两个临时字占用 `[0, 0x40)`，随后存款金额写在 `[0x60, 0x80)`。因此 PC 1225 和 1238 的两个读取都得到 `0x60`。日志长度化简为 32，阅读版显示 `log2(be32(msg.value), …, msg.sender)`。在 `--ir` 中仍可看到两个读取各自的 PC、常量操作数和 gas。

如果一个前驱往 `0x40` 写 `0x60`，另一个前驱往同一位置写调用数据中的字，两条边就给块参数 `mem64` 传入各自的值。在汇合点执行 `v22 = mem64`。即使旧候选表里只有 `[96]`，调用者传入 7 时仍会得到 7。若某条路径写入的地址与该范围可能重叠，执行器在有字节来源证明的路径上使用 SSA 实参，在其余路径上读取当前内存。阅读版只在所有到达上下文都支持时显示无后备的操作数。[执行回归](Regression/CertifiedValues.lean)

分析从 PC 0 的空形参开始，沿正常边传递字的来源和最近写入。条件未知时保留两个方向，间接跳转目标未知时纳入全部合法目标。独立检查器核对入口、每个上下文的后继和每一项公开的操作数。回边可以忘掉常量和内存槽。达到探索预算仍未闭合时，整个新表作废。运行时在入边绑定操作数，Lean 证明绑定的字等于对应的 MLOAD，字序列等于覆盖整个区间的精确字节。改变可执行指令会使原表失效。[分析与检查器](Decompiler/Memory/ValueFlow.lean) · [路径覆盖证明](Decompiler/Proof/ValueCoverage.lean) · [字节与操作数证明](Decompiler/Proof/ValueOperands.lean) · [检查点等价证明](Decompiler/Proof/ValueExecution.lean)

## 在程序中恢复值

| 技术 | 实际降低的操作 |
| --- | --- |
| 内存 SSA 与标量替换 | 写入定义字值，实际控制边传递当前内存版本。重复读取可以直接引用具名值。同一块入口也可以接收多条来路上写入的不同值。 |
| 值编号和别名分析 | 规范化 256 位仿射指针，消去同基址的差，识别重复读和已存入的地址表达式。不同符号基址的潜在重叠由实际字节区间检查。 |
| 数值与路径分析 | 有限集合、区间、已知位、模同余和按分支细化产生地址、长度和值候选。按栈高及返回地址分上下文，回边变化过多时拓宽。固定地址候选可使用带地址校验的直接索引寄存器。 |
| 路径分区与按需切片 | 有界反向追踪前驱，并行重绑块参数。在每条路径上分别推导消费区间的来源，合流时提供独立候选。真实来路上的最新相交写入决定哪些候选可用。 |
| 字节分段与按位重建 | 整字、低字节和不可变缓冲区视图都是定义。未对齐访问按最新写入边界分割。部分覆盖的字也可直接从相关 SSA 字节拼成 256 位值。 |
| 写入消除 | 后续写入完全覆盖的片段可从当前版本剪掉。已有同值整字且实际字节长度足够时可跳过重复定义。未写过的零区可以直接给出零。先前检查点仍可重建。 |
| 不可变来源与外部效果 | calldata、部署代码、外部代码和返回数据可直接供给需要的字。MCOPY 先读取旧版本，处理重叠。哈希、日志、RETURN、REVERT、调用输入和 CREATE2 initcode 只请求各自的区间。 |
| 调用摘要 | 普通世界状态操作保留内存寄存器。子调用有独立内存，恢复父帧时只改写输出窗口中实际返回的前缀，互不相交的寄存器可继续使用。 |

保留候选的操作在运行时逐个核实候选的实际生产者、位置、长度及最新相交写入。即便有人替换整个候选表，`Proof.Memory.preserves` 仍然成立。独立输入切片和字节拼接的证明直接对应 Osaka 的大端序、补零和数组覆盖规则。[值分析](Decompiler/Graph.lean) · [路径切片](Decompiler/Memory/Preimage.lean) · [字节分段证明](Decompiler/Proof/Segments.lean) · [寄存器证明](Decompiler/Proof/Registers.lean) · [返回窗口证明](Decompiler/Proof/ReturnMemory.lean)

分析设计参考了编译器中的内存定义与使用关系、跨块可用值、符号区间分段，以及 EVM 字节码上的无用写入分析。完整轨迹使中间写入仍可被观察，所以删除写入时必须保留该检查点的重建能力。[LLVM MemorySSA](https://llvm.org/docs/MemorySSA.html) · [LLVM GVN 与读取消除](https://blog.llvm.org/2009/12/introduction-to-load-elimination-in-gvn.html) · [Cousot 等的数组分段](https://www.di.ens.fr/~cousot/COUSOTpapers/POPL11.shtml) · [EVM 写入分析](https://arxiv.org/abs/2301.04757) · [Solidity 优化器](https://docs.soliditylang.org/en/latest/internals/optimizer.html) · [EIP-5656 的重叠复制语义](https://eips.ethereum.org/EIPS/eip-5656)

## 实测结果

以下静态数据来自 `decompile --stats`。每条物理源指令计一次，包含保留的不可达字节。一个读点可以同时拥有固定地址、字节片段和常量候选，各列有交集。

| 样本 | MLOAD | 具有地址候选的读点 | 具有字节拼接候选的读点 | 具有输入拼接候选的消息指令 |
| --- | ---: | ---: | ---: | ---: |
| WETH9 | 38 | 36 | 5 | 0 |
| Router02 | 347 | 242 | 78 | 30 |

对同一批物理源指令，新的路径分析在 WETH9 的 38 个 MLOAD 中给 24 处生成了直接操作数，另有 43 处哈希、日志或退出指令可以直接使用完整字节序列。Router02 的整份上下文表在当前预算内未能闭合，因此它继续使用带后备的内存分析。

在 WETH9 的 `approve` 上，4 次根帧 MLOAD 均取得 SSA 值。两次哈希直接重建输入。Router02 的真实 `getAmountsOut` 字节码使用两种测试代币和一个固定返回储备 100、200 的交易对。输入金额 10，输出数组为 `[10, 18]`。30 次根帧 MLOAD 中，26 次使用寄存器或写入值，另 4 次直接读取不可变输入。这里统计成功执行的检查点，不外推到其他调用。[可重复的执行回归](Regression/MemoryDomains.lean)

Router02 的 PC 16682 拼出两个 20 字节地址，PC 16808 拼出 1、20、32、32 字节的 CREATE2 哈希输入。PC 21331 跨越一个条件跳转，从 PC 21301 的字中取前 4 字节，作为 STATICCALL 的输入。PC 21373 和 21379 可以分别从那次调用实际返回的前缀取两个字。将返回数据缩短，未覆盖的字节仍来自调用者原内存。[不可变源与内存版本](Decompiler/IR/Memory.lean) · [共享调用语义](Decompiler/IR/Calls.lean)

```sh
lake build
lake test
.lake/build/bin/decompile --stats --file Tests/Fixtures/router02.hex
.lake/build/bin/decompile --ir --file Tests/Fixtures/router02.hex
lake env leanchecker --fresh --verbose Decompiler.Soundness
```

## 精度边界

无后备的值传播每个上下文最多追踪 32 个整字槽，每个字节操作数最多覆盖 256 字节。未知写地址会使当前的整字事实失效。未能完整证明的地址和长度保留精确的区间读取。捕获调用者现场、输出完整轨迹或压实超过 32 条活动定义的历史时，可以物化字节数组。压实后，后续读取仍可从该数组取得字节。路径切片最多向前追踪 6 个块，每处最多保存 4 份分支方案，单份方案最多拼接 512 字节。这些预算限制静态显示的精度。无论预算如何，源程序原有的计费、MSIZE、越界和异常检查都在相应 PC 生效。定理的参照是仓库固定的 Osaka 执行帧模型。[资源边界与后备路径](Decompiler/Memory/Analysis.lean) · [解释器](Decompiler/IR/Activation.lean)
