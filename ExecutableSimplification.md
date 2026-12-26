# 如何检查简化后的高级程序

先用一个包含一次乘法的入口，分别读正文和完整文件。

```sh
lake build decompile
cli=.lake/build/bin/decompile
src=5f3560e01c6312345678146011575f80fd5b6004356007025f5260205ff3
dir=$(mktemp -d)
"$cli" "$src"
"$cli" --formal "$src" > "$dir/program.evm"
"$cli" verify-text "$dir/program.evm" --source "$src"
"$cli" --artifact "$src" > "$dir/artifact.json"
"$cli" verify-exact "$dir/artifact.json" --source "$src"
```

入口比较的常量是 `0x12345678`。参数区的第一个字出现在 `7 * abi.head(0)` 里。
在制品中，`layouts[0].params[0]` 给出了这次读取的两套 UTF-8 字节区间，
`uses` 记录它参与乘法的位置。乘法本身无法区分源声明中的整数类型，因而
`candidate` 仍为 `unknown`。

## 哪些值可以省掉

1. [分支与循环](Decompiler/High/Flow/Loop.lean)在入口保留确定的字面量。
   例如，三项中只有中间一项是固定的返回地址时，汇合只需传两个值。
   `Loops.projected` 证明传递的表达式给出对应的运行时值，
   `Loops.slotWords` 证明可以重建完整向量。容量检查仍然使用原始高度。
   如果某条到达边不满足约束，编译器不能采用这次汇合。
2. [局部替换](Decompiler/High/Simplify/Rewrite.lean)可以移除未使用的纯计算，
   或把一个只读一次的值放进使用它的表达式。动态费用引用也计作读取。
   消失的绑定保留原来的付费顺序，连续的费用可以共用一对括号。
   若某个检查点耗尽 gas，仍在该检查点结束。
3. [函数提取](Decompiler/High/Outline/Verified.lean)把重复的直线计算变成
   可执行的声明和调用。涉及缓冲区的片段显式传入初始缓冲区和所需局部值，
   接收仍然存活的结果和必要的新缓冲区。搜索以指纹筛选候选。
   每个候选都要重新构造函数体、核对实际声明、证明费用和结果的对应关系。
   `f0` 等编号由当前程序生成，无法据此还原 Solidity 私有函数的名字。
4. [多入口循环](Decompiler/High/Flow/MultiEntry.lean)处理普通结构化搜索
   无法闭合或会重复展开长路径的程序。[有界工作队列](Decompiler/High/Flow/Demand.lean)收集入口
   和可能的返回地址。最终构造重新检查每条传入边、每个候选目标和非法跳转。
   循环标签选择已构造的分支，每次进入都执行原始 `JUMPDEST` 对应的检查点。
   [分支入口](Decompiler/High/Flow/Routes.lean)按标签分组，检查每个入口能选中自己的函数体。
   [并行赋值](Decompiler/High/Flow/PrefixTransfer.lean)先保留所有出边都能原样传递的寄存器，
   再写入发生变化的部分，最后更新标签。只需传递标签时直接写入它。
   即使两个局部值的类型和位宽相同，仍要核对它们是不是同一个绑定。
   深递归、未知内存和过大的目标集仍可能耗尽预算。

## 怎样读一个被简化的条件

```sh
src=600435602435105f50156010575f5ffd5b00
"$cli" "$src"
"$cli" --formal "$src"
```

这段代码先读取两个参数，再执行 `LT`。比较与 `ISZERO` 之间还有一次压栈和弹栈。
原来的正文要先读 `bool.word((abi.head(1) < x0))`，再判断这个字是否为零。
现在能直接读到 `unless (abi.head(1) >= x0) { revert hex"" }`。
两个比较、压栈、弹栈和跳转的收费仍逐项出现在正式文件中。
[局部重写](Decompiler/High/Simplify/Reduction.lean)区分无符号比较和生成整数的有符号原语。
它检查原表达式和替换表达式是否纯，并证明对所有符合词法关系的环境，两边计算出
同一个值或都没有结果。[小步证明](Decompiler/High/Simplify/Execute.lean)再处理失败前的静默步骤。

多个地方重复同一次选择时，[选择函数](Decompiler/High/Outline/Selection.lean)
可以接收几个数值，返回一个或多个选中的结果。例如根据两个地址的大小决定一对值的顺序。
调用不会复制整个缓冲区。执行只经过选中的一臂，分支内的价格保留在原来的条件下。

## 连续构造映射键时为什么能省掉一次写入

```sh
src=60243560043560076020525f5260405f206020525f5260405f20545f5260605ff3
"$cli" --formal "$src"
```

先在字节 0 和 32 写入第一个键和根槽，计算一次 `slot.mapping`。
随后在相同的两个位置写入第二个键和第一次的结果，再计算第二个槽。
最后要返回一段 96 字节的内存，因此只证明两次槽计算的输入正确还不够。
[覆盖证明](Decompiler/High/Flow/Overwrite.lean)核对最终字节数组的长度和每个字节，
包括原本的尾部及扩容时补的零。两个散列和四次临时写入仍各自收费，
第一对写入可以在制品中定位到第一条槽计算。若中间读取了内存，或者第二对写入
未覆盖先前的位置，保留单独的缓冲区更新。

## 为什么一次调用能少一个变量

以下字节码先准备参数，再执行相邻的 `GAS` 和 `CALL`，最后丢弃调用结果。

```sh
.lake/build/bin/decompile 5f5f5f5f5f5f5af15000
```

阅读时能在 `evm.call_into(evm.gas(), …)` 中直接找到 gas 的取值。取值先于其他实参，
它在字节码中的位置和调用本身各有一条来源记录。
[fedMessage](Decompiler/High/Flow/Feed.lean)证明首个实参的执行、事件和异常情况，
[preparedMessage](Decompiler/High/Flow/Message.lean)接着证明消息调用及其返回。
在两条指令间加上 `PUSH0 POP` 会改变剩余 gas，此时保留独立绑定。

## 一条回滚消息如何共用代码

[共享字节前缀的例子](Tests/Fixtures/shared-words.hex)有两个不同的四字节前缀。
同一个前缀可以配合不同的字。比如 `f(17)` 与 `f(50)` 可以使用同一份编码表达式。
[Packing.share](Decompiler/High/Outline/Packing.lean)证明调用只计算实参字节，
外层的 `return` 或 `revert` 仍然决定退出方式。任意四字节值都能匹配这一结构，
仅凭前缀无法断定源代码中抛出了哪种错误。

对存入内存的消息，[ErrorWindow](Decompiler/High/Flow/ErrorWindow.lean)逐次处理写入，
检查选择器、偏移、长度、正文和填充。读取窗口使用真实的起点和长度。
消息内容不同或尾部字节不同的片段需要分别检查。
[Payload](Decompiler/High/Outline/Payload.lean)允许把多次出现的相同计算提取出来，
并保留函数体中的可读字符串。调用处保留第一组收费，后续收费在函数体中。
用 `--artifact` 输出的 `formal.certificate.functions` 可以找回每个声明及其所有调用点。

## 正确性边界

| 要核对的问题 | 可从这里开始 |
|---|---|
| 指令查表和直接读取立即数是否处理了截断与代码末尾 | [`Fetch.decode_eq`](Decompiler/High/Flow/Fetch.lean) 对任意字节数组与地址给出和固定解码器的等式 |
| 提前查看下一条指令能否接受不完整的 PUSH | [`fetchSite_iff`](Decompiler/High/Flow/CheckedDecode.lean) 证明成功读取当且仅当对应的实际指令位置有效 |
| 直接扫描字符串是否改变正式文件的语法 | [`Scanned.parseRaw_eq`](Decompiler/High/Scanned.lean) 对任意字符串证明与固定解析器结果相同，涵盖引号、非法输入及原有上限 |
| 使用不同数量的临时变量与内部调用后，如何保持执行轨迹 | [`Simplify.preserve`](Decompiler/High/Simplify/Sound.lean) 把原程序的执行证书传给新程序 |
| 提取时做过类型检查，导出时还能否复用 | [`Publication.requestUsing_eq` 与 `outputUsing_eq`](Decompiler/High/Publication.lean) 保证两条路径的结果相同，仍核对实际源字节及完整文件回读 |
| 共享跳转能否选中错误的分支 | [`Menu.pick`](Decompiler/High/Flow/Routes.lean) 要求标签与入口一一核对，并从传入的值恢复原始操作数 |
| 指令缓存会不会把 PUSH 的立即数误作别处的常量 | [`InstructionImages.renderAll_eq`](Decompiler/High/InstructionImages.lean) 证明任意源字节、任意指令数组都与逐项生成的 JSON 相等 |
| 终端、批量输出和下载文件对应哪份程序 | [高层接口](Decompiler/High.lean)和[制品接口](Decompiler/High/Artifact.lean)把实际返回对象接入固定契约 |

具体文件可直接用 Lean 内核回读。编译器依据
[`tokenize_eq_stream`](Decompiler/High/Scanned.lean)将字符列表上的递归改写为字符串遍历。
这条等式对所有输入成立。两边保留相同的词法规则、语法和字节上限。

高级语言的保证以成功导出为前提。预算不足时仍保留原有 HIR、诊断和独立的
完整轨迹定理。固定的语言、基础层和验证流程见[正确性边界](SoundnessBase.md)。

## 参数证据与阅读器

分析读取[改写前的计算](Decompiler/High/Layouts.lean)，再经由
[局部值位置](Decompiler/High/Positions.lean)和[函数调用位置](Decompiler/High/CallPositions.lean)
定位到最终文件。一个未使用的掩码可能已经从正文中消失，仍能说明该位置做过截断。
晚于分支才读取的参数保留 `conditional` 标记。对仅在失败路径中使用的已复制数组，
允许保留元素用途，禁止把该路径的内存写入传播到后续执行。

入口、参数用途、字段与签名字典都属于阅读提示。例如，低 160 位也可表示
`uint160`，动态字节串的布局兼容 `bytes` 和 `string`。选择器可碰撞。
改变位置或候选类型会导致制品重放出现差异，执行语义和提示准确度需要分开评估。

可以用下面的例子检查头部字的范围。

```sh
.lake/build/bin/decompile --artifact 5f3560e01c6312345678146011575f80fd5b60043560058110601f575f5ffd5b6020025f5260205ff3
```

这次检查通过时，第一个参数小于 5。乘以 32 可以计算索引，不能据此确定声明宽度。
`upperBound.exclusive` 用十进制字符串保存排他的上界，`below` 给出落在区间内的比较结果。
[`WordGuard.normalize_iff`](Decompiler/High/WordGuard.lean)用语言自身的比较语义证明
边界换算，涵盖两种操作数顺序和四种比较。参数身份、哪条分支会失败、哪条路径可达
仍属于分析结果。对动态类型的头部，这一检查可能约束偏移量。

如果同一原值有两个不同的用途，且没有发现小范围检查、截断或冲突证据，
候选可标记为 `uint256`。其中一处须为无符号运算，另一处须为算术或实际传入的
调用金额。如果另一处是映射键，则要求无符号运算为除法或取模，普通比较不足以推断。
这时 `evidence` 包含 `byUse`，`bits` 为空，两个 `uses` 都能跳转到对应表达式。
把一个字转成非零标记后仍对原字做数值运算时，记录这两种用途。
比较两个控制流方案时，未验证的非零标记必须保留。若另一个方案还找到了
原字的算术用途，可以撤下暂定的布尔提示。已验证的布尔编码和位宽检查都必须保留。
替换控制流前，[结构比较](Decompiler/High/Flow/Compile.lean)检查已有的选择器、
头部、字段、步长和直接用途等证据。发布制品时再追踪分支内的额外用途并定位到两份文本。

多条入边都给出相同取值范围时，分支入口可以保留该范围。任一边不一致就放宽约束。
构造执行证书时仍逐边验证。对于共享解码器，沿着确定的标签和实参跟随代码。
若参数首次出现在共享区域，就把那段区域标为共用正文。后续区域可以补充这些
参数的用途。界面只把位于同一段正文中的头部读取列为该分支的参数。

## 方法来源

- [Wegman 和 Zadeck 的条件常量传播](https://bears.ece.ucsb.edu/class/ece253/papers/wegman91.pdf)与
  [Braun 等人的 SSA 构造](https://jnamaral.github.io/CDOL/papers/BraunCC13.pdf)
  启发了沿可达边保留常量和缩小汇合元组的做法。
- [Shrnkr](https://arxiv.org/pdf/2409.11157)、
  [ReFun](https://2026.splashcon.org/details/oopsla-2026/141/ReFun-Reconstructing-Function-Boundaries-in-EVM-Bytecode)
  和 [Beyond Relooper](https://www.cs.tufts.edu/~nr/pubs/relooper.pdf)
  分别提供了控制上下文选择、内部返回识别与结构化控制流的参考。
- [结构抽象与重复计算识别](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol08261/DagSemProc.08261.7/DagSemProc.08261.7.pdf)、
  [LLVM 的 MachineOutliner](https://llvm.org/doxygen/MachineOutliner_8cpp_source.html)
  和 [Monniaux 与 Six 的形式化公共子表达式消除](https://arxiv.org/pdf/2105.01344)
  提供了候选搜索、收益估算和验证思路。这里的执行证明针对本项目的计费语义。
- [Bhat 等人的 SSA 局部重写证明](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2024.9)
  提供了分离局部等式与上下文保持证明的思路。[LLVM 的死存储消除](https://llvm.org/docs/doxygen/DeadStoreElimination_8cpp_source.html)
  讨论了覆盖范围及中间读取的影响。这里用完整的字节数组等式处理映射键所在的临时内存。
- [Esuer](https://arxiv.org/pdf/2505.14437)讨论了同一基本块在不同跳转上下文中的复用。
  [SigRec](https://arxiv.org/pdf/2305.07067)和
  [EVMpress](https://softsec.kaist.ac.kr/~sangkilc/papers/kim-cbt25.pdf)
  提供了沿定义和使用关系区分参数位置、位宽与有符号用途的参考。
