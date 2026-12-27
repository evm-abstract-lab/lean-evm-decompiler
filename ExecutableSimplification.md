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
只有分支实际引用缓冲区时，函数才把其入口值列为形参。执行只经过选中的一臂，
分支内的价格保留在原来的条件下。[带有嵌套选择的例子](Tests/Fixtures/shared-decisions.hex)
在一个分支中先读取内存，再用读到的字做第二次选择。局部绑定的作用域从右侧
计算完成后开始。元组按位置传递结果，丢弃的结果仍然参与计算。

## 用区间保留有用的掩码

```sh
"$cli" 5f3560ff166101000161ffff165f5260205ff3
"$cli" 5f3560ff166080900361ffff165f5260205ff3
```

两次输入都把第一个字截成一个字节。第一个程序加 256，结果一定在
256 到 511 之间，取低 16 位的掩码可以省掉。第二个程序减 128，结果可能
从零附近回绕到 256 位字的另一端。这里会保留掩码。

[区间传递](Decompiler/High/Flow/Intervals.lean)对加、减、乘和常量左移分别
构造端点证明。若整个数学区间都在第一或第二个周期内，就把它平移到字的范围。
遇到跨界或超出这两个周期的结果，保留原有计算。证明一个测试的结果固定时，
原始比较和跳转的 gas 仍然照付。

## 能否隔着一次写入复用内存中的字

```sh
"$cli" --formal 346040523360605260405160015560805ff3
"$cli" --formal 3460405233605f5260405160015560805ff3
```

第一条命令把调用金额写在区间 `[64,96)`，再把调用者写到 `[96,128)`。
储存到槽 1 的值可以直接取自调用金额。正文仍保留有序写入，返回值覆盖完整
128 字节。第二条命令只把第二次写入向前挪一个字节，两次写入就有了交集，
必须保留实际读取。

[候选扫描](Decompiler/High/Flow/PackedCompile.lean)按指令长度跳过立即数。
它最多向前看 20 条指令，先用地址末字节排除不相等的字面量。
[`Immutable.forward?`](Decompiler/High/Flow/Location.lean)用完整地址和
写入顺序检查遇到的每个窗口。读取仍按当时的高水位付费。若该字随后控制
`JUMP`，只有验证过的完整值才能用作常量目标。

两次读取也可以使用同一个未知基址。下面的两段程序都先读 `p` 处的字，
再把调用金额写入另一个字，最后把两次读取之差作为 `SSTORE` 的值。

```sh
"$cli" 5f3580513482602001528151035f5500
"$cli" 5f3580513482601f01528151035f5500
```

第一段写在 `p + 32`，正文里可直接读到 `evm.sstore(0, 0)`。第二段写在
`p + 31`，可能覆盖原字的最后一个字节。地址计算按 256 位回绕，实际写入
则从算好的地址开始按自然数连续展开。若两个偏移为 `a ≤ b`，证明要求
`a + 32 ≤ b` 和 `b + 32 ≤ a + 2^256` 同时成立。第二个条件排除跨零点的重叠。
遇到未知地址、重叠字节或无法证明的跨度，保留实际读取。

## 在条件分支后还能知道哪些值

```sh
src=60a560205260806040523415610013575f5ffd5b602051604051015f5500
"$cli" "$src"
"$cli" --formal "$src"
```

这里把 165 写入字节 32，把 128 写入字节 64。调用金额非零时回滚。
另一条路径先读取两个字再相加。高级程序可以写成 `evm.sstore(0, 293)`。
正式文件仍有两次 `memory(3, …, 32, 0)` 读取计费。任何一次付不起费用，
后面的存储写入就不会发生。

[内存与局部变量](Decompiler/High/Track/Facts.lean)最多保留每个字节快照中
八个有证据的完整字。更新一个完整字时，优先保留与写入不相交的字，
剩余位置可用于保留部分相交的旧字更新后的值。分析从空集合开始，
不假定某种编译器的空闲指针初值。
同名局部变量重新绑定时先替换旧的证据。分析按写入顺序更新已知字，
逻辑宽度为四字节的打包字段也按完整的 32 字节写入检查。
有证据的短常量可以进入内存计费参数，实际费用仍取决于访问发生时的内存高水位。

[条件与退出](Decompiler/High/Track/Control.lean)区分继续执行的分支和已经退出的分支。
只有每条继续执行的路径都能建立同一个内存事实时，后面的语句才能使用这个事实。
例如，失败分支写入一个不同的值再回滚时，成功分支上的原值仍然有效。
如果写入后两条路径汇合，就不能据此把旧值传播到汇合点。
[原生操作](Decompiler/High/Track/Native.lean)保留环境读取、存储观察和异常。
遇到未支持的操作或遍历预算用尽，[遍历器](Decompiler/High/Track/Compile.lean)
保留原来的后续表达式。[模拟证明](Decompiler/High/Track/Run.lean)将变换后的程序
接回原有执行证书，也覆盖以无限循环结束的后续代码。

如果常量传播把数组的目标指针换成了 `160`，布局分析仍要知道这一地址来自
哪次分配。[来源索引](Decompiler/High/Artifact.lean)从特化前的表达式读取指针关系，
在特化后的实际文档中解析对应位置。这样读同一处的字仍可提供元素类型证据，
而起点错开一字节的读取不能提供该证据。两套文本和执行证书都指向最终程序。

## 相交的写入还能保留什么

```sh
src=6080604052341561000e575f5ffd5b611234605f536040515f5500
"$cli" "$src"
"$cli" --formal "$src"
```

字节 64 到 95 原来表示整数 128。调用金额为零时，程序把 `0x1234` 的最低字节
写到 95。再次读取 64 处的字，结果是 `0x34`，也就是 52。阅读版会出现
`evm.sstore(0, 52)`，正式版仍能找到 `memory(3, 95, 1, 0)` 和读取的计费。
把写入的值从 `611234` 换为 `33`，写入字节来自调用者，读取就要保留。

[局部覆盖](Decompiler/High/Track/Window.lean)先把已知字恢复成 32 个大端字节。
[还原定理](Decompiler/Proof/DecodedWord.lean)也适用于原始读取补过零的情况。
每次只计算实际覆盖的交集，临时窗口最多 32 字节。写入值未知时，只清除相交的事实。
若连目的地址都无法确定，就放弃这次写入之后无法证明的事实。

```sh
src=608060405260816060523415610013575f5ffd5b6060602060405e6040515f5560605160015500
"$cli" --formal "$src"
```

这里从 `[32,128)` 复制到 `[64,160)`。原来的源字 64 也在目标区间内。
[复制规则](Decompiler/High/Track/Copy.lean)用写入前的快照同时计算全部目的字。
原 32 处的值未知，复制后 64 处仍需读取。原 64 处的值为 128，
复制后 96 处就是 128。第一条存储操作正常完成时不会改写内存，
因此第二条可以使用 `evm.sstore(1, 128)`。写操作本身、静态调用失败、
耗尽 gas、冷账户费用和实际事件都保留。读取剩余 gas 时也保留原来的观察点。

## 跨两个字读取

```sh
"$cli" 60016040525f6060523415610012575f5ffd5b6041515f5500
"$cli" --formal 60016040525f6060523415610012575f5ffd5b6028605f605e5e6040515f5500
```

第一段先在 64 写入 1，在 96 写入 0。通过调用金额检查后，从 65 开始读
32 字节，原来的最低字节 1 左移了八位，结果为 256。第二段从 95 开始复制
40 字节到 94，再读 64 处的字。只有被复制的前两个字节落进读取窗口，
所以结果同样为 256。删去对 96 的已知写入，[读取规则](Decompiler/High/Track/Copy.lean)
会保留运行时读取。遇到零长度复制时，任何目标地址都不修改原值。
源地址或长度未知时，[范围检查](Decompiler/High/Track/Values.lean)仍可保留
能够证明不相交的字。所有情况都保留复制指令本身的计费。

## 怎样识别对齐和指针差

```sh
"$cli" 5f35601f90015f50601f1990165f5260205ff3
"$cli" 5f35603f015f50601f19165f5260205ff3
"$cli" 5f358060043501600a565b035f5500
```

前两条分别得到 `abi.ceil32(evm.calldataload(0))` 和
`abi.dynamic_size(evm.calldataload(0))`。后一种还包含编码长度所占的一个字。
[对齐等式](Decompiler/High/Simplify/Alignment.lean)允许加法、位与两侧交换，
并覆盖输入接近最大字值时的溢出。掩码或加数不符时保留原来的运算。

第三条在相加和相减之间有一次直接的 `JUMP`。
[检查过的短路径](Decompiler/High/Flow/PackedCompile.lean)验证目标、实际指令、
操作数身份和外层区域边界，因而可以从 `(a + b) - b` 得到 `a`。
跳转与目标处的 `JUMPDEST` 在证书和费用序列中仍各占一个位置。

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

存储操作可以位于两组临时写入之间。例如下列程序先读一层映射，再把
读到的结果用作下一层的根槽。

```sh
"$cli" 60243560043560076020525f5260405f20546020525f5260405f20545f5260605ff3
```

[跨存储操作的证明](Decompiler/High/Flow/PackedEffects.lean)分别检查
`SLOAD`、`SSTORE`、`TLOAD` 和 `TSTORE` 的状态更新、费用、事件与异常。
延迟合并内存字节时，存储操作依旧按原顺序执行。即使两次访问同一个槽，
也不会把第二次读取替换成第一次读取的值。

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

## 纯计算函数需要哪些实参

```sh
"$cli" --stdin < Tests/Fixtures/shared-scalars.hex
"$cli" --formal --stdin < Tests/Fixtures/shared-scalars.hex
```

这段程序有 12 个调用点。每次从一个字计算出四个中间结果。
[实参选择](Decompiler/High/Outline/Inputs.lean)先尝试只传入用到的字。
检查成功时，声明为 `fn f0(x0: uint256) -> (uint256*4)`，
第一个调用是 `f0(x0)`。看正式文件时，能在第一个实参上看到该次调用的费用。
[调用证明](Decompiler/High/Outline/Invoke.lean)保证实参按原顺序读取。
如果函数依赖传入的内存，仍需要 `bytes` 实参。返回字节图像时还要检查
[对应的版本](Decompiler/High/Outline/Outputs.lean)确实可用。

两个名字可以一次返回。两项纯计算都要被后文使用时，只需要一个元组绑定。
[候选搜索](Decompiler/High/Outline/Search.lean)先考虑较长片段，再检查短片段。
如果第二项在紧邻位置就能展开，或者新调用会阻止前一项展开，收益估计会扣掉这一行。
选择谁来共享只影响生成的程序大小。[调用点检查](Decompiler/High/Outline/Rewrite.lean)
仍会为每一次调用重建实际参数、结果、费用和函数体，核实所有存活变量。

短元组还可以直接消费最后一次局部读取。例如，某个字仅用于当前作用域的返回元组，
中间只有固定费用时，[元组规则](Decompiler/High/Simplify/Tuple.lean)检查它没有
跨越写入，局部名字仍在作用域中，且新旧求值结果相同。
[费用证明](Decompiler/High/Simplify/Prices.lean)分别处理付得起和付不起的情况。
遇到依赖局部值的费用、重复使用、长寄存器段或过宽的元组，保留原绑定。

## 哪个条件会触发回滚

```text
unless (x13 >= x14) {
  revert f7(buffer)
};
```

若下一条语句会直接丢弃这段条件语句的结果，且失败分支已经使用错误载荷函数，
则可以在[可执行表达式](Decompiler/High/Simplify/Rewrite.lean)中写成一行。

```text
((x13 >= x14) || revert f7(buffer));
```

`||` 左边为假才回滚。`&&` 左边为真才回滚。完整文件中的右侧费用也只在进入
该分支时支付。原来的成功分支返回 unit，短路表达式会产生布尔值。
[栈关系](Decompiler/High/Simplify/Stack.lean)要求外层恰好是丢弃这个值的序列。
[求值证明](Decompiler/High/Simplify/Deliver.lean)使两台机器恢复到同一后续状态，
并保留条件失败或控制转移的可能。若结果要传给其他表达式，就不采用此变换。
[来源索引](Decompiler/High/CallPositions.lean)只补回省略的空分支位置，
条件、价格和失败调用仍定位到最终两份文本中的真实范围。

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

[重复转发调用结果的样例](Tests/Fixtures/shared-replies.hex)把同一个切片
用于正常返回和回滚。可以用下面的命令查看调用方及函数体。

```sh
"$cli" --formal --file Tests/Fixtures/shared-replies.hex
```

例如 `revert f0(evm.returndatasize(), evm.returndata())`。每个调用点重新读取
当前子调用的结果。纯函数中的 `slice(x1, 0, x0)` 使用 256 位长度，
不假定任意字节数组的自然数长度能装进这个字。相同的费用序列可以共用函数，
不同价格的压栈各有对应声明。[转发证明](Decompiler/High/Outline/Forwarded.lean)
检查严格复制边界、每次付费失败的退出状态以及调用者拿到的实际字节。
执行 `return` 或 `revert` 的仍是各自的调用方。

## 正确性边界

| 要核对的问题 | 可从这里开始 |
|---|---|
| 指令查表和直接读取立即数是否处理了截断与代码末尾 | [`Fetch.decode_eq`](Decompiler/High/Flow/Fetch.lean) 对任意字节数组与地址给出和固定解码器的等式 |
| 提前查看下一条指令能否接受不完整的 PUSH | [`fetchSite_iff`](Decompiler/High/Flow/CheckedDecode.lean) 证明成功读取当且仅当对应的实际指令位置有效 |
| 能否省去文本客户无需使用的中间位置表 | [`Emission.texts_eq` 和 `projections_eq`](Decompiler/High/Emission.lean) 对任意文档证明文本和完整位置投影与固定语言一致 |
| 直接扫描字符串是否改变正式文件的语法 | [`Scanned.parseRaw_eq`](Decompiler/High/Scanned.lean) 对任意字符串证明与固定解析器结果相同，涵盖引号、非法输入及原有上限 |
| 使用不同数量的临时变量与内部调用后，如何保持执行轨迹 | [`Simplify.preserve`](Decompiler/High/Simplify/Sound.lean) 把原程序的执行证书传给新程序 |
| 提取时做过类型检查，导出时还能否复用 | [`Publication.requestUsing_eq` 与 `outputUsing_eq`](Decompiler/High/Publication.lean) 保证两条路径的结果相同，仍核对实际源字节及完整文件回读 |
| 共享跳转能否选中错误的分支 | [`Menu.pick`](Decompiler/High/Flow/Routes.lean) 要求标签与入口一一核对，并从传入的值恢复原始操作数 |
| 指令缓存会不会把 PUSH 的立即数误作别处的常量 | [`InstructionImages.renderAll_eq`](Decompiler/High/InstructionImages.lean) 证明任意源字节、任意指令数组都与逐项生成的 JSON 相等 |
| 终端、批量输出和下载文件对应哪份程序 | [高层接口](Decompiler/High.lean)和[制品接口](Decompiler/High/Artifact.lean)把实际返回对象接入固定契约 |

命令行的纯文本请求可以边遍历边产生字符串。需要位置的制品请求仍生成两套
字节区间及内联位置。两条路径均按固定语法检查整份文档并验证类型。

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

复用内存游标会改变数组复制的相对位置。假设新游标是 `x + 32`，元素从
新游标后 32 字节开始，实际位置就是 `x + 64`。分析因此保留指针身份、数据
起点相对该指针的位移、原参数和元素步长。相同指针上的其他位移不能共用索引证据。
例如在 `(33 + x) - 1` 写入调用者地址，会覆盖 `32 + x` 的第一个元素。
随后对读取值取低 160 位，无法说明原数组元素是地址。未解析的写入位置也可能
与读取重合。原来的头部、长度和复制记录仍在，元素类型退回 `unknown[]`。

[复制来源](Decompiler/High/Layouts/Copies.lean)从程序实际写入的游标初值出发，
跟踪长度字和连续分配的字节范围。分支合流只保留入口和两个出口都一致的复制。
循环内若写入地址依赖变化的下标，就不能仅凭首次迭代的地址保留旧值。
对 `CALL` 一类操作，还要考虑返回数据写入的窗口。零宽输出不修改缓冲区。

两种入口策略给出的元素提示可能不同。

- 在 `evm64` 下，`paid_copy_size` 从已到达且成功继续的 `CALLDATACOPY`
  以及入口限制，推出实际复制的字节数小于 2⁴²。长度乘以步长时允许回绕，
  因此不会据此推断原始长度字是 64 位整数。分析还需要在复制位置匹配目的地址、
  长度和内存收费。使用这一证据的提示带有 `paidCopy`。
- `unrestricted` 不使用上述上界。若仅在若干长度都小于 2⁶⁴ 的条件下才能
  区分复制范围，`ifLengthsFit64` 单列依赖的参数编号和候选类型。
  主类型仍为 `unknown[]`。若另有写入可能重叠，附加条件也不能解决这一歧义。

这些结论区分复制范围，不能证明每次动态索引都在数组内。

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

推断数字类型需要同一个未截断头部字的两个不同位置。有小范围约束、
编码检查或相互冲突的证据时，使用证据不能覆盖已有结论。
下表列出可能产生 `byUse` 标记的组合。每个候选的 `bits` 仍为空。

| 第一处用途 | 第二处用途 | 候选 |
|---|---|---|
| 无符号运算 | 算术、调用金额或写入存储的值 | `uint256` |
| 无符号除法或取模 | 映射键或单独的零值比较 | `uint256` |
| `ADDMOD` 或 `MULMOD` | 算术 | `uint256` |
| 调用金额 | 算术或单独的零值比较 | `uint256` |
| 有符号的正负判断 | 单独的零值比较，且无其他冲突用途 | `int256` |

例如下面的程序在通过非零检查后，判断第一个字按有符号解释时是否为负。
将第二次比较中的零改为其他常量，就失去了这条正负判断证据。

```sh
"$cli" --artifact 5f3560e01c6312345678146011575f80fd5b60043580601c575f5ffd5b5f135f5260205ff3
```

把一个字转成非零标记后仍对原字做数值运算时，记录这两种用途。
比较两个控制流方案时，未验证的非零标记必须保留。若另一个方案还找到了
原字的算术用途，可以撤下暂定的布尔提示。已验证的布尔编码和位宽检查都必须保留。
替换控制流前，[结构比较](Decompiler/High/Flow/Compile.lean)检查已有的选择器、
头部、字段、步长和直接用途等证据。发布制品时再追踪分支内的额外用途并定位到两份文本。

多条入边都给出相同取值范围时，分支入口可以保留该范围。任一边不一致就放宽约束。
构造执行证书时仍逐边验证。对于共享解码器，沿着确定的标签和实参跟随代码。
若参数首次出现在共享区域，就把那段区域标为共用正文。后续区域可以补充这些
参数的用途。界面只把位于同一段正文中的头部读取列为该分支的参数。

## 有符号运算怎样减少重复分支

对于两个非负的有符号整数，若已知 `a ∈ [loA, hiA)`、`b ∈ [loB, hiB)`
且 `loB > 0`，`SDIV` 就可以在该范围内按自然数除法推导结果。
最小值至少是 `loA / (hiB - 1)`，最大值至多是 `(hiA - 1) / loB`。
[区间证明](Decompiler/High/Flow/Bounds.lean)使用右开区间，
[符号分支](Decompiler/High/Flow/SignedBranch.lean)另外检查取负时的最小有符号数。
这些条件不足时，分析保留普通运算。即使推断出了更窄的范围，
程序中的除法和对应价格也都保留。

[控制上下文](Decompiler/High/Flow/ControlContext.lean)用这些线索识别经过
内部函数的取负和倒数计算。调用标签、跳转位置和栈高变化影响尝试哪些连接点。
真正选中的路径仍需检查进入、返回和转移的全部操作数。
[共享区域](Decompiler/High/Flow/Demand.lean)使用与真实栈长度逐项相等的高度表，
先判断预算，再为选中的入口分配参数。

## 多个调用点能否共享一个内部返回

同一个内部函数可能在相同的栈高度下接收多组返回地址。设有两组保存的标签
`(a, b)` 和 `(c, d)`。分别取每个栈槽可能的值会额外产生 `(a, d)` 和 `(c, b)`。
这些组合可能使后续的转移失去精度。

常规策略无法闭合且上下文图达到边界时，[返回地址分析](Decompiler/High/Flow/ReturnPlan.lean)
还可以尝试保留标签向量。只有在其余位置一致的前提下，才会把一个未继续传递的
位置合并为多个标签的选择。分析只生成提议。它有独立的工作上限，
不会改变原有路径的搜索预算。难例多一次尝试会增加耗时，也可能仍然失败。

[分派代码](Decompiler/High/Flow/SharedReturns.lean)按每个入口的约束重新构造区域。
共享同一个标签时，地址、栈高度、寄存器填充、实际表达式和来源树都要对应。
[跳转证明](Decompiler/High/Flow/ReturnCases.lean)要求实际值一定在覆盖的集合里，
每个可选标签都有合法目标和经过检查的传参。判断所有其他标签都失败以后，
剩下的唯一目标可以直接使用。原来的 `JUMP` 仍收取 8 单位 gas。
若无法证明覆盖，就不能借此省略坏跳转的行为。

[原生回归](Tests/formal_artifact.py)中的 `check_shared_returns` 构造八层双分支调用，
检查每个转交标签的两套字节位置。把一次跳转价格改成 7，应当被复核器拒绝。

用途索引也须保留各个调用点的常量。例如两个调用者都把值传入 `x1`，却分别让
`x2` 保存返回地址 35 和 38。若只有地址 38 的分支将 `x1` 乘以 7，就不能把
这次乘法归到地址 35 对应的输入上。[布局分析](Decompiler/High/Layouts.lean)
以整组保留的实参和标签区分调用上下文。`link_slot` 证明原字和常量在传递后
仍对应各自的寄存器。`return_test` 核对固定语言的等值比较。
[双调用方示例](Tests/layout_hints.py)只交换两个返回地址，同时检查误报和漏报。

## 间接跳转从内存读到了什么

假设连续九个字记录不同跳转目标，加载地址是
`128 + 32 * (evm.calldataload(32) % 9)`。仅知道有九个下标还不够。
[表项读取](Decompiler/High/Flow/MemoryTable.lean)从生成地址的运算恢复可能的位移，
为每个位移检查实际内存写入、完整的 32 字节读取和合法跳转位置。基址可以由
运行时决定。越过已初始化区间的第十种下标、相邻字重叠或中途改写一个字节，
都可能让这条恢复路径失败。

跨基本块时，[候选搜索](Decompiler/High/Flow/FramePlan.lean)提出入口要保留的字。
[区域构造](Decompiler/High/Flow/FrameCompile.lean)要求每条入边独立交付这些事实。
[字读取证明](Decompiler/High/Flow/FrameWords.lean)连接物化缓冲区和读出的值。
父调用返回时，[调用规则](Decompiler/High/Flow/FrameCall.lean)核对输出窗口。
例如返回地址占据 `[128,160)` 时，从 160 开始的输出不会碰到它，从 159 开始
的非空输出则有重叠风险。零宽输出不需要限制地址。

[间接分派](Decompiler/High/Flow/Indirect.lean)只有在证明所有可能值都已有合法目标时，
才省去末项比较和不可达的失败路径。跳转仍按原位置收费。
`check_memory_labels` 使用带有额外物理目标的程序，覆盖动态基址、
两种初始化顺序、跨循环读取、子调用输出窗口和失败诊断。

## 从内存取回返回地址再跳转

```sh
src=61000f60805261000a565b608051565b607060005260206000f3
"$cli" "$src"
"$cli" --formal "$src"
```

程序把返回地址 15 写在 128 处，跳到 10，再读回这个地址并跳转。
正文可以只留下 `return pack_bytes<uint256>(112)`。完整文本中，
`memory(3, 128, 32, 0)` 在写入和读取处各出现一次，两次跳转也各收取 8 gas。
第一次写入从零扩展到五个活跃字，费用为 18。若剩余 gas 不够，
这次写入与扩展都不生效。成功支付后，后面的读取只需付 3。

[常量路径](Decompiler/High/Dispatcher.lean)在同一次分析中提供指令记录和证书。
对于读取后有跳转的路径，[内存表达式构造器](Decompiler/High/Flow/ImmutableCompile.lean)
从空栈开始，重新检查每一条指令、跳转和内存读取。条件为零时，
`JUMPI` 走下一条指令，无须验证没有采用的地址。一次最多尝试 128 条指令。
若需要显式缓冲区，还可尝试一般结构化路径。
[选择规则](Decompiler/High.lean)在替换前检查正式投影能否发布，
拒绝时仍可使用原先的完整程序。

固定契约检查可观察执行，包括每次费用不足时的退出和剩余 gas。
独立比较活跃内存字数是额外的回归检查。不能由它推出所有局部内存的逐字节相等。
其余闭合常量程序仍可以把扩展代价计入固定费用，省去执行中不再需要的内存。

## 怎样理解参数类型提示

```sh
python3 -B Tests/layout_hints.py
```

[布局分析](Decompiler/High/Layouts.lean)可以识别原字逻辑右移若干整字节后
与零比较的检查。只有失败方向确实中止且另一方向没有同时中止，才把它作为
高位补零的检查证据。宽度为 160 位时，地址和同宽整数仍有相同的编码。
若多个字段被分别取出计算，单独一个低位掩码不足以断定整个参数的位宽。

乘法和上界比较出现在同一个分支作用域内时，检查原字、乘数和限值是否一致。
对大于 1 的乘数 `k`，当且仅当 `x < floor((2^256 - 1) / k) + 1`，
无界乘积 `x * k` 可以放入无符号 256 位整数。运算关系可以证明，
而相符的两个使用点只能作为源类型提示。参数还可能被打包后原样传递，
或只在某个符号分支内按无符号数处理。出现矛盾时保留用途和未知类型。
按字节复制的动态数据仍然同时兼容 `bytes` 和 `string`。

## 怎样减少重复检查

- [值传播](Decompiler/Memory/ValueFlow.lean)在验证阶段从独立的空表开始。
  两个执行点的栈前缀相同且满足分段条件时，使用已经证明与完整验证一致的检查。
  不满足条件时，逐个检查完整入口。完整状态的数量和原有工作预算仍然有效。
- [快照查询](Decompiler/Reading/SnapshotControl.lean)把结果绑定到当前图的后继函数。
  缓存键包括生产点、使用点、按原顺序保留的依赖和预算。至多准备 4,096 个惰性答案。
  [实际读取](Decompiler/Projection.lean)命中后使用同一问题的答案，未命中时执行原检查。
- [坐标生成](Decompiler/High/Coordinates.lean)一次遍历生成两份文本和位置。
  内联值可能显示在更晚的使用点，阅读版的临时偏移需要单独保存。
  [序列化](Decompiler/High/Records.lean)为重复出现的固定字段记录直接构造结果树。
  每个构造函数都对任意字段值证明与 Lean 标准库的 `Json.mkObj` 相等。

## 为什么阅读投影会反复计算

`--reading` 和 `--source-order` 都需要把临时量的使用次数、读取位置、块参数和
字节来源一起算到稳定。它们和默认的可执行高级程序是不同的命令入口。
一条跳转若不知道下一站，会用到显式操作数和若干入口栈槽。遍历先后可能让
同一组入口栈槽在下一轮反过来出现。直接比较两个列表，就会误以为需要再计算一次。

[隐式栈深度](Decompiler/Reading/ImplicitDepths.lean)只对这些隐式栈槽排序，
不改变表达式的实际参数顺序。证明涵盖重数、任意排列和过滤已消费的前缀。
[开放片段回归](Regression/CooperativeReading.lean)从 `SWAP1` 一直检查到 `SWAP16`
接 `JUMP`。这是带入口参数的基本块。整个程序若从空栈直接执行 `SWAP12`，
仍然会遇到栈下溢。

另一个循环来自变量展开。某个纯计算只有一个使用点时会被展开，
而更新字节来源后，又可能需要它的独立定义。
[保留记录](Decompiler/Reading/PinHistory.lean)为同一个程序位置第二次出现的
多用需求保留名字。一次观察不会直接触发永久保留。在同一轮求解中，已经保留的
位置只会增多。[投影器](Decompiler/Projection.lean)会重建实际依赖、检查闭包，
并在下次准备视图时比较保留的定义。若其他关系仍不稳定，原有的预算和回退仍然生效。
这些性质不推出所有输入都能收敛到高级表示。

每轮都要重算活跃性、别名、内联和栈需求。不会变化的源行、槽位请求和
共享返回点可以一次收集。若尾部查询的来源、预算、位置或所需边界不同，
本轮重新计算。上一轮的失败结果不会直接作为成功证据。
[投影证明](Decompiler/Reading/ProjectionFacts.lean)把这些查询、候选顺序和
槽位插入与原始计算逐项对照。可用下列命令单独复核。

```sh
lake build Decompiler.Reading.ProjectionFacts
lake env leanchecker --fresh Decompiler.Reading.ProjectionFacts
```

## 如何复核旧版导出

`verify-text` 比较本次生成的完整文本，`verify-exact` 还会逐字节比较完整制品。
优化会改变合法表达式、费用标注的位置和来源映射。核对存档时使用生成它的提交
和相同入口配置。若需要最新版结果，请从原始运行时代码重新导出，并再次复核。

## 如何读基准结果

[计时与样本清单](benchmarks/verified-simplification-4ec248b.json)固定了
`e7471f0` 和 `4ec248b` 两份提交。九组共 7,936 份独立运行时代码，
其中 7,875 份在两版中都生成了证书。计时和正文大小按这个交集计算。
两个 1,024 份的确认组分别排除了此前所有样本。
进程启动成本在很短的输入上占比很高。复测时应分别报告逐份执行和批量执行。
这份记录早于本文中的跨分支常量传播、相对地址和纯字实参改动。

[后续实测](benchmarks/verified-simplification-c0c05ed.json)固定到 `c0c05ed` 和阅读器
`ff54063`。它加入了另一个 2,048 份的确认组，保留此前所有样本的排除清单摘要。
这个版本已有跨分支的常量传播，尚未加入本文的局部相交写入、短路条件和快照缓存。

## 方法来源

- [Cousot 与 Cousot 的不动点框架](https://www.di.ens.fr/~cousot/COUSOTpapers/POPL77.shtml)
  和 [MLIR 的规范化说明](https://mlir.llvm.org/docs/Canonicalization/)
  提供了区分信息增长与重写振荡的思路。这里的排序和保留规则分别有自己的证明。

- [LLVM 2026 别名分析教程](https://www.llvm.org/devmtg/2026-04/slides/tutorial/tutorial_popov.pdf#page=67)
  讨论了基址、偏移差和访问宽度的关系。[CompCert 的抽象内存域](https://compcert.org/doc/html/compcert.backend.ValueDomain.html)
  展示了如何把写入后的抽象信息与真实内存读取联系起来。这里另行证明 EVM
  字地址回绕、写入后读取、分支退出和各个计费位置的语义。
- [迭代数据流分析](https://www.cs.cornell.edu/courses/cs4120/2022sp/notes/iterative/)和
  [确定性不动点计算](https://thakur.cs.ucdavis.edu/assets/pubs/POPL2020.pdf)
  讨论了处理顺序与重复工作。本实现使用两个有界队列，优先重新计算输入信息
  已变化的入口。两个队列共用待处理标记，最终逐边复查。队列清空本身没有语义保证。
- [Wegman 和 Zadeck 的条件常量传播](https://bears.ece.ucsb.edu/class/ece253/papers/wegman91.pdf)与
  [Braun 等人的 SSA 构造](https://jnamaral.github.io/CDOL/papers/BraunCC13.pdf)
  启发了沿可达边保留常量和缩小汇合元组的做法。
- [SJA 的跳转表恢复](https://2024.issta.org/details/issta-2024-papers/44/Scalable-Sound-and-Accurate-Jump-Table-Analysis)
  分别分析代码指针的形成方式和下标范围。这里将位移候选逐一接回 EVM 的实际写入。
  [CompCert 的寄存器分配验证](https://compcert.org/doc/html/compcert.backend.Allocation.html)
  展示了先提出候选、再独立验证的分工。
- [LLVM MemorySSA](https://llvm.org/docs/MemorySSA.html)区分修改内存、读取内存
  和可能到达的多条定义。这里在合流时只继续使用所有相关路径都保留的复制事实。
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
