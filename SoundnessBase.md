# 固定语言、契约与实现验收

## 语言、模型与实现的职责

| 仓库 | 职责 |
| --- | --- |
| [evm-semantics](https://github.com/evm-abstract-lab/evm-semantics) | 外部 EVM 参考模型的组织内 fork，保留上游来源和已验证提交 |
| [lean-evm-ir](https://github.com/evm-abstract-lab/lean-evm-ir) | 既有高级 IR 的语法、结构化区域、入口及参考执行语义 |
| [lean-evm-lang](https://github.com/evm-abstract-lab/lean-evm-lang) | 正式文本的独立语法、执行语义、解析、打印及往返证明 |
| [lean-evm-decompiler-base](https://github.com/evm-abstract-lab/lean-evm-decompiler-base) | EVM 适配、完整状态观察、正确性契约和独立验收 |
| 本仓库 | 抽象解释、结构恢复、优化、优化执行器及这些实现的证明 |

没有引入新的 Core IR。语言包使用既有 `IR.Body`、`Region` 和参考 `IR.Runtime`。
`Runtime` 执行真实可编辑的 IR 操作；源字节码用于 `CODECOPY`、`CODESIZE`、合法跳转位置
等 EVM 功能，不替代 IR 的可执行内容。

普通算法修改不得自动升级已批准的语言、base、Lean 工具链、参考模型或验收政策。
语义依赖的精确版本共同决定正确性的含义；只冻结顶层定理文字并不足够。

## 实际输出与实现元数据

公共 `Decompiler.decompile` 的签名保留，返回实现的 `Decompiler.Program`。
它通过命名父字段 `toHIR` 直接包含语言包的 `Decompiler.HIR.Program`：

```lean
structure Program extends toHIR : HIR.Program where
  memoryMode : IR.MemoryMode := .concrete
  memoryHints : Std.HashMap Nat IR.MemoryHint := {}
  memoryReport : Option MemoryValue.Report := none
  valueFlow : IR.DefUse := {}
  memoryRanges : Option MemoryRangeFlow.Plan := none
  memoryRangeReport : Option MemoryRangeFlow.Report := none
```

`.toHIR` 是实际存储的语义产物，不是再次运行一个旁路反编译器。
其字段仍是原来的 `executable`、`layout`、`sourceSSA` 和 `layoutRecovered`。
内存计划、值流计划、证明证书、抽象域、工作队列、预算、报告和优化 `Activation` 执行器属于本仓库。
改进这些实现时不必修改语言的参考含义。

`Pass.simplifyValues` 只更新实现层的 `valueFlow`，不修改 `.toHIR`。
`IR.Optimized.Values`、块调度和 `IR.Optimized.Runtime` 也属于实现层，
使用同一个固定 `IR.Body`，没有定义另一套指令语言。值计划在调用者暂停时保存，
进入子代码时使用空计划，返回时恢复调用者自己的计划。

`Pass.propagateMemoryRanges` 只更新阅读所需的范围与来源计划。默认执行管线不运行它，
`prepareReading` 在阅读视图需要时调用同一分析。它不修改实际 `.toHIR`、
执行内存证书或值流计划，`prepare` 的结果也保持不变。
范围原语的算术证明及 `MemoryRangeFlow.Plan.entry/closed` 的抽象固定点闭合证明，
不等同于整项分析到 EVM 的具体化证明。后者和旧阅读视图的整体语义证明仍未完成，
不能把新阅读分析的捕获值替换称为原有已验证执行优化的扩展。
回归同时检查实际捕获值的使用、原有字节表达式不退化、别名反例、显式内存效果和实际逐检查点执行。

CLI、批量 worker 和独立阅读器继续使用同一个公共 `decompile`。字段继承保留现有恢复、显示
及调用内存窗口功能。显示文本和原生编译产物的忠实性仍不由下面的逻辑函数定理自动保证。

## 固定契约

base 中的 `DecompilerBase.Correct compile` 要求：

```lean
∀ source,
  Decompiler.HIR.SoundFor Decompiler.fullTrace source (compile source)
```

它量化任意 `ByteArray`，没有额外字节码合法性前提。`HIR.SoundFor` 保留三个义务：

1. 准入成功并绑定同一个源字节码。
2. 所有约定入口下的全部有限完整状态轨迹双向等价。
3. 可达正常帧内转移满足原有 CFG 后继覆盖要求。

范围仍是固定 Osaka 执行帧模型，不扩展到交易封装、手续费结算或整块验证。
观察没有改为仅比较最终返回值，调用、异常、PC、gas、内存等仍按原模型保留。

## 迁移证明与实际执行器

本次从上游 `80c9adde9302d768e3d2cb47caa1c344a5362c1b` 的既有实现出发，
保留 PR #15 的调用窗口功能。将最初完整搬入 base 的分析器和优化运行时移回实现，
固定的语言模块则通过 `EvmIR.*` 导入；`Word` 中的抽象域和 `Failure.ranks` 的发现算法
也回到本仓库。EVM fork 使用同一个模型提交
`2f8714d6ba960a3de67720019b54513f5bc1a2e3`，没有同时升级模型。

[`Proof/LanguageBoundary.lean`](Decompiler/Proof/LanguageBoundary.lean) 证明：

```lean
SoundFor observe source p ↔ HIR.SoundFor observe source p.toHIR
```

这个等价关系覆盖任意程序和任意原观察函数，包含来源绑定、双向轨迹和 CFG 义务。
内存表示先逐步擦除到实现的优化运行时；优化运行时再通过状态关系对应固定参考运行时。
这个关系同时保存完整 EVM 观察、当前实际指令体和所有暂停调用者的指令体，
允许寄存器物化和调度不同。双向逐步对应导出轨迹等价及可达状态对应，
没有使用忽略中间步骤或仅比较终值的观察。

值流计划可以任意变化，实际优化操作仍必须满足上述关系。
[`Proof/ValueFlow.lean`](Decompiler/Proof/ValueFlow.lean) 通过固定 HIR 未改变和语言边界等价证明
计划变换保持原契约；该结论不声称任意分析计划产生的阅读文本都正确。

[`Contract.lean`](Decompiler/Contract.lean) 导出三类义务：

- `decompile_correct`：实际 `decompile` 输出中的 `.toHIR` 满足固定契约。
- `decompile_admitted`：实际优化执行入口 `prepare` 成功，且其机器绑定原字节码。
- `decompile_execution_correct`：实际 `Activation.step`、`Activation.done`、
  `Activation.observe` 从实际输出启动后，满足 base 自己定义的执行轨迹关系，
  与该输出的固定语言参考语义等价。

最后一个义务不单独信任实现自己的 `Allows` 定义。验收文件绑定上述实际函数常量，
并检查初始观察及每个有限轨迹前缀。`certifiedDecompiler` 封装的是这个同一输出 HIR 的
正确性证明；实际优化执行器另受上述强制验收目标约束。

## 正式输出的额外契约

[生产入口](Decompiler/High.lean) 的 `generate_correct` 将实际 HIR 与高级文档同时绑定到源字节码。HIR 的完整轨迹要求对任意输入成立。高级程序只在成功时发布，`DecompilerBase.Structured.FinalTextCorrect` 要求对同一个字符串完整解析、通过静态检查、规范重印，并对所有调用环境和初始 Gas 证明事件与进展等价。完整内部状态仍由 HIR 提供。

`high_command_correct` 约束默认正文和完整文件两种投影。[产物定理](Decompiler/High/Artifact.lean) `artifact_correct` 同时约束 Lean JSON 值中的源、认证状态、两种文本和失败诊断。独立验收对三项高级语言目标及三项 HIR 和执行器目标检查精确命题与传递公理。

计算表达式经 [纯计算证明](Decompiler/High/Pure.lean) 与源程序的确定结果相连。[输入长度判断](Decompiler/High/Dispatcher.lean) 必须证明所有可选后继才能构成完整文档。[分派证明](Decompiler/High/Selector.lean) 在普通执行入口将字节码执行关联到实际选择器比较、可达目标、剩余资源或异常退出。预编译合约入口由完整证书单独处理。局部定理不会使未验证的后继获得认证。

高层位置和 HIR、指令、字节之间的导航可由原生程序重新生成。辅助映射、最小依赖集、网页渲染、文件系统读写和原生序列化不在上述六个目标内。

## 验证与发布

修改实现或证明后运行：

```sh
lake build
lake test
```

普通构建继续审计公理依赖，并覆盖新的语言迁移、准入和实际执行证明。
允许的公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。
浏览器回归由独立的 [lean-evm-decompiler-web](https://github.com/evm-abstract-lab/lean-evm-decompiler-web) 运行。
精度、可读性和性能仍需单独评估。

正式接受候选版本时，维护者独立选择已批准的 base 提交。该 base 固定 HIR 和 EVM
依赖版本，其验证器重建只包含允许源文件的工作区，生成固定目标、重放内核检查，并
独立审计精确命题、证明值和传递公理。候选版本不能自行替换规范包、观察或允许公理。
实际命令及执行环境边界以 base 的 `Verification.md` 为准。

本地构建与回归是开发检查，不等于候选提交无权修改的外部验收。
规范仓库写权限、批准版本的选择、受信必需检查及绕过控制仍由维护者管理。
本次 PR 不改变默认分支或仓库管理权限。

形式化保证针对 Lean 逻辑函数、实际 HIR 对象及已绑定的优化执行逻辑。
Lean 原生编译器、CLI 文本/序列化和执行环境隔离仍是单独的边界。
