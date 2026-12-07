# 固定契约与验收

## 两个仓库的职责

[`lean-evm-decompiler-base`](https://github.com/evm-abstract-lab/lean-evm-decompiler-base)
维护经过单独审查和版本化的语义基础层；本仓库维护反编译算法以及这些算法的证明。
普通算法修改不得自动升级已批准的 base、Lean 工具链、参考 EVM 模型或验收政策。

公共契约是：

```lean
DecompilerBase.Correct compile
```

它在基础层中固定展开为：

```lean
∀ source,
  Decompiler.SoundFor Decompiler.fullTrace source (compile source)
```

该要求量化任意 `ByteArray`，没有额外的字节码合法性前提。
原有 `SoundFor` 的三个字段均保留：源字节码绑定和准入、所有约定入口的双向行为等价、
满足原定义条件的可达正常帧内后继覆盖。观察对象仍为模型中的全部有限状态轨迹。
它针对固定的 Osaka 执行帧模型，不扩展到整笔交易封装、手续费结算或整块验证。

## 本次搬移

首次搬移来源为本仓库提交 `7a1d9233a129e3e1e245044999bb71656a123145`，包含
`Decompiler.Semantics` 的完整 47 模块本地导入闭包，以及原有 `Pass` 类型和
`Pass.fold_sound`。

主分支随后在 `80c9adde9302d768e3d2cb47caa1c344a5362c1b` 合入调用内存窗口功能
（PR #15）。这改变了 7 个已搬移模块，并让新增的 `Proof.CallMemory` 成为语义依赖。
当前接入因此需要单独提交和审查的
[base 兼容升级 PR #2](https://github.com/evm-abstract-lab/lean-evm-decompiler-base/pull/2)：按该提交精确搬移完整的
48 模块闭包，保留调用参数命名、输出窗口之外的内存信息和新增回归测试。

该升级确实改变 IR 内部执行和证书处理，不能视为仅处理 import 的文本冲突。
`Correct`、`SoundFor`、`Behaves`、`fullTrace`、调用入口、参考 EVM 模型、Lean 工具链
和证明验收政策均保持原样；新的实现需要重新证明该固定的 full-trace 契约。
搬移的正文与新的上游提交一致，仅修改导入前缀。基础层的 `provenance.json` 保存
当前来源和校验值，兼容升级说明另列出相对首次 base 的改动，避免把基线迁移隐含在
实现 PR 中。对应来源和改动详见基础层的
[`CallMemoryCompatibility.md`](https://github.com/evm-abstract-lab/lean-evm-decompiler-base/blob/c8a79d40dfef22a97493d6fb1e9861af8a8ad1f1/CallMemoryCompatibility.md)。

模块前缀从 `Decompiler.*` 改为 `DecompilerBase.*`，声明仍保留原来的
`Decompiler.*` 命名空间。原路径的文件是一行兼容导入。这使已有 Lean 调用方可以保留
导入路径，同时避免两个 Lake 包拥有同一模块路径。

这是保守的文件级拆分。`Word` 和部分 `Memory.Value*` 文件同时包含语义/证书定义及
分析辅助代码，因此暂时完整进入 base。实现可以使用新分析器构造同一 IR 和证书类型，
不必调用 base 内保留的旧生成器。进一步拆开这些混合模块需要单独的 base 变更。

## 实现必须证明的目标

[`Decompiler/Contract.lean`](Decompiler/Contract.lean) 对所有已验证优化序列、结构恢复策略
和内存分析预算证明 `decompile_correct`。该证明指向实际的 `Decompiler.decompile`。
`certifiedDecompiler` 将这个同一函数及证明封装为基础层的 `CertifiedDecompiler`。
命令行、批量 worker 和网页继续调用该公共反编译函数，默认观察固定为 `fullTrace`。

修改实现或证明后运行：

```sh
lake build
lake test
```

构建包含原有公理依赖审计，并增加了 `decompile_correct`。
允许的公理仍只有 `propext`、`Classical.choice` 和 `Quot.sound`。
精度、可读性和性能需要独立回归；一个没有改善结果的变换也可以保持 soundness。

## 独立验收与权限

最终验收应由基础层提供的验证程序执行。调用方独立指定已批准的 base 提交与候选实现
提交，验收器自行生成固定命题，检查所有配置下的 `SoundFor fullTrace`，并审计公理和
重放证明。不要让候选实现自行指定规范版本、放宽允许公理列表或提供权威通过状态。
具体命令、失败情况及运行环境边界以基础层的验证文档为准。

本仓库工作流用于开发回归。它不能自行建立一个候选提交无权修改的外部信任边界。
维护者应单独保护 base 和验收程序的写入权限，配置受信来源的必需检查，并限制绕过权限。
本次代码 PR 不修改仓库管理权限或默认分支设置。

形式化保证针对 Lean 逻辑函数及它产生的 `Program`。发布时还需确保实际程序使用
验收过的入口和提交，审查未经证明的运行时替代实现，并验证输出文本/序列化与该
`Program` 的对应关系。单独导出一个正确但未被调用的函数不能证明另一个运行入口。

## 基础层升级

升级 base 需要独立审查契约、语义依赖、工具链和验收政策。只在原定理中保留同名的
`SoundFor` 不足以证明语义没有变弱。若升级声称保持旧保证，应相对于冻结的旧版本
给出相应的兼容性证明；涉及新 IR 类型时还需明确两种表示之间的对应关系。
