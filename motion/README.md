# 运动路线 · 构建说明

**6.3 Astra**

题面见 [EntrySpec101.lean](src/EntrySpec101.lean) 中的计数定义和 [ErdosGeometry101.lean](src/ErdosGeometry101.lean) 的目标。证明把 [PaletteLast101](src/PaletteLast101.lean) 的 `via_impulse` 应用于 [ApertureNimbusImpulse101](src/ApertureNimbusImpulse101.lean) 的 `impulse ℕ`；后者不是额外假设。

## 上游准备

在新的、路径名不含冒号的目录中解压并进入本目录，使用 Linux、bash、GNU coreutils、Python 3 和 [Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1)。确认 `lean` 和 `leanchecker` 属于同一工具链。不要使用会关闭 Python 断言的模式。此工程的本地源采用直接编译，不运行题库的默认 Lake 构建目标。

`pins/lean-toolchain`、`pins/lake-manifest.json` 和 `pins/lakefile.toml` 是固定上游的依赖配置。只需在 `pins/.lake/packages` 下按 manifest 准备 Mathlib 及其传递依赖，并确保其编译缓存与工具链匹配。这里保留的是依赖配置，不是完整题库。若在已有对应的 Formal Conjectures 检出目录中准备好全部依赖，也可以令本目录的 `pins/.lake` 指向该检出目录的 `.lake`。不要引入其他工程的本地编译对象，不要运行 `lake update`。检查 `pins/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean` 及每个依赖的 `.lake/build/lib/lean` 已存在。编译脚本不会自动下载。

## 核查顺序

从本目录运行：

```sh
set -e
sha256sum -c SHA256SUMS
lean --version
bash verify-local.sh
bash auditSh
```

第一个脚本拒绝已有的本地产物目录 `obj`。它用 `-j1 -DwarningAsError=true` 顺次编译根模块的整个本地导入闭包；每个模块的诊断保存在 `log`，以根文件打印声明和公理。第二个脚本生成 `audit`，并依次：

1. 用 `Validate.py` 按实际导入关系重新取编译顺序，检查时间和诊断，生成当前源码、对象与诊断的摘要表；
2. 用 `LocalReplay.lean` 建仅含上游库、不含本项目证明的初始环境，按拓扑顺序调用 Lean 自带的 `Environment.replay`。这是逐件回放，不是另一个内核实现；
3. 另用官方 `leanchecker --verbose ErdosGeometry101` 单独再查根模块；
4. 用 `Declarations.lean` 从 `Erdos101.erdos_101` 追踪传递依赖，遇缺失常量、超出三标准项的公理或可达的 unsafe/partial 声明即报错。

若另备 [题库固定版本](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)，将其目录传给 `python3 Compare.py` 作唯一参数，可复核原始文件哈希、计数定义、命题类型与五份辅助文件。结果应与 `record/problem.txt` 一致。

`record/modules.tsv` 列出模块名、源码 SHA-256、首轮与第二轮严格编译结果、首轮逐模块回放结果及计数。最后两列是模块常量总数和按规则未回放的 unsafe/partial 条数。参见 [核查说明](../VERIFICATION.md)。本地脚本不会修改这些随包只读参考数据。对象摘要不承诺跨机器一致。
