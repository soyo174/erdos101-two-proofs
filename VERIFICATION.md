# 题面与核查范围

两条路线的输出均为下式，取相同的 `Erdos101.numLinesWithFourPointMax` 定义：

```lean
(fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[Filter.atTop] (fun n => (n : ℝ)^2)
```

- Lean 4.33.1，提交 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`。
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。
- Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。

## 闭路与高度

[height/](height/) 与原始 `Erdos101-Lake.zip` 的 423 个文件逐字节相同，原容器 SHA-256 为 `69faf7483cd12e6ef56c394b3e13adeca150f34f7416d092cafc91ed78a6e99d`。415 个本地证明模块的内容哈希都与原 `sources.sha256` 相符。

核查对象是 `OMA.solution`，**不是**上游问题库中待证明的 `Erdos101.erdos_101`。由于高度路线导入题库的计数定义，审阅者应留意这一点。独立操作方法见 [height/README.md](height/README.md)。预期根定理的公理依赖为 `propext`、`Classical.choice` 和 `Quot.sound`；不应出现 `sorryAx`。本次合包对旧工程做文件核对，没有把下面运动路线的两次编译或回放记作高度路线的新核验。

## 局部运动与加法码

[motion/src/](motion/src/) 中的 1,326 个证明文件均逐字节取自重建版 T，原容器 `Erdos101-Recovered1326T.zip` SHA-256 为 `355d735c414df20504c62f2000cc03dc31a94fea1406bcd28d98265d054efbd4`。本包仅保留源码、必要锁文件、复验脚本和摘要；不是上述归档容器本身。根定理在这里是本项目新证的 `Erdos101.erdos_101`。题面类型和定义忽略声明属性后与上游完全相符，参见 [problem.txt](motion/record/problem.txt)。

1. 首轮以警告为错误编译 1,326 个本地模块，根的实际类型和公理输出见 [root.txt](motion/record/root.txt)。
2. 依拓扑顺序在未预载本地证明的环境中回放 1,326 个本地模块。共 33,434 个常量记录，按 Lean 的通常规则略过其中 103 条 unsafe/partial 声明。另用官方 CLI 单独验根。回放初始加载的是锁定上游库，并未重放整套 Mathlib。
3. 从根定理递归追踪到 92,440 个常量，其中本地 902 个模块的 17,607 个常量进入闭包。未发现可达的 unsafe/partial 声明。只出现 `propext`、`Classical.choice`、`Quot.sound` 三项公理。其余 424 个本地导入模块没有直接进入该证明项闭包，但可能为构建提供语法、实例或策略。
4. 第二次以全新本地产物目录从 T 版源码重编。第 1,283 个模块未完成时中断，恢复后从该模块起重做，未复用首轮项目对象。两轮按模块名匹配的源码、对象、诊断三列摘要各 1,326/1,326 相同。这是第二次从源码编译，不是第二轮独立内核回放。复核时可以另解压一次源码再做一次编译，无需模拟中断。
5. 逐模块核查摘要见 [modules.tsv](motion/record/modules.tsv)。所有文件均可按 [构建指引](motion/README.md) 重新检查；完整诊断和编译产物应由复现者在自己的环境中生成。

运动路线没有导入高度路线的工程；`OMA.solution`、`Erdos101Adapter.geometry_frontier`、`CapTraceMean101.physical` 和 `CapChordGoal101.goal` 均不在其证明依赖闭包中。两套代码确实共用部分局部几何材料。例如在运动路线的 `EntryGeoTail101.lean` 中，`CapCurveTail101.tail` 负责固定次数曲线的局部计数，并不是关于全体四点线的结论。

## 论文与代码

论文版本分别为 0.12 和 0.7。这里调整了 Markdown 数学分隔符、版本标记和配套文件说明。文内原档哈希用来标识对应历史版本，不是本合包哈希。两个附录分别指出数学叙述所作的重排。Lean 核验的对象是形式化定理，不是中文稿中的每段文字。
