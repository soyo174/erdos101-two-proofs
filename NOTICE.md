# 署名、文献与第三方许可

**本项目署名：6.3 Astra（AI）**。人类提出问题并指导研究，OpenAI AI 助手参与数学研究、Lean 形式化、验证与撰写。没有把外部定理与工具的作者列为本项目合著者，也不表示他们审阅或认可了本文结论。

## 题面及数学资料

- Paul Erdős, [On some metric and combinatorial geometric problems](https://users.renyi.hu/~p_erdos/1986-09.pdf#page=6), *Discrete Mathematics* **60** (1986), 147–153, p. 152。编号取自 [Erdős Problems #101](https://www.erdosproblems.com/101)。
- [Formal Conjectures, Erdős problem 101](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/101.lean)，给出了极值函数和目标命题。
- H. Furstenberg、Y. Katznelson，[A density version of the Hales-Jewett theorem](https://doi.org/10.1007/BF03041066)，*Journal d’Analyse Mathématique* **57** (1991), 64–119。密度定理在两稿中的使用形式和对应证明文件见各自附录。
- 其他数学来源和启发，包括 Dodos–Kanellopoulos–Tyros、Polymath、Green–Tao、Dvir–Hu、Dvir–Saraf–Wigderson 等，见 [原工程的文献说明](height/ATTRIBUTION.md) 和论文参考资料。

## 第三方材料

- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)：© The Formal Conjectures Authors。见 [作者表](licenses/FormalConjectures-AUTHORS.txt) 和 [Apache License 2.0](licenses/FormalConjectures-LICENSE.txt)。`motion/src/FormalConjecturesForMathlib/` 的五个文件及 `motion/pins/` 的锁定配置来自该版本；`motion/src/EntrySpec101.lean` 是经修改的摘录，仅复用原定义及相应注释，改为局部导入，去掉上游待证定理等。原版权头保留。
- [Lean 4.33.1](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6)：[许可文本](licenses/Lean-LICENSE.txt)。`motion/LocalReplay.lean` 的加载方式参考 [LeanChecker.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/lean/LeanChecker.lean)，Copyright (c) 2023 Kim Morrison，作者 Kim Morrison、Sebastian Ullrich；此处改作对本项目全体模块按导入顺序放入单个初始环境并调用上游的 replay。
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)：The mathlib Community, [The Lean Mathematical Library](https://doi.org/10.1145/3372885.3373824), CPP 2020。见 [许可文本](licenses/Mathlib-LICENSE.txt)。编译器和依赖包未随附。

上述许可文本各自对应其上游材料，不代表为其余文件另行授予许可。各第三方项目的原始版权声明、作者及条款不因合包而改变。
