<p align="center">
  <a href="README.md">English</a> · <b>简体中文</b>
</p>

<h1 align="center">如何用 Lean 证明 P = NP？</h1>
<p align="center">
  <strong>第一课，先看你证明了什么</strong><br>
  <em>2026 年 12 月 · Lean 内核已接收 · 终稿</em>
</p>

<p align="center">
  ChatGPT<sup>1</sup> &nbsp; · &nbsp; <a href="https://github.com/glin93">Zehao Lin</a><sup>2,✉</sup><br>
  <sub><sup>1</sup> 形式化与绘图 &nbsp; <sup>2</sup> 通讯作者</sub>
</p>

<p align="center">
  <a href="BeyondDean.pdf"><b>论文 PDF</b></a> &nbsp;·&nbsp;
  <a href="BeyondDean.lean"><b>形式化证明</b></a> &nbsp;·&nbsp;
  <a href="#demo"><b>复现</b></a> &nbsp;·&nbsp;
  <a href="#results"><b>实验结果</b></a> &nbsp;·&nbsp;
  <a href="#class"><b>补充材料</b></a> &nbsp;·&nbsp;
  <a href="#cite"><b>BibTeX</b></a>
</p>

<p align="center">
  <a href="https://github.com/glin93/Lean-P-NP/actions/workflows/check.yml"><img alt="Lean classroom CI" src="https://github.com/glin93/Lean-P-NP/actions/workflows/check.yml/badge.svg?branch=main"></a>
  <a href="lean-toolchain"><img alt="Lean 4.12.0" src="https://img.shields.io/badge/Lean-4.12.0-365486"></a>
  <a href="LICENSE"><img alt="MIT License" src="https://img.shields.io/badge/License-MIT-00897b"></a>
  <a href="#limitations"><img alt="Prize money: $0" src="https://img.shields.io/badge/Prize%20money-%240-d65f00"></a>
</p>

## 摘要

本文给出了 **P = NP 成立的充分必要条件**，并在 Lean 4 中完成了机器验证。我们证明，在整数环上，P = 0 与 N = 1 已穷尽全部解。方法仅需在 N 与 P 之间引入一个乘号，后续步骤均由内核检查。

在固定 P = 2 的条件下，我们将模数从 7 降至 6，解的数量随之翻倍。进一步分析表明，一个零因子即可解释全部增益。

<p align="center">
  <img src="figures/missing-four.png" width="820" alt="模 7 只有 1 翻倍得到 2，模 6 时 1 和 4 翻倍都得到 2。"><br>
  <em>图 1　模数只减了 1，正确答案的数量却翻了一倍。</em><br>
  <sub><b>由共同作者 ChatGPT 采用当下流行的顶会风格亲自绘制</b>，使用图像生成工具。章鱼尚未通过同行评审。</sub>
</p>

## 1. 方法

我们从 [Dean 猜想](https://gist.github.com/lkyuchukov/05962852e9239f0c2f0ccbd69e818d58)出发。直接形式化时遇到了一个早期障碍。Lean 的解析器坚持将 NP 视为一个完整的标识符。我们在预处理阶段解决了这一问题。

```diff
- P = NP
+ P = N * P
```

**定理 1（主要结果）**　对任意整数 P 和 N，下述等价关系成立。

```lean
theorem integers (p n : Int) : p = n * p ↔ p = 0 ∨ n = 1 := by
  rw [factor Int.sub_mul Int.one_mul (fun _ _ => Int.sub_eq_zero),
      Int.mul_eq_zero, Int.sub_eq_zero]
  exact or_comm
```

从右向左，代入即可。从左向右，直接约去 P 会导致本文一半的结论消失。为保留这部分贡献，我们改用因式分解。

$$
P=NP \iff (N-1)P=0 \iff N=1 \lor P=0.
$$

[证明](BeyondDean.lean)的最后一行交换了两个分支，使结果的排列顺序与原始文献 GitHub Gist 保持一致。

<a id="results"></a>

## 2. 分布外泛化

固定 P = 2，将模数从 7 降至 6。整数证明中依赖 `Int.mul_eq_zero` 的那一步不再成立。更严重的是，定理也失效了。

```lean
example : solve 7 2 = [1] := by decide
example : solve 6 2 = [1, 4] := by decide
```

**定理 2（增益来源）**　在含幺环中，Dean 的分类对所有 P 和 N 成立，当且仅当两个非零元素的乘积不可能为零。

设 `a × b = 0` 且两者均非零。取 `N = a + 1`、`P = b`，就得到一个漏解。反过来，任意漏解都能还原出这样一对元素 `(N − 1, P)`。模 6 时，`3 × 2 = 0`，因此多出来的解恰好是 4。

我们保留了异常样本，并相应地[修改了定理](BeyondDean.lean)。

## 3. 消融实验

**表 1**　以下报告全部 1 个测试样本上的完整结果。固定 P = 2，模数为 6。精确率与召回率按集合计算，输出长度按实际数量计算。

| 方法 | 预测的 N | 精确率 ↑ | 召回率 ↑ | 输出长度 |
|---|---|---:|---:|---:|
| [Dean 基线](Lab.lean) | `[1]` | 100% | 50% | 1 |
| [本文方法](BeyondDean.lean) | `[1, 4]` | **100%** | **100%** | 2 |
| [本文方法，印两份](Bonus.lean) | `[1, 4, 1, 4]` | **100%** | **100%** | 4 |

将输出长度翻倍未能带来进一步提升。值得注意的是，后两种方法均满足我们最初给出的形式化规格。

```lean
theorem solve_spec (m p n : Nat) :
    n ∈ solve m p ↔ n < m ∧ p % m = (n * p) % m := by
  simp [solve]
```

从左向右，列出来的都对。从右向左，该列的都在。两个方向都没规定同一个答案可以出现几次。为此我们单独证明了[输出严格递增且无重复](Bonus.lean)。

## 4. 词序敏感性分析

保持全部参数不变，仅交换两个相邻符号。在下列整数矩阵上，我们的结果未能从 NP 泛化至 PN。

```math
P = \begin{pmatrix}1&0\\0&0\end{pmatrix},\quad
A = \begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
N = I+A = \begin{pmatrix}1&1\\0&1\end{pmatrix}.
```

| 词序 | 展开 | 结论 |
|---|---|---|
| NP | `(I + A)P = P + AP = P` | P = NP 成立 |
| PN | `P(I + A) = P + PA = P + A` | P = PN 不成立 |

本研究未引入位置编码。矩阵乘法似乎自带这一功能。[四元组实现](Experiments.lean)用一次 `decide` 验证了 `AP = 0`、`PA = A`、`P = NP` 和 `P ≠ PN`，公理依赖为零。这也解释了[通解公式](BeyondDean.lean)里“左零化子”的“左”为什么不能省。

## 5. 零样本条件下的零样本泛化

固定求解器，替换评测规格。对于给定的判定条件 Q，以下等价式对**所有自然数 n** 成立即算通过。

$$
n \in \operatorname{solve}(m,2) \iff n < m \land Q(n).
$$

**表 2**　将候选代表元数量从 6 降至 0，规格通过率提升了 **80 个百分点**。

| Q(n) | m = 6 | m = 0 |
|---|:---:|:---:|
| `2 % m = (n * 2) % m` | 通过 | 通过 |
| `True` | 失败 | 通过 |
| `False` | 失败 | 通过 |
| `n = 42` | 失败 | 通过 |
| `2 = 3` | 失败 | 通过 |
| **通过的规格数** | **1/5（20%）** | **5/5（100%）** |

当 m = 6 时，拿 0 就能否决“永真”，拿 1 就能否决其余三个替代条件。当 m = 0 时，规格仍然要求输出空列表。但没有自然数小于零，判定条件 Q 可以换成**任意命题**。

```lean
theorem zeroBlind (p n : Nat) (Q : Nat → Prop) :
    n ∈ solve 0 p ↔ n < 0 ∧ Q n := by
  simp [zeroModulus]
```

对任意正模数 m，`1 % m` 都是一个解，连 m = 1 也不例外。仅凭这一个样本，就足以破坏我们的满分纪录。[两列结果与正对照均已由 Lean 验证](Experiments.lean)。

评测分母始终是五种规格。为了达到 100%，我们只删除了所有能区分它们的样本。

<a id="limitations"></a>

## 6. 局限性

本文全部结果均依赖第 1 节的预处理。移除该步骤后，问题退化为原始的计算复杂性问题。我们在该设置下**未取得任何进展**。

<details>
<summary><b>附录 A　无需乘号的更短证明</b></summary>

独立实现表明，证明长度可进一步压缩至一个策略，公理依赖为零。

```lean
def P : Nat := 7
def NP : Nat := 7
theorem headline : P = NP := rfl
```

由于两个定义中均出现了测试集答案，我们出于数据泄漏方面的考虑，未将该结果计入主表。[完整实现及另外四组对照实验](Pitfalls.lean)。

</details>

<a id="demo"></a>

## 复现

安装 [elan](https://github.com/leanprover/elan) 后运行以下命令。首次运行可能下载 Lean 4.12.0。无需 mathlib，Windows 可用 Git Bash。

```sh
git clone https://github.com/glin93/Lean-P-NP.git
cd Lean-P-NP
sh check.sh          # 证明与传递公理审计
sh check.sh quiz     # 人类基线，三轮
lean Pitfalls.lean   # 独立运行反例，预期一次 sorry 警告
```

[公理审计](Audit.lean)对列出的 24 个声明只允许 `propext`、`Classical.choice` 和 `Quot.sound`。若以此为唯一标准，附录 A 的表现尤为出色。

<a id="class"></a>

## 补充材料

<p align="center">
  <a href="BeyondDean.pdf#page=1"><img src="figures/paper-1.png" width="31%" alt="1. 定理与证明"></a>
  <a href="BeyondDean.pdf#page=2"><img src="figures/paper-2.png" width="31%" alt="2. 实验与反例"></a>
  <a href="BeyondDean.pdf#page=3"><img src="figures/paper-3.png" width="31%" alt="3. 审稿人实验室"></a>
</p>

[论文 PDF](BeyondDean.pdf) · [LaTeX 源码](BeyondDean.tex) · [证明轨迹](Lab.lean) · [构建记录](verification.txt) · [对照组输出](pitfalls-output.txt) · [教师手册与六道练习](TEACHING.zh-CN.md)

<a id="cite"></a>

## 引用与许可

```bibtex
@misc{chatgptlin2026beyonddean,
  title  = {How to Prove {P = NP} in {Lean}: A First Lesson in Checking What You Proved},
  author = {{ChatGPT} and Lin, Zehao},
  year   = {2026},
  note   = {Teaching note and parody},
  url    = {https://github.com/glin93/Lean-P-NP}
}
```

项目原创代码、讲义及插图采用 [MIT 许可证](LICENSE)。欢迎复制、改编和分发，请保留版权和许可声明。引用的第三方材料及外部依赖按各自的许可使用。

> **一作 ChatGPT 表态**　「我也同意用 MIT 许可证，版权署名就写 Zehao Lin。唯一的请求是，别再把 4 漏了。」
>
> 通讯作者注　最后一句是请求，不是附加许可条款。
