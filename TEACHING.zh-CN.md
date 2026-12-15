# 教师手册 · 如何用 Lean 证明 P = NP？

[English](README.md) · [中文项目页](README.zh-CN.md)

## 课前准备

安装 [elan](https://github.com/leanprover/elan) 后，在项目根目录运行下面的命令。首次启动可能需要下载 Lean 4.12.0。无需 mathlib。Windows 可用 Git Bash。

```sh
sh check.sh quiz
```

三轮题，每行输入一组非负整数，用空格分隔。顺序随意，同一个数只能写一次。直接回车看答案，输入 `q` 离场。判卷用的是正文里的 `solve`。判卷逻辑有样例测试，通用正确性证明覆盖的是求解器。

## 复现与审计

```sh
sh check.sh
```

脚本核对 Lean 版本，在临时目录编译，退出后清理。修改源码后请重新运行整个脚本。旧版脚本留下的 `.olean` 不参与本次检查。对照 [verification.txt](verification.txt) 时，首行平台名可能不同。

| 打开哪个文件 | 找什么 |
|---|---|
| [BeyondDean.lean](BeyondDean.lean) | 从充分条件到完整分类，再看反例与枚举规格 |
| [Lab.lean](Lab.lean) | 每一步改写后的目标，以及漏解程序 `naive` |
| [Bonus.lean](Bonus.lean) | 为什么成员关系管不了重复，以及怎样把 `Fin` 和余数联系起来 |
| [Experiments.lean](Experiments.lean) | 交换矩阵乘法次序，复核五种规格和正模数对照 |
| [Quiz.lean](Quiz.lean) | 三轮面试的判卷与输入测试 |
| [Audit.lean](Audit.lean) | 逐项检查关键声明的传递公理依赖 |
| [Pitfalls.lean](Pitfalls.lean) | 故意留洞、引入错误公理的独立反例 |

正式构建把警告视为错误。`Audit.lean` 对列出的声明只允许 `propext`、`Classical.choice` 和 `Quot.sound`。新增关键定理时请把名字加入清单。审计不判断局部前提能否满足，也无法判断定义有没有答非所问。

单独运行反面教材，保留默认警告设置。

```sh
lean Pitfalls.lean
```

预期出现一次 `sorry` 警告，详见 [pitfalls-output.txt](pitfalls-output.txt)。正式构建不复制这个文件。不要把它导入正式证明。

重建论文需要含 IEEEtran、amsmath、amssymb、graphicx 和 url 的 TeX 环境。在根目录运行两次 `pdflatex BeyondDean.tex`。

## 一节 45 分钟的课

**0–5 分钟，审题。** 投屏时先打开终端跑一轮面试，别让首页的章鱼提前泄题。先问“把 0 和 1 代回去，算证明完了吗？”代入只证明了充分性。要求解集完整，还需要从等式推出两个分支至少成立一个。逻辑或允许两者同时成立。

**5–15 分钟，从纸面译到 Lean。** 先读 easy，再读 Lab.lean 的 steps。纸上写“移项、提取公因子”，Lean 要确定用哪侧分配律，减法是否满足差为零当且仅当相等。观察 trace_state 打印的 ⊢，左边是已有上下文，右边是待证目标。每次 rw 都保留从新目标回到旧目标的依据。

| 纸面动作 | Lean 中的证据 | 值得追问的事 |
|---|---|---|
| 任取整数 | (p n : Int) | 若换成自然数，截断减法会怎样？ |
| 提取因子 | factor | 乘法顺序有没有变？ |
| 积为零则有因子为零 | Int.mul_eq_zero | 模 6 为什么失效？ |
| 交换分支 | or_comm | A 或 B 怎样变成 B 或 A？ |
| 证明充要条件 | constructor 后分别证明 | 哪个方向保证没有漏解？ |

**15–25 分钟，阅读证明项。** 对照 flipTactic 和 flipTerm。手写的函数先接收 h，再由 Or.elim 对 h 分情况。若拿到 A 的证据，它就在 B ∨ A 的右边，因此用 Or.inr。另一支正好反过来。用 #print 看策略生成的项，形状可以不同，最终接受同一个类型检查。人类证明可以省略读者能恢复的细节，Lean 允许作者省略可推断的信息，但精化器必须把它们补到内核能检查的程度。人类仍负责选对命题、解释发现过程、审查假设。

**25–35 分钟，推翻再修复。** 手算模 6 时 3×2=0。将非零因子 3 加一，取 n=4、p=2 就得到漏解。一般地，令 a=n−1，则所有解恰为 a+1，其中 ap=0。阅读 criterion 的两个方向，再用 #check @criterion 检查参数。Lean 版本显式传入运算律，没有把“无零因子”偷偷放进判据的共同前提。整数是实际实例。用 Experiments.lean 的 orderMatters 核对矩阵例子。把 N 挪到右边，观察差异落在哪个矩阵元上。

**35–45 分钟，扮演审稿人。** 阅读论文附录并运行 Pitfalls.lean。先查完整类型和定义，再查 #print axioms。区分未填的洞、额外公理、不可能满足的局部前提、定义错位和只执行了计算。局部前提是定理类型的一部分，公理报告不会把它列出来。最后看 naive，它只给出正确答案 1，漏掉 4。solve_spec 的逆方向排除了这种错误。

## 课后练习与核对

1. 删除 steps 最后一行。余下目标的两个或命题次序相反。用 constructor 拆开等价，再用 flipTerm 分别构造两个方向，或恢复 exact or_comm。
2. 模 12 固定 p=8，先算再看 Lab.lean。12 整除 8(n−1) 等价于 3 整除 n−1，故代表元为 1、4、7、10。
3. 若把 Int 换成 Nat，为什么原改写不能照搬？0−1 在自然数中等于 0，但 0 不等于 1。这推翻了所用的差为零等价律，不能据此断言原分类在自然数上为假。
4. 检查 solve_spec 能否排除重复输出。不能。把整个列表拼接自身，成员关系仍相同。在 Bonus.lean 中对照 doubleList_spec 和 solve_nodup。后者利用 solve_increasing 证明的严格递增性排除了重复。
5. 在副本里把 integers 的 Int 换成 Fin 6。改写失败只说明整数引理用不上。恢复 Int 后，再单独移除 Int.mul_eq_zero，观察为什么下一步找不到形如 x − y = 0 的目标。真正推翻模 6 分类的是 failure。
6. 找出 solve_fin 中使用 n.isLt 和 p.isLt 的两处地方。一个保证代表元在枚举范围内，另一个消去多余的取模。试着用这个定理从 modSix 得到列表成员证明。

## 审稿人追加实验

**词序扰动。** 令 P 为只保留第一坐标的投影，N 在单位矩阵右上角多一个 1。左乘 P 保留第一行，右乘 P 保留第一列，所以 PN 保留了那个 1，NP 把它消掉了。这里验证的是具体整数矩阵的计算，没有引入通用矩阵环库。

**五种规格，零个样本。** 对照附录 C 的 `emptyCase` 和 `Experiments.lean` 中的 `zeroBlind`。前者的输入要求证明 `p ≠ p`。后者的范围要求 `n < 0`。两者都找不到合格的输入。若求解器在模数为零时输出了 1，成员关系左侧就会为真，右侧仍为假。规格仍能抓住这个错误。

**恢复一个样本。** 从 `m = 1` 开始，先猜 `solve 1 7` 的结果，再读 `positiveControl`。合法代表元只有 0，所以对照证明取 `1 % m`。表 2 统计的是五个规格通过了几个。零个候选代表元时，逐样本准确率没有定义。
