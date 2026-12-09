# 五篇最大密度几何论文的 Lean 4 形式化

**前四篇主定理已证明。第五篇还缺一项外部素数间隔估计。** 这项估计影响定理 1 的精细下界和定理 3 的精细余项。下文列出了不依赖它的结果。部分证明采用替代构造，项目没有逐行翻译所有论证、引用文献、数值展示和开放问题。

使用 `import Density` 导入全部结果。下表中的名字省略了 `Density.`。按论文编号查找时请看 [证明索引](PROOFS.md)。最终定理由 [MainResults.lean](Density/MainResults.lean) 统一导出。

| 论文 | 已证明的主要结果 | 入口举例 |
|---|---|---|
| I　欧氏球点数 | 最优球存在、半径和点数上界、低维结果 | `PaperI.theorem_1_4`、`PaperI.theorem_1_5` |
| II　各维精确界 | 三维为 (6,6)，四维为 (2,8)，五维起为 (2,2)。最优密度、最近点对分类、四维正交叉多胞形和装球界比较 | `PaperII.theorem_1`、`PaperII.four_classification`、`Packing.corollary_5` |
| III　紧集相似副本点数 | 最小尺度、最优副本存在、统一上界、平面精确值和全维下界 | `PaperIII.theorem_1_4`、`PaperIII.theorem_1_5` |
| IV　相似副本体积 | 固定形状公式、平面取值区间和圆盘唯一性、各维球体表、正方形等号情形、三维及高维凸体反例和增长界 | `PaperIV.theorem_1_5`、`PaperIV.theorem_1_6`、`PaperIV.theorem_5_3` |
| V　二阶点数和近等距 | 精确上界、两个点数极限、体积推论、严格阈值、网格构造、命题 11、975 维例子、距离上确界和二阶系数 | `SecondOrder.both_limits`、`PaperV.corollary_2`、`Design.proposition_11`、`PaperV.second_coefficient` |

## 如何运行

实测版本为 Lean **4.36.0** 和 mathlib **v4.36.0**。`lean-toolchain` 固定了工具链，`lake-manifest.json` 中的 mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。需要 Git、elan 和首次下载依赖的网络连接。解压后进入包含 `lakefile.toml` 的目录。

```bash
lake exe cache get
bash check.sh
```

仅编译数学库可用 `lake build`。完整脚本还执行公理审计、平面网格测试和两套附录检查。没有 Bash 时可依次执行脚本中的 Lean 与 Lake 命令。`verification.log` 是交付版本的实际运行记录。压缩包不含工具链和 mathlib 缓存。

项目根目录已附下列示例。运行 `lake env lean Example.lean` 检查，或运行 `lake env lean Index.lean` 查看索引中的声明类型。

```lean
import Density
open Density

example : 1000 ≤ uniformK 975 := Design.dimension_975

#check PaperII.four_classification
#check PaperIV.disk_iff
#check PaperV.proposition_5_rho
#check SecondOrder.both_limits
#check PaperV.uniform_expansion
#print SecondOrder.Gap12
#check PaperV.theorem_1
#check PaperV.theorem_3
#print axioms PaperII.theorem_1
#print axioms SecondOrder.both_limits
```

## 第五篇的证明边界

记 $\ell=\log(d/2)$。下面三项均不依赖素数间隔估计。

- `SecondOrder.sharp_upper` 对所有充分大的维数证明 $\overline L_d\le d+\ell^2-1+4/\ell$。
- `SecondOrder.both_limits` 证明 $(\overline K_d-d)/(\log d)^2$ 和 $(\overline L_d-d)/(\log d)^2$ 都趋于 1。
- `PaperV.second_coefficient` 证明 $(d^2E_d-d\ell)/\ell^2\to 3/2$。`PaperV.first_order` 和 `PaperV.convex_first_order` 分别证明一般形状和凸体的 $E_d\sim(\log d)/d$。

尚缺第五篇式 (12) 所用的相邻素数间隔估计。[PrimeInput.lean](Density/PrimeInput.lean) 用 `SecondOrder.Gap12` 表示所需形式。存在固定 $0\le\gamma<21/25$，使所有充分大的相邻素数 $p<q$ 满足 $q-p\le\gamma\sqrt p\log p$。项目证明了从此估计选取邻近素数的步骤。该估计本身尚未证明，也没有被声明为公理。

因此下列两项仍为**条件定理**。

- `PaperV.theorem_1 gap` 中的下界 $\overline K_d\ge d+\ell^2-\frac{42}{25}\ell^{3/2}\log\ell$。
- `PaperV.theorem_3 gap` 中的余项 $E_d-\ell/d-3\ell^2/(2d^2)=O(\ell^{3/2}\log\ell/d^2)$。

若已有 `gap : Density.SecondOrder.Gap12` 的证明，可直接传给这两个定理。另一个接口 `PrimeWindow` 只要求每个充分大的实数左侧的指定窗口内存在素数。

## 内核验证版

本版基于上传的 GitHub 完整包，沿用 Lean 4.36.0 与原有 mathlib 提交。五篇论文的主定理陈述保持不变。该底稿没有另一个版本中的 RH 联合模块。第五篇的 `Gap12` 仍是显式前提。

### 平面网格

[Grid.lean](Density/Grid.lean) 用自然数的二进制位表示候选网格。每个分支分别检查选取某个格子和排除该格子两种情况。叶节点给出分组，内核检查覆盖关系及组内无边，并检查组数严格小于目标点数。自环也会被检查，防止两个点被分到同一格子时漏判。

[GridRows.lean](Density/GridRows.lean) 证明自然数距离检查与原整数公式等价。[PlanarTests.lean](Density/PlanarTests.lean) 逐一核对格子清单、分块邻接矩阵和分支树。原来的 `Grid.check` 仍由 `TestPlanar.lean` 独立复算。`Grid.Tests` 现在表示每个网格都有通过检查的排除证书。

### 第四至第十一维

[IntegerPoly.lean](Density/IntegerPoly.lean) 证明整数多项式的求值、微分和升阶性质。对阈值 $s=u/v$，验证器检查一个形如 $A(vt-u)(1+t)^e q(t)^2$ 的多项式，其中 $e$ 取 0 或 1。它逐项核对该多项式等于正的常数项加上各阶正定核的非负整数线性组合，并检查在 1 处的严格界。这样可以先在外部清除分母，再由内核核对精确恒等式。

[Checked.lean](Density/Checked.lean) 按维数拆分计算，覆盖全部 230 个多项式区间、4 个直接排除区间和 8 个半径检查。每一项都连接到几何证明。`Exact.cell` 内部改用整数证书。原数组算法的返回值 `Cert.checkAll` 由 `RunCert.lean` 独立运行。旧的独立定理 `table_checked` 已替换为 [KernelCheck.lean](KernelCheck.lean) 的 `table_verified`，后者证明表格结构和实际几何输入。该文件另有四个应被拒绝的错误证书测试。

### 复现与信任范围

`bash check.sh` 会构建项目、运行公理审计、复算两套数值检查并检查表格结构。Python 生成的两份证书已随源码附上，正常编译无需运行生成器。要复现证书，可执行下列命令。

```bash
python3 generate_grid.py
python3 generate_witnesses.py
bash check.sh
lake env lean --run Replay.lean
```

[Audit.lean](Audit.lean) 按声明所属模块遍历定理，包含私有证明和自动生成的定理。检查会拒绝项目自设公理，也会拒绝 `propext`、`Classical.choice`、`Quot.sound` 以外的传递公理依赖。原先两处编译求值的白名单已删除。

[构建及审计记录](verification.log) 包含主库、示例和索引的检查输出。[逐项对照](Kernel-audit.txt) 列出原先受影响的 27 个声明及其当前依赖。

[重放脚本](Replay.lean) 使用与 `leanchecker` 相同的 Lean 内核重放函数，先导入项目以外的依赖，然后按依赖顺序重新检查项目声明，包含私有定理。外部依赖沿用现有编译结果。详见[重放记录](kernel-replay.log)。

在本次环境中直接运行整个包的 `leanchecker` 曾以状态码 139 退出。分开启动进程后，`Density/` 下的 89 个模块也都通过了[逐模块检查](leanchecker-modules.log)。例如，可运行 `lake env leanchecker -v Density.PlanarTests` 单独复核网格证明。根入口仅导入结果，由上述重放脚本覆盖。

按模块计有 1,364 条定理记录。辅助定理 `Density.Zonal.raise.eq_1` 同时出现在两个模块，按名称去重后为 1,363 个。重放函数略过 19 个非定理的执行辅助声明，没有略过任何定理。运行 `lake env lean ReplayDetails.lean` 可复现[明细](replay-details.log)。

判断定理的前提时请同时看 `#check` 和 `#print axioms`。例如后者只列出标准公理时，前者仍可能显示要传入的 `Gap12` 参数。
