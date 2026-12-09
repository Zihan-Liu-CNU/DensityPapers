# 按原文编号查找证明

下文所有 Lean 名字都在 `Density` 命名空间中。建议先在编辑器里打开项目根目录，打开 `Density.lean`，再用“转到定义”查看证明。文件名均相对于压缩包内的项目目录。

## 记号与量词

- `E d` 是实欧氏空间，输入是有限集 `P : Finset (E d)`。`Closest P δ` 同时要求正性、分离下界和存在取到下界的点对。
- `Shape d` 表示正体积紧集。`Copy d` 编码平移、正比例和保定向正交变换。`Shape.region` 是实际覆盖区域。`disk d` 表示任意维的闭单位球。
- `Family.Best` 在至少覆盖两点的候选中比较得分。`Family.VolumeBest` 使用真实勒贝格体积。`Shape.volume_iff` 和 `balls_volume_iff` 证明两种写法等价。
- `C.K`、`C.L` 固定形状，`uniformK d`、`uniformL d` 再对形状取上确界。`low = true` 选并列最优中点数最少者。求最大值的上确界时，`low = false` 保留全部并列解。`Plane.extreme` 在精确取值区间的问题中显式选出最少或最多者。
- `Growth.decay` 为 $\sqrt{7/8}$，所以 `decay ^ d` 与原文 $(7/8)^{d/2}$ 一致。`Design.rho` 用最小点距至少为 1 的构型定义最小直径。

## I　On the Number of Points Contained in Maximum-Density Euclidean Balls

| 原文 | 入口 | 证明内容 |
|---|---|---|
| 命题 2.1、2.2 | `Balls.min_enclosing`、`Balls.exists_best`、`Balls.minimal` | 在紧参数域中取最小包围球，再在有限个覆盖子集之间比较 |
| 定理 1.4 | `PaperI.theorem_1_4`、`PaperI.attainment_and_radius`、`cap_formula` | 包括取整公式、逐输入的存在性与半径界 |
| 定理 1.5 | `PaperI.theorem_1_5` | 一维和二维精确值、三维原始上下界。第二篇将三维进一步收紧为 (6,6) |

平面证明把最远点对归一化为两个固定端点。对候选点数 5 至 11，用整数网格覆盖透镜区域，排除不足以容纳所需点数的组合。`Grid.ok_of_dist`、`Grid.Bits.verify_sound`、`Grid.Bits.run_sound` 和 `Grid.exclude` 将实数距离、分支排除和几何结论连接起来。`Grid.verified` 由内核检查七份网格证书。旧搜索的 `Grid.cheap_sound` 和 `Grid.reject_sound` 仍然保留。低维见证含有理坐标三角形和正交叉多胞形。

## II　On the Number of Points Contained in Maximum-Density Euclidean Balls: Sharp Bounds in Every Dimension

| 原文 | 入口 | 证明内容 |
|---|---|---|
| 定理 1 | `PaperII.theorem_1`、`PaperII.density` | 全维点数表及四维起的最大密度 |
| 同一定理的等号分类 | `PaperII.closest_pair`、`PaperII.classification`、`PaperII.four_classification` | 最近点对球的充分性、五维起的必要性，以及四维两类最优球的充要条件 |
| 引理 2、3 | `Sharp.shell`、`Sharp.spherical_lp`、`Zonal.raising`、`Exact.positive` | 外壳角度界、球面线性规划和所用各阶核的正半定性 |
| 第 4 节 | `Sector.cone_three`、`Three.exclude`、`PaperII.three_upper` | 三维球冠、三次和四次多项式以及全部候选点数排除 |
| 引理 4 和大半径情形 | `Sharp.small_best`、`PaperII.large_high`、`PaperII.large` | 小半径排除、十二维起的统一估计和中间维数的证书证明 |
| 第 7 节 | `Sharp.rankin`、`Sharp.antipodal`、`PaperII.four_rigidity` | 正交投影给出非正内积方向的数量界与饱和时的对径配对 |
| 第 8 节、推论 5 | `Packing.blichfeldt`、`Packing.all_bounds`、`Packing.corollary_5`、`Packing.threshold_limit`、`Packing.common` | 分层积分得到精确权重，证明三个装球界、阈值处等号、极限和全部维数共有的改进区间 |

### 附录 A 如何接入证明

`Table.lean` 转录论文表格。`Certificate.lean` 保留原版有理多项式计算。`Raising.lean` 通过切向微分将一个有限平方和核提升到下一阶。`ExactPoly.lean` 证明多项式求值、微分、逐阶消元和系数符号判定的正确性。当前证明使用 `IntegerPoly.lean` 中的整数恒等式和 `IntPoly.impossible`。生成器只提供候选，内核检查每一份证书。

`Exact.cell_sound`、`Exact.column_sound` 和 `Exact.rejected` 证明单个区间、整列覆盖与真实几何排除的联系。`Exact.verified` 通过 `decide +kernel` 验证 234 个区间及 8 项半径检查。各维区间数如下。

| 维数 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 合计 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 多项式 | 36 | 45 | 32 | 28 | 25 | 22 | 21 | 21 | 230 |
| 直接排除 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |

`PaperII.counts_of_estimates` 是复用的条件推理。使用完整结果时选 `PaperII.theorem_1`，它已经提供两个几何前提。

## III　On the Number of Points Contained in Maximum-Density Similarity Copies of Compact Sets

| 原文 | 入口 | 证明内容 |
|---|---|---|
| 引理 2.1、命题 2.2 | `compact_rotations`、`Shape.min_scale`、`Shape.cover_pair`、`Shape.exists_best`、`Shape.minimal` | 用覆盖点消去平移，证明最小尺度、直径端点对齐和最优副本存在 |
| 定理 1.4 | `PaperIII.theorem_1_4` | 逐副本直径、点数上界及全形状统一界 |
| 推论 3.1、命题 3.2 | `PaperIII.line`、`PaperIII.lower` | 一维精确值和全维单形下界 |
| 定理 1.5、第 4 节 | `PaperIII.theorem_1_5`、`Plane.four_tie` | 平面统一值、所有最优副本至多四点、至少一个至多三点 |

等直径不等式见 `Polar.isodiametric` 和 `Polar.euclidean`。沿垂直平分超平面反射，把没有配对的点移向原点，保留体积并控制直径，再用有限覆盖逼近。允许形状不连通或没有内点。

## IV　On the Volumes of Maximum-Density Similarity Copies of Compact Sets

| 原文 | 入口 | 证明内容 |
|---|---|---|
| 引理 2.1、2.2 | `Shape.factor`、`Shape.baseline_eq`、`Shape.order_iff`、`Shape.extend`、`Shape.realize` | 密度分解、并列最优的次序、远点对扩张 |
| 定理 1.4 | `PaperIV.theorem_1_4` | 两个体积上确界、取到性和最小值 |
| 推论 2.3、2.4 | `Shape.ratio_max`、`Shape.diameter_lub`、`Shape.diameter_attainment` | 体积比和直径的锐界 |
| 定理 1.5 | `PaperIV.theorem_1_5`、`PaperIV.disk_iff` | 取值区间 $(0,3\pi/8)$ 和 $(0,\pi/2]$。两个形状上确界都恰由闭圆盘取得 |
| 命题 3.1 | `PaperIV.proposition_3_1`、`PaperIV.square_converse` | 单个副本达到 $\pi/2$ 时的四点正方形。反向用四点共圆、对径配对和边长关系表述 |
| 定理 1.6 | `PaperIV.theorem_1_6` | 各维单位球体积表和取到性，已接入第二篇的证明 |
| 命题 5.1 | `Prism.proposition_5_1` | 三维凸体使两个上确界都超过 $9\pi/16$ |
| 引理 5.2、定理 5.3 | `Growth.centered_exact`、`PaperIV.lemma_5_2`、`PaperIV.theorem_5_3` | 单形构造及原文全部维数范围的严格改进。四维只断言较小常数的改进 |
| 命题 5.4 | `Growth.convex_growth`、`Growth.sandwich`、`Growth.volume_order` | 两个体积常数的增长下界和次序 |

圆盘唯一性用 `Equality.ball_of_full` 证明等直径不等式在紧集上的刚性，再用 `Shape.ball_regions` 比较任意闭圆盘和单位圆盘产生的所有副本。

三维反例采用有理坐标的两层正方形，层高为 $\pm421/1000$，下层略作旋转，中央球半径取 $7501/10000$。`PrismTests.lean` 检查所有顶点子集。`PrismBody.lean` 将周长界延拓到闭凸包。`PrismOptimal.lean` 按覆盖点数排除缩小的竞争副本。这里证明了同一个存在性结论，没有要求复现论文中每个顶点的坐标。

## V　Second-Order Point Counts and Near-Equidistance in Maximum-Density Similarity Copies of Compact Sets

### 点数与距离比

| 原文 | 入口 | 证明内容 |
|---|---|---|
| 第 3 节、引理 4 | `Shape.strict_threshold`、`Config.realization` | 最少点数的严格阈值、任意邻域内的扰动、充分小的闭球并强制全覆盖 |
| 命题 5 | `PaperV.proposition_5_rho`、`PaperV.proposition_5` | 用最小距离比或直接用有限构型表述同一最大值 |
| 引理 6 | `MatrixBound.power_sum`、`MatrixBound.fourth`、`MatrixBound.one_sided` | 逐项幂、四阶矩和单侧内积界 |
| 引理 7、命题 8 | `PaperV.lemma_7`、`SecondOrder.jung`、`SecondOrder.bootstrap`、`SecondOrder.proposition_8` | 球冠平均、包围半径、升维与统一阈值 |
| 引理 9 | `MatrixBound.trace_bound`、`MatrixBound.distance_matrix`、`Shape.finite_second_order` | 正交投影、迹估计及其对最优副本的应用 |
| 定理 1 的上界 | `Frame.kernel_four`、`Frame.frame_bound`、`Frame.finite_bound`、`SecondOrder.sharp_upper` | 证明所用的 Bukh–Cox 型加权矩不等式，反解得到含 $-1+4/\ell$ 的上界 |
| 引理 10 | `Design.signs`、`Design.blocks`、`Design.lemma_10` | 递归生成 Walsh 符号，验证模网格的交点、列正交、降维和补齐行。用显式向量实现 Gram 矩阵 |
| 命题 11 | `Design.minimum`、`Design.proposition_11` | 最小直径取到。对每个趋于无穷且 $k/d\to0$ 的自然数序列，$d(\rho_d(d+k)-1)/\sqrt{k}\to1$ |
| 第 6.4 节有限例子 | `Design.dimension_975` | 从网格和严格阈值得到 $\overline K_{975}\ge1000$，其中幂比较由 `SecondOrder.example_975` 验证 |
| 定理 1 的两个极限 | `SecondOrder.both_limits` | 固定斜率数 $t$，向下取模 $t!$ 余 1 的边长，再令 $t$ 增大。这一步无需素数间隔估计 |
| 定理 1 合并版本 | `PaperV.theorem_1` | **需要 Gap12**。精细下界的依赖链见下文 |

### 体积与实际点对距离

| 原文 | 入口 | 证明内容 |
|---|---|---|
| 推论 2 | `PaperV.corollary_2`、`PaperV.volume_asymptotics`、`Growth.convex_asymptotics` | 完整定量夹逼，以及一般形状和凸体的两种体积渐近等价 |
| 定理 3 的有限不等式 | `Shape.near_theorem`、`PaperV.excess_upper` | 任意最优副本中每一对不同输入点的距离界 |
| 定理 3 的锐性 | `PaperV.diameter_maximum`、`PaperV.exact_excess`、`PaperV.distance_supremum` | 分别处理副本直径最大值和实际点对距离上确界。后者用连续移动端点及引理 4 |
| 第 7 节凸体构造 | `PaperV.shortened`、`PaperV.convex_witness`、`PaperV.convex_bounds` | 在正交坐标中构造只有一条短边的点集，加入中心邻域并取闭凸包，保持直径为 1 |
| 定理 3 的无条件渐近结论 | `PaperV.first_order`、`PaperV.convex_first_order`、`PaperV.uniform_expansion`、`PaperV.second_coefficient` | 两类一阶等价、带显式常数的 Taylor 控制及二阶系数 |
| 定理 3 合并版本 | `PaperV.theorem_3` | **需要 Gap12** 才给出原文精细余项 |
| 第 8 节的并列情形 | `PaperV.tie_threshold` | 当 $\overline K_d<\overline L_d$ 时，证明最小距离比恰等于弱阈值 |

一个可以直接使用的无条件误差界是 `PaperV.uniform_expansion`。对所有充分大的 $d$，它给出

$$
\left|d^2E_d-d\ell-\frac{\ell^2}{2}-(\overline L_d-d)\right|\le4.
$$

因此，任何更强的点数估计都能继续用于距离展开。

### 余项所需的外部输入

| 推导 | 文件 | 状态 |
|---|---|---|
| 相邻素数满足式 (12) 所需的最终一致界 | `PrimeInput.lean` 中的 `SecondOrder.Gap12` | **只有命题定义**。本项目没有形式化原文文献 [12] 至 [14] 提供的数论论证 |
| 从相邻素数界到左侧短区间存在素数 | `SecondOrder.prime_window_of_gap` | 已证明蕴涵 |
| 从短区间取素数并验证网格参数 | `SecondOrder.quantitative_of_prime_window` | 已证明蕴涵 |
| 从短区间估计到距离展开的精细余项 | `PaperV.expansion_of_prime_window` | 已证明蕴涵 |

以上最后三行均有 Lean 证明。只有提供第一行的证明或直接证明 `PrimeWindow`，才能将原文两个精细结论作为无条件结果使用。项目没有声称解决文末的开放问题。
