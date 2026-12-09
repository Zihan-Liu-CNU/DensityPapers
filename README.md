# Maximum-density balls and similarity copies

**Five papers by Zihan Liu (刘子涵), Capital Normal University**  
Lean 4.36.0 · mathlib 4.36.0 · [中文项目说明](PROJECT.md) · [按论文编号查找证明](PROOFS.md)

Given a finite point set, choose a ball containing at least two points to maximize the number of enclosed points per unit volume. How many points can an optimal ball contain? If several balls tie, can their counts differ?

In the plane, the four vertices of a square illustrate the distinction. A disk with one side as diameter and the circumdisk have the same optimal density, yet they contain two and four vertices respectively. The five papers study such ties in every dimension, extend the problem to similarity copies of compact sets, and obtain sharp bounds on counts, volumes, and distances.

## Papers and formal proofs

Select a title to read the paper. The links in the last column open the corresponding Lean declarations. All project names lie in the `Density` namespace.

| | Manuscript | Selected proofs |
| --- | --- | --- |
| I | [On the Number of Points Contained in Maximum-Density Euclidean Balls](papers/1.pdf) | [General bound](Density/PaperI.lean#L10) · [Low dimensions](Density/PaperI.lean#L15) |
| II | [On the Number of Points Contained in Maximum-Density Euclidean Balls: Sharp Bounds in Every Dimension](papers/2.pdf) | [Sharp counts](Density/AllDimensions.lean#L91) · [Four-dimensional ties](Density/AllDimensions.lean#L121) |
| III | [On the Number of Points Contained in Maximum-Density Similarity Copies of Compact Sets](papers/3.pdf) | [Existence and uniform bound](Density/PaperIII.lean#L11) · [Sharp planar constants](Density/PaperIII.lean#L18) |
| IV | [On the Volumes of Maximum-Density Similarity Copies of Compact Sets](papers/4.pdf) | [Fixed shapes](Density/PaperIV.lean#L11) · [Disk uniqueness](Density/MainResults.lean#L13) · [Balls](Density/AllDimensions.lean#L172) · [Convex examples](Density/PrismOptimal.lean#L109) |
| V | [Second-Order Point Counts and Near-Equidistance in Maximum-Density Similarity Copies of Compact Sets](papers/5.pdf) | [Count limits](Density/CountLimits.lean#L79) · [Volumes](Density/Consequences.lean#L95) · [Distance ratio](Density/RatioLimit.lean#L95) · [Second coefficient](Density/Expansion.lean#L87) |

The manuscripts describe the research contributions, including the role of GPT-6.2 Astra in Papers II, IV, and V. When citing a result, identify the paper and theorem. To identify the exact formal proof, include the repository commit and Lean declaration name.

## Scope of the formalization

The project formalizes the main results of Papers I–IV and the principal geometric and asymptotic results of Paper V. Some proofs use alternative constructions. The [proof guide](PROOFS.md) maps paper statements to code and explains these differences.

### The two estimates in Paper V that use a prime-gap bound

Write $\ell=\log(d/2)$. The [sharp upper bound](Density/SharpLimit.lean#L51), both point-count limits, the [exact distance supremum](Density/Excess.lean#L127), and the second-order coefficient $3/2$ are proved independently of the prime-gap estimate. In particular, the two shape-uniform counts satisfy

$$
\lim_{d\to\infty}\frac{\overline K_d-d}{(\log d)^2}=\lim_{d\to\infty}\frac{\overline L_d-d}{(\log d)^2}=1.
$$

Two finer estimates use [`Density.SecondOrder.Gap12`](Density/PrimeInput.lean#L10), the eventual bound needed from equation (12). It asserts that some fixed $0\leq\gamma<21/25$ satisfies $q-p\leq\gamma\sqrt{p}\log p$ for all sufficiently large consecutive primes $p<q$.

- [Theorem 1](Density/MainResults.lean#L28) uses this input for the quantitative lower bound $\overline K_d\geq d+\ell^2-\frac{42}{25}\ell^{3/2}\log\ell$.
- [Theorem 3](Density/MainResults.lean#L41) uses it for the remainder $E_d-\ell/d-3\ell^2/(2d^2)=O(\ell^{3/2}\log\ell/d^2)$.

Lean checks both deductions with `gap : Gap12` as an explicit argument. The project leaves the number-theoretic proof of that argument external.

## Reproduce the verification

Install Git and [Elan](https://lean-lang.org/install/). Open a terminal in the directory containing [`lakefile.toml`](lakefile.toml). Keep [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json) to use the recorded versions. The first run needs network access.

With Bash, run the following commands.

```bash
lake exe cache get
bash check.sh
```

On Windows, run the following commands one at a time in PowerShell. Stop if any command fails.

```powershell
lean --version
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run TestPlanar.lean
lake env lean --run RunCert.lean
lake env lean --run RunNew.lean
lake env lean KernelCheck.lean
```

For a short worked example, run `lake env lean Example.lean`. It uses the [975-dimensional example](Density/FiniteCode.lean#L70) to verify $\overline K_{975}\geq1000$ and displays selected theorem types. Run `lake env lean Index.lean` for a longer list.

### Reading the audit

The Lean kernel checks all finite certificates used in the proofs. The [audit summary](Kernel-audit.txt) lists the 27 previously affected declarations and their current axiom dependencies. The [reference log](verification.log) records the build, the axiom audit, and the independent executable checks.

- [Audit.lean](Audit.lean) checks the transitive axiom dependencies of every theorem in project modules, including private and generated declarations. It rejects any project axiom and any dependency outside `propext`, `Classical.choice`, and `Quot.sound`.
- [PlanarTests.lean](Density/PlanarTests.lean) checks the cells, adjacency rows, and branch certificates for seven planar grids. [Checked.lean](Density/Checked.lean) checks the 234 intervals and eight radius estimates. Both use `decide +kernel`.
- Use `#check` to inspect hypotheses and `#print axioms` to inspect axiom dependencies. Explicit arguments such as `Gap12` appear in the theorem type.
- After building, run `lake env lean --run Replay.lean`. [Replay.lean](Replay.lean) uses the same kernel replay function as Lean’s `leanchecker`. It starts with external imports only, then rechecks the project modules in dependency order. See the [replay log](kernel-replay.log). The external dependencies themselves are reused.
- A single whole-package invocation of `leanchecker` exited with status 139 on the test machine. Running one process per module succeeded for all 89 files under `Density/`. See the [individual results](leanchecker-modules.log). For example, run `lake env leanchecker -v Density.Checked`.

The audit counts 1,363 distinct theorem names. The module data contain 1,364 theorem entries because `Density.Zonal.raise.eq_1` occurs twice. Replay skips 19 executable helpers and no theorems. Run `lake env lean ReplayDetails.lean` for the [details](replay-details.log).

The checked certificates are included. To regenerate them, run `python3 generate_grid.py` and `python3 generate_witnesses.py` from the project root, then rebuild. Neither Python nor the search algorithm is trusted by any theorem.

**Changes to auxiliary interfaces.** `Grid.Tests` now asks for a verified exclusion tree for each grid. `Exact.cell` checks integer witnesses. The original grid search and array-based rational evaluator are retained as executable cross-checks. The optional theorem about the return value of the old array program has been replaced by `table_verified` in [KernelCheck.lean](KernelCheck.lean), which checks the table layout and the actual geometric inputs. The paper-level theorem statements are unchanged.

### Reproduce the finite certificate in Paper II

[Appendix A](papers/2.pdf) gives a finite certificate for **dimensions 4 through 11**. The accompanying [Python script](verify_dimensions.py) uses exact rational arithmetic and requires only the standard library of Python 3.8 or later. Run it separately from the Lean checks.

```sh
python3 verify_dimensions.py
```

On Windows, use `py -3 verify_dimensions.py`. Expect eight lines marked `PASS`. The printed counts include only the polynomial checks.

| Dimension | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Polynomial checks | 36 | 45 | 32 | 28 | 25 | 22 | 21 | 21 | 230 |
| Direct exclusions | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| Intervals | 39 | 46 | 32 | 28 | 25 | 22 | 21 | 21 | 234 |

Both implementations check the radius cutoff in each of the eight dimensions. The [Lean table](Density/Table.lean) and the Python data encode the same 234 entries as Table 1 on page 9. [RunNew.lean](RunNew.lean) reports the full interval counts, including direct exclusions. The Lean build runs independently of Python.

## 中文导读

本仓库收录刘子涵关于最大密度欧氏球与紧集相似副本的五篇论文。点击上表中的论文题目可阅读原文，右侧链接可直接定位到相应的 Lean 定理。也可以查看[中文项目说明](PROJECT.md)、[逐篇证明索引](PROOFS.md)和[参考运行记录](verification.log)。

前四篇的主要定理及第五篇的核心几何与渐近结果已在 Lean 4 中形式化。第五篇定理 1 的精细下界和定理 3 的精细余项以素数间距命题 `Gap12` 为显式前提。项目已证明由此前提推出两项估计的过程。两个点数极限、距离上确界公式和二阶系数 $3/2$ 均不依赖该前提。

Windows 用户可在项目根目录逐行执行上面的 PowerShell 命令。平面和附录中的有限证明均由 Lean 内核检查，公理审计只允许三项标准公理。

第二篇附录 A 的[原始 Python 脚本](verify_dimensions.py)单独运行。在 Windows 项目根目录执行 `py -3 verify_dimensions.py`，应看到第 4 至第 11 维共八行 `PASS`。脚本输出的 230 次多项式检查，加上 4 次直接排除，对应 Lean 检查的全部 234 个区间。两种程序还逐维检查半径界。二维结果见第一篇，三维和十二维及以上的解析论证见第二篇。
