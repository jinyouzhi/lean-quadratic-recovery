# 三角和的观测精度与选阶

**Jin, Youzhi · 预印本 · 未经同行评审**

OpenAI Codex 深度参与数学推导、Lean 证明、计算验证和文稿撰写。上游题目与证明的贡献者另列于来源说明。Lean 的验证范围是形式化命题。

在 JT08 的实信号模型中，精度有限的自相关矩能在多大程度上确定一个三角和？这个项目研究这一问题，只导入锁定版本的 Mathlib 和项目内模块。结论涉及实信号，无关素数表示。原题的站点裁决只覆盖 JT08。

[英文预印本，31 页](paper/precision.pdf) · [TeX](paper/precision.tex) · [32 点计算附录](docs/design32-zh.md) · [来源与改动](docs/PROVENANCE.md) · [复核结果](docs/verification.json)

## 最容易直接核对的结果

长度为 32 时，常规方案在滞后 $k$ 读取 $0$ 到 $31-k$ 阶，共 528 项。[新表](design32.json)保留 447 项，替换 81 项，最高取 63 阶。每条滞后线的样本数和每项精度都不变。对于每项至少 200 位二进制小数的固定网格，**新线性规则的最坏绝对误差严格小于旧表上任何仿射估计器最坏误差的 $1/256$**，允许竞争者自由选择系数和常数项。证明见[第 26 节的 Lean 入口](TriangleMoments/High/Design32.lean)。

新表选阶及所有系数都有精确证书。这个比较没有限定旧表上任意非线性规则的表现，没有断言每一个输入都变好，也没有证明 81 是最少替换数。200 位是充分条件，代价很高。

## 问题的定义

长度为 $N$ 的实序列在区间外补零，满足 $|a_i|\le1$、总和为零、[短窗能量和等差数列约束](TriangleMoments/Model.lean)。两项约束中的常数都固定为 256。幂矩、观测记录和目标分别为

$$
 C_{s,k}=\frac1N\sum_{i=1}^{N-k}\left(\frac{2i+k}{2N}\right)^s a_i a_{i+k},
 \qquad Y_{s,k}=\lfloor 2^b C_{s,k}+1/2\rfloor,\qquad
 S_N=\sum_{i,j\ge1,\ i+j\le N} a_i a_j.
$$

$b$ 是**每项**的二进制小数位数，$q=2^{-b}$。半格点向正无穷取整。下面区分三类问题。

| 读数集合 | 估计器 | 验证结果 |
|---|---|---|
| 每个整数 $s,k\ge0$ | 任意确定性函数 | [全阶极小极大误差](TriangleMoments/High/Crossover.lean)在 $120b\le N$ 的区域上下匹配到绝对常数。 |
| $s+k<N$ 的基本三角表 | 任意仿射函数 | 在 $N\ge32$ 且 $8Nq(2N)^N\le1$ 时，[最优误差](TriangleMoments/High/AffineRisk.lean)为 $\Theta(q8^N)$。 |
| 每条滞后线允许重选 $N-k$ 个阶数 | 构造一个线性估计器 | [固定数量的替换](TriangleMoments/High/SparseGain.lean)可在上述高精度条件下，对充分大的长度获得任意预设的常数倍改善。 |

### 全阶数据

令 $R_N(b)$ 为使用所有阶和所有滞后的[最坏绝对误差下确界](TriangleMoments/Rate/Minimax.lean)。令 $T=\log^2(2N)$，$F=NT\log(1+N/((1+b)T))$。对充分大的 $N$，同时对所有满足 $120b\le N$ 的整数 $b\ge0$，

$$
 2^{-46}F\le R_N(b)\le 21\,000\,000F.
$$

上界只用逐点界和短窗假设，在 $N\ge3$、$b\le N$ 时有效。下界来自两条完全同码的合规信号，其目标差至少为 $2^{-45}F$。当 $1+b$ 穿过 $N/T$，误差由对数型过渡到 $N^2/(1+b)$ 的量级。

- [精确实数数据](TriangleMoments/Recovery.lean)只取零阶和一阶即可把实信号确定到共同符号。
- [误差的精确刻画](TriangleMoments/Rate/Radius.lean)是同码目标差上确界的一半。逐个非空记录取上下确界的中点可达到最优误差。
- [对数预算](TriangleMoments/Examples/Logarithmic.lean) $b=\lfloor N/\log^dN\rfloor$ 在固定 $0<d\le2$ 时给出 $\Theta_d(N\log^d N)$，固定 $d>2$ 时给出 $\Theta_d(N\log^2N\log\log N)$。
- [参考尺度](TriangleMoments/Rate/Verification.lean)上有 $R_N(b_N)=o(N\log^3N)$ 当且仅当 $\liminf\log(1+b_N)/\log N\ge1$。
- [固定长度](TriangleMoments/High/Limit.lean)下，$2^bR_N(b)$ 单调趋向只要求总和为零、单位网格同码的两信号目标差上确界的一半。这一极限可由[全预算上下界](TriangleMoments/High/Overview.lean)夹住。
- [超线性预算](TriangleMoments/High/Exponent.lean) $b/N\to\infty$ 时，$-\log_2 R_N(b)/b\to1$。全阶数据在一般固定比例 $b/N>1/120$ 下的最优误差阶仍待确定。

### 高精度与选阶

原三角表有 $N(N+1)/2$ 个位置。对 $16r\le N$、$N\ge16$，允许在最短的 $r$ 条滞后线上各多读至多 $r$ 项，可把误差上界降至 $3q8^N(4/5)^r$。[压缩定理](TriangleMoments/High/SparsePolynomial.lean)保持各节点的插值和系数范数上界，因此也能保持原来的读数总数，替换至多 $r^2$ 项。较宽的 $8r\le N$ 区域有带额外因子 $N$ 的界。

例如 $N=2048$、$b\ge24590$ 可以保证至多替换 5184 项就严格优于原表上的任意仿射估计器。这里是存在性结果。32 点实例另行选阶，给出全部实际位置和系数。两项结论都针对固定舍入步长。浮点算法的条件数、总存储成本和其他噪声模型需要单独分析。

## 可复用的 Lean 接口

```lean
import TriangleMoments
open TriangleMoments

#check Risk.precision_extended
#check Risk.collision_extended
#check Risk.fixed_length_limit
#check Risk.affine_minimax
#check Sparse.compress
#check LagInterpolation.fixed_replacement
#check Design32.counts
#check Design32.strict_gain
```

[十二个 Lean 示例](tests/Examples.lean)演示调用。只需早期基础引理时可导入 `TriangleMoments.Tools`。专项模块可按表中路径单独导入。

| 源文件 | 接口的作用 |
|---|---|
| [Rescale](TriangleMoments/Tools/Rescale.lean) | 统一缩放可数对读数，使两组舍入整数逐项相同。支持各坐标使用不同正步长。 |
| [Convolution](TriangleMoments/Tools/Convolution.lean) 与 [Bounded](TriangleMoments/Fine/Bounded.lean) | 把短窗能量转为截断和的位移界，加入逐点限制后得到小位移的改进。 |
| [Mixing](TriangleMoments/Tools/Mixing.lean) 与 [Signs](TriangleMoments/Tools/Signs.lean) | 估计正交行的能量和迹，选择同时满足多个线性限制并保留二次型增益的符号。 |
| [LagStability](TriangleMoments/High/LagStability.lean) | 由有限表上的差异控制外积和去掉共同符号后的信号距离。 |
| [Digits](TriangleMoments/High/Digits.lean) | 用同一个整数在一组几何尺度上指定舍入倍增误差的符号。 |
| [SparsePolynomial](TriangleMoments/High/SparsePolynomial.lean) | 任意给定 $m$ 个实节点，仅用原多项式中的至多 $m$ 个幂保持取值，且系数绝对值之和不增加。 |

## 本地复现

下列命令在 `triangular-moments/` 中运行。计算证书和测试只需 Python 3.10 以上标准库。可先运行 `python3 cut.py` 和 `python3 design32.py --check`。完整核验需要 Linux、Git、elan、锁定的 Lean 4.36.0 和 Lake 依赖。新目录先准备锁定的缓存，避免 `lake update`。

```sh
lake env lean --version
lake exe cache get
bash check.sh
```

`check.sh` 会重演选阶、比对整数表、运行 9 组有理数测试，并在全新的本地输出目录重编 171 个模块与两个测试文件。项目警告视作错误。默认最多同时两个 Lean 进程，`TRI_JOBS=1 bash check.sh` 可串行。仅验证 Lean 可用 `python3 scripts/check.py --compare`。脚本核对[编译输入摘要及版本](docs/verification.json)和 [163 条公理报告](docs/axioms.txt)，只允许 `propext`、`Classical.choice`、`Quot.sound`。

论文源文件在 `paper/`，该目录内运行 `tectonic precision.tex` 可编译。三张矢量图已经附上，重绘需要 Python ReportLab、Fontconfig 和 Liberation 字体，运行 `python3 draw.py`。Lean 只覆盖形式化声明和证书。Python 实现、英文叙述、文献覆盖度和学术优先性需要独立复核。
