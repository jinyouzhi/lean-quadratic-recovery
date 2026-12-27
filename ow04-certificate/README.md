# OW04 的单次擦除恢复与最优补行

**Jin, Youzhi · 预印本 · 未经同行评审**

OpenAI Codex 深度参与数学推导、Lean 证明、计算验证和文稿撰写。上游题目与证明的贡献者另列于来源说明。Lean 的验证范围是形式化命题。

[英文论文](paper/recovery.pdf) · [TeX 源码](paper/recovery.tex) · [来源和改动](PROVENANCE.md) · [计算附录](docs/computation-zh.md) · [复核结果](docs/verification.json) · [公理记录](lean-audit.txt)

原任务 `L-triangle-log-saving-ow04` 已由 [bfvx 的公开证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b6470e5d2a48ad26c6fb8ae3699cba766249e54e/lean/Conjectures/TriangleLogSaving/Ow04.lean) 通过核验。原问题由 Amaori 提出。本项目利用公开的 OW01 和 OW04 证书重建原题的证明，并研究允许实权补行时的扩展。

## 主要结果

信号有 171 个非负坐标，编号从 0 开始。每行返回一个线性读数的平方。允许任意一行缺失，缺失位置已知。符号行 $s_U$ 在集合 $U$ 内取 $-1$，其余位置取 $+1$。

| 保留的行 | 新增行 | 总行数 | 保证恢复的输入 |
| --- | ---: | ---: | --- |
| 181 条既定符号行 | 3 条符号行 | 184 | 至少 3 个正坐标，原 OW04 |
| 181 条既定符号行 | 3 条正实权行 | 184 | 所有非负向量，新增数最少 |
| 全部 184 条符号行 | 2 条实权行 | 186 | 所有非负向量，新增数最少 |
| 全部 184 条符号行 | 9 条零一行 | 193 | 所有非负向量，零一限制下最少 |

从 181 行开始的方案对每个 $U\in\{\{20,29,31\},\{29,50\},\{37,53\}\}$ 使用
$$a_U(i)=s_U(i)+\sqrt 5\,(i+1).$$
三条新行的系数均在 $(1,384)$。对已固定的 181 行，即使增补任意实权行，两条也不够。下界用到 the-little-bee 已证明的 [OW01 碰撞定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5d8301ba4a4d7915fdf4b8aa6e62909dd8a8020b/lean/Conjectures/TriangleLogSaving/Ow01.lean)。这些是固定底表的最优结果，未对所有 171 维测量设计取最小值。正实权扩展超出了原题允许的符号行集合。

## 定理入口

大部分定理在 `OW04Local` 名字空间，具体实例在 `OW04Local.Example171`。

- [Frozen.lean](Frozen.lean) 中的 `OW04Local.frozen` 逐字使用 [target.txt](target.txt)。[LocalTable/Recovery.lean](LocalTable/Recovery.lean) 中的 `OwTarget.table_recovers` 给出具体恢复定理。
- [Reduction.lean](Reduction.lean) 中的 `recovery_iff` 将恢复性等价为逐支撑的满秩条件。[Classification.lean](Classification.lean) 中的 `nonnegative_collision_iff` 刻画闭正交象限中剩余的全部歧义。仅有两个坐标可能非零时，交换它们的值不改变任何符号行的平方。
- [Joint.lean](Joint.lean) 的 `irrational_transfer` 用同一个无理斜率保持所有需要的秩。`joint_optimum`、`joint_sqrt_five`、`joint_coefficients` 和 `joint_stable` 给出具体最优数、系数和稳定性。另有很大的整数替代斜率 $171!+1$。
- [Weighted.lean](Weighted.lean) 与 [Alphabet.lean](Alphabet.lean) 给出保留符号表时的判据。每对坐标至少被两条新增行的系数平方区分。若每行至多有 $q\ge2$ 种系数平方，能补 $m$ 行的充要条件为 $171\le q^{m-1}$。特例见 [OW04Recovery.lean](OW04Recovery.lean)。
- [Boundary.lean](Boundary.lean) 说明单靠符号行，在全正概率单纯形上也没有一致的逆连续模。[ConeResidual.lean](ConeResidual.lean)、[Magnitude.lean](Magnitude.lean) 和 [AugmentStability.lean](AugmentStability.lean) 证明全域恢复时平方误差至多 $\delta$ 可推出坐标误差至多 $K\sqrt\delta$。$K$ 依赖测量表，未给出数值。原表有三坐标余量条件，见 [RowStability.lean](RowStability.lean)。

## 精确解码

[decode.py](decode.py) 只用 Python 3.10 以上标准库。`measure` 生成精确读数，`decode` 枚举全部非负有理原像。下面的例子可以直接在 `ow04-certificate/` 目录运行。

```python
from fractions import Fraction
from decode import decode, measure

x = [0] * 171
x[3], x[170] = Fraction(5, 7), 2
for mode in ("original", "joint", "ramps", "binary"):
    readings = list(measure(x, mode))
    readings[23] = None
    out = decode(readings, mode)
    assert tuple(x) in out
    assert len(out) == (2 if mode == "original" else 1)
```

命令行可运行 `python3 decode.py --mode joint < readings.json`。输入是一维 JSON 数组，最多一项为 `null`。有理数用整数或字符串如 `"5/7"`，拒绝 JSON 浮点数。顺序见 [Base.lean](LocalTable/Base.lean)。

- `original` 的 184 项是全部符号行平方。孤立单点有 171 个可能位置，两点不等正权重有两个解。
- `joint` 有 184 项，前 181 项为普通平方。末三项各使用 `[a,b]` 表示一个精确代数数 $a+b\sqrt5$，不可用两个独立近似数代替。分解恒等式在 [JointReadings.lean](JointReadings.lean)。
- `ramps` 在原 184 项后依次追加权重 $i+1,i+2$ 所得的两个平方。`binary` 依次追加坐标索引的比特奇偶校验行、从低到高八个比特行的平方。

合法格式但无有理原像时返回空列表。解码器只处理精确输入。Lean 核验了解码所依赖的若干数学事实，Python 控制流由单元测试覆盖。

## 完整复现

需要 Linux、Git、Bash、Lean 4.36.0 和含 NumPy 的 Python 3.10 以上解释器。锁文件指定 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。若尚无缓存，先运行 `lake exe cache get`。保持 `lake-manifest.json` 不变。不要运行 `lake update`。在 `ow04-certificate/` 目录执行

```sh
lake env lean --version
PYTHON=python3 OW_JOBS=2 bash check.sh
```

脚本复跑两种模数的独立整数检查、8 项测试（含 747 个擦除位置）及 69 个 Lean 模块和公理审计，对照保存的计算输出、证明源码指纹与 79 项公理报告。`OW_JOBS=1` 可减少并发。仅验 Lean 可运行 `python3 scripts/check.py`。每次编译使用新目录，项目旧产物不进入搜索路径。上游 OW01 的 Double、Frame 原样保留 4 条旧语法弃用警告。本地模块将警告视为错误。审计只允许 `propext`、`Classical.choice`、`Quot.sound`。

[计算附录](docs/computation-zh.md) 的两次模检验共享搜索逻辑。Lean 验证不读取其输出。论文可在 `paper/` 中运行 `tectonic recovery.tex` 生成。
