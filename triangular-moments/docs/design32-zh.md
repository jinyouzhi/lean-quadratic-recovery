# 32 点证书怎样复核

本例把“选哪些阶”“按什么权重相加”“为什么能胜过原表上的每个仿射规则”分开检查。对应英文稿第 26 节。详细结论在 [Design32.lean](../TriangleMoments/High/Design32.lean)。

## 1　选阶

滞后 $k=0,\ldots,31$。原表的阶数为 $\{0,\ldots,31-k\}$。新表在 [design32.json](../design32.json) 的第 $k+1$ 行给出一个集合 $S_k$，恰有 $32-k$ 个不同整数，最大不超过 63。下表记录每条线删掉和补入的项数，两者相等。

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 至 31 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 每条的替换数 | 10 | 9 | 9 | 9 | 8 | 7 | 6 | 5 | 4 | 4 | 3 | 3 | 2 | 1 | 1 | 0 |

原表和新表各有 528 个位置，交集有 447 个。这里按测量位置计数，即使某个位置的系数为零也列在表内。

[搜索程序](../scripts/search32.py)从普通拉格朗日插值开始。它把一个候选幂在当前节点上的值写成现有基底的组合 $d$。若现有系数是 $v$，用新幂的系数 $t$ 和旧系数 $v-td$，节点值不变。按加权中位数选择 $t$ 以减小 $|t|+\sum_i|v_i-td_i|$，用一个变为零的旧幂腾出位置。逐行保留搜索到的方案，再按总替换数合并。搜索只用于发现并复现这组阶数，未证明它是全局最优或 81 是必要的替换数。

## 2　生成整数证书

[生成程序](../design32.py)只读取阶数，独立用无分数消元求解原始插值方程。令 $P_k(X)=\sum_{s\in S_k}u_{k,s}X^s/d_k$，其中 $d_k$ 是正整数，$u_{k,s}$ 是带符号整数。对每个 $1\le i\le32-k$ 验证

$$
 \sum_{s\in S_k}u_{k,s}(2i+k)^s64^{63-s}
 =d_k64^{63}\,(2-\mathbf{1}_{k=0})\mathbf{1}_{2i+k\le32}.
$$

这 528 个等式同时覆盖主对角和非零滞后。非零滞后要乘二，因为它对应上下两条对称的对角线。Lean 内核通过整数运算逐行检查 [Table32.lean](../TriangleMoments/High/Table32.lean)，[TableSound.lean](../TriangleMoments/High/TableSound.lean)再证明这些检查能推出实数节点的插值等式与系数界。`Design32.checked` 与 `Design32.row_spec` 是两个入口。

## 3　估计器和比较对象

对读数 $Y_{s,k}=\lfloor C_{s,k}/q+1/2\rfloor$ 使用

$$
 E(Y)=32q\sum_{k=0}^{31}\sum_{s\in S_k}\frac{u_{k,s}}{d_k}Y_{s,k}.
$$

令 $H=\sum_k\left\lceil\sum_s|u_{k,s}|/d_k\right\rceil=51\,666\,026\,283\,748\,295\,709$。逐项舍入的绝对误差至多 $q/2$，故对任何实信号有 $|E-S|\le16qH$。这是保证的上界，未要求最坏信号能同时实现所有舍入端点。

由 [disk_affine_lower](../TriangleMoments/High/AffineLaw.lean)，原表上的任意仿射规则在合规信号上的最坏误差至少为 $q8^{32}/(65536\sqrt{32})$，条件 $8\cdot32\cdot q\cdot64^{32}\le1$ 即 $b\ge200$。精确整数比较

$$32(65536\cdot256\cdot16H)^2<8^{64}$$

证明 256 倍严格优势。两界的比值约为 258.52。这个比值来自保证的上下界，不能当成实际最优比的测量值。

## 4　可执行示例

在 `triangular-moments/` 中用 Python 3.10 或更高版本执行。`cut.py` 接受整数与 `Fraction`，对半格点使用向正无穷的规则。`design32.weights32()` 已经包含系数里的 32，`cut.decode` 会乘以步长 $q$。

```python
from fractions import Fraction as F
from cut import decode, radius, record, target, weights
from design32 import weights32, record32

a = [1] + [0]*30 + [-1]
q = F(1, 2**200)
w = weights32()
old = decode(weights(32), record(a, q), q)
new = decode(w, record32(a, q), q)
assert old == target(a) == 1
assert 0 < abs(new - 1) <= radius(w, q)
assert len(w) == 528
```

这个输入的原表误差为零，新表误差约 $4.74\times10^{-43}$。它说明逐点比较与最坏误差比较的区别。示例在 [test_cut.py](../tests/test_cut.py) 以有理数断言检查。Python 实现未作代码级形式化验证。

```sh
python3 -m scripts.search32
python3 design32.py --check
python3 -m unittest discover -s tests -v
python3 scripts/check.py --jobs 2 --compare
```

以上四步也可用 `bash check.sh` 一次完成。`--check` 会逐字比较从 JSON 重新生成的 Lean 数据文件和随包的文件。搜索、构造和检查均不依赖额外的 Python 数值库。
