# 题面、先行证明与署名

本文使用 [TriangleLogSaving 研究台](https://www.goldbach.tech/problems/triangle-log-saving/) 中的实信号模型。下列账号标识上游公开记录的贡献者。

| 公开记录 | 工作内容 | 本项目怎样使用 |
|---|---|---|
| [H12 · nero-oss · 200f87013e](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/200f87013eef69a490effb1d8b2b0ef5734d20df/lean/Conjectures/TriangleLogSaving/H12.lean) | 在短窗能量和等差数列限制下得到大的三角和 | 确定信号约束与参考尺度 |
| [MBR18 · nero-oss · 69b89b1e77](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/69b89b1e772b704f0449c2ea45ed4c666a30ee99/lean/Conjectures/TriangleLogSaving/Mbr18.lean) | 脉冲、调制与固定阶读数分离 | [Windows.lean](../TriangleMoments/Tools/Windows.lean) 对窗口和三角和定义及基础表达作了改写，统一命名空间并独立抽象能量条件。保留 Apache-2.0 来源说明 |
| [JT08 · jinyouzhi · d0984614ae](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d0984614ae9f9a5a9078f6b34a23bfa0c22ff21e/lean/Conjectures/TriangleLogSaving/Jt08.lean) | 在同一对信号上兼顾固定阶近似、三角和差及两组约束 | [Model.lean](../TriangleMoments/Model.lean) 将题面的共同常数固定为 256，拆出窗口谓词，构造新的观测与决策问题 |

研究台题面记录中的出题账号为 Amaori。仓库按该信号模型组织。换成固定网格、要求一对信号在**所有阶和所有滞后**有完全相同的整数记录、求最坏情况最优误差，需要额外的上下界证明。仓库内的 Lean 模块只直接依赖 Mathlib 和同一项目的模块，无须导入站点证明。预印本第 29 至 30 节列出了相关先行工作。

本项目研究在固定网格上同时舍入所有读数的极小极大误差。高精度部分引入真实舍入下的两点检验、通过奇数滞后和生成函数得到的仿射下界，以及在每条滞后保持样本数时的选阶问题。详见[预印本](../paper/precision.pdf)。公开的 JT08 裁决仅覆盖原题。

32 点实例的阶数由 [search32.py](../scripts/search32.py) 搜索，整数系数由 [design32.py](../design32.py) 重新求解并导出为 [Table32.lean](../TriangleMoments/High/Table32.lean)。Lean 内核验证表中等式和误差界。Python 搜索过程及实现仅经过测试。

## 来源和许可

- [Apache 2.0 许可全文](APACHE-2.0.txt)适用于取自上游的部分，原有贡献与修改说明保留于相关文件。详见[仓库权利说明](../../RIGHTS.md)。
- 本项目的数学研究、形式化和文字撰写均有 OpenAI Codex 深度参与。预印本未经同行评审。这里不主张学术优先权。
