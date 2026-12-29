# Open boundaries and checks · 复核与未决范围

[Article](../../papers/liouvillian/en.pdf) · [中文稿](../../papers/liouvillian/zh.pdf) · [Results](THEOREMS.md) · [Prior work](ORIGINALITY.md) · [Dependencies](DEPENDENCIES.md)

## What remains open here

- **Interpolation.** Corollary 41.2 proves two asymptotic families of [Bolognesi–Pirola, Conjecture 1.2](https://arxiv.org/pdf/0711.1487#page=5). In the polynomial family the threshold depends on the fixed polynomials. In the ratio family the exceptional ratios form a finite set. No effective threshold is given. For general polynomial paths, eventual periodicity of the presence of an exceptional root does not force an empty exceptional set. A precise next question is whether any residue class can support exceptional roots indefinitely when all twists are one.
- **Vertical lines.** In Theorem 41.1 the real frequencies after normalization are rationally independent and all coefficients are nonzero. For $m+1$ terms the lower bound $m$ and the explicit upper bound agree for three terms after using the special sharp estimate. It remains to determine the optimum for four or more terms. With commensurable frequencies, a single periodic family can preclude any bound.
- **Strong genericity.** A theorem that forces every point off an exceptional set to be generic cannot provide existence by itself. For the two-dimensional additive image in 37.4, a missing step in general is to construct graph points avoiding that set. The cup product and moving polynomial graph criteria in Section 40 give sufficient conditions. Example 40.2 prevents simply dropping the topological hypotheses. The full [exponential-algebraic closedness conjecture](https://arxiv.org/pdf/2105.12679#page=2) is outside these conclusions.
- **Formula size.** Theorem 41.4 optimizes the maximum number of distinct finite zeros and poles in one permitted rational inversion, after cancellation. The total number of inversions, total degrees, or the use of arbitrary special functions are different questions. In particular a representation using a generalized Lambert inverse can coexist with the exclusion of ordinary Lambert $W$.
- **Formal coverage.** Closing the numerical input still leaves the new strip estimates, arbitrary geometric realizations, height reductions, surface arguments and Section 41 as written proofs. A separate task is to formalize the rank-drop locus with the torsion twists, including every minor and the exceptional parameter fibers. The checker for one prescribed character system begins after this reduction.

## 边界检查

|容易放宽的条件|具体检验|
|---|---|
|把零预维数当成充分条件|$2\pi i$ 的图只有一个超越方向，却已在 $L$ 中。第 2 节还要检查是否有已知端点。|
|相交时忽略有理方向|若 $z$ 是非零配对点，则 $\mathcal L(z)=\mathcal L(-z)$。两个种子集不交仍可能生成同一域。见 5.1。|
|把有理比例判据用在不相同的坐标|正切与双曲正切方程的指数自变量能相同。$x^x$ 要量化对数见证。有理值 2 的实对数在 $L$ 中。|
|把多步可达性当成对称关系|有限图空间的依赖可有严格前驱。取第 7 节实现的两节点链，对应上节点的主下集包含下节点，反向一般不成立。需指定允许操作和基域。|
|把串行宽度换成一批变量数|10.1 只约束逐个简单因子的大小。1.1 还含矩阵秩项。9.1 和 9.4 中一般见证与限定有向图见证的最小成本不同。|
|把给定隔离链改为任意公式|12.2 的末端盒必须已保证隔离一个解，逐步有限纤维条件也必须成立。没有得到任意常数的无条件通用判别程序。|
|把带内计重改为只计不同根|例 3.6 的二次乘积在每个正整数有两个因子的零点。去重后一次项会消失。17.1 的锐性论证依赖计重。|
|把相位平均直接读成逐平移结果|第 22 节另需跟踪、可见性和局部化。26.7 中切边给出 $R\sqrt{\log R}$ 量级，忽略边界会漏项。|
|删去公因子结论中的高度门槛|39.6 取 $m=2^k$、$b=m^m$，代入 $X=m$ 命中原先无固定部分的两式。相应的单式还能产生二重根。|
|把移动参数的逐项扭转解释成任意复杂系数的周期性|41.2 的充要条件允许逐项任意单位根。41.3 的计数结论有自己的参数条件。一般不能把无规律的任意序列当成周期输入。|

## 内部复核的范围

L4 表示在原证明以外有分开进行的推导或反查，仍属项目内部工作。预印稿使用了 AI 辅助，尚无外部同行评议。若同组内某个附带例子没有单列复核，应依正文按书面证明阅读。

- A2 检查带边上的主项、无穷远处亚纯系数、坏半径回填、正负两侧及 $q=p$ 的有界余项，另对照原问题的未积分计数约定。
- A5 检查尺度最短边、尾部一致性、实剪切、端点切片及删集。A6 另查杯积的非零要求、五维反例中的投影，以及多项式图构造的秩与单性。
- A7 检查反射后方程的余维、扩频后因式分解、最小子和、逐次增秩的费用和三项退化三角形。
- N1–N3 交叉核查高度上下界、两种格指数、固定群根与群外根、特化的有效纤维、余维和重数分层。第 34 节的相对维数结论保留乘法独立性。
- N4 单独检验最大子式、固定比例和多项式方向、全零列、一项错相位及零节点。N5 单独跟踪每一步的系数域、首次进入、约分、相反方向和普通 $W$ 允许的分支。N6 的联合取根范围从严列为 L3。
- 计算检查只对实现和有限实例提供证据。[精确测试](../../verification/test_liouvillian.py)没有用浮点误差替代一般证明。
