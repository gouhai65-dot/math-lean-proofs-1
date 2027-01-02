# 数论与分形

[English](README.md) · [定理与边界](RESULTS.md) · [Lean 验证范围](FORMALIZATION.md) · [复现说明](docs/reproduce.md)

## aiXiv 预印本

匿名署名 · Arithmetic and Fractals 项目。[分篇论文与复核材料](publications/INDEX.md) · [固定版本](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications)。

项目发起人确定研究方向，数学工作与论文写作由 OpenAI Codex 和 GPT 完成。平台检查和目录收录分别记录。尚无独立人工审稿记录。

- [aiXiv:2701.01297v2](https://aixiv.online/abs/2701.01297) · Fixed ratios of positive Bessel zeros · [PDF](https://aixiv.online/pdf/2701.01297) · [复现说明](publications/bessel-phases/README.md)
- [aiXiv:2701.01305v2](https://aixiv.online/abs/2701.01305) · A sharp remainder for zeros of exponential polynomials in a single critical strip · [PDF](https://aixiv.online/pdf/2701.01305) · [复现说明](publications/critical-strip/README.md)
- [aiXiv:2701.01309v1](https://aixiv.online/abs/2701.01309) · Unbounded angular densities of planar digit measures · [PDF](https://aixiv.online/pdf/2701.01309) · [复现说明](publications/digit-observers/README.md)
- [aiXiv:2701.01315v2](https://aixiv.online/abs/2701.01315) · Dyadic cells hit by moving semicircles with a prescribed error budget · [PDF](https://aixiv.online/pdf/2701.01315) · [复现说明](publications/moving-arcs/README.md)
- [aiXiv:2701.01317v1](https://aixiv.online/abs/2701.01317) · Divisor constraints on rational exponential inversions · [PDF](https://aixiv.online/pdf/2701.01317) · [复现说明](publications/rational-inversions/README.md)
- [aiXiv:2701.01320v1](https://aixiv.online/abs/2701.01320) · Sharp boundary terms for Roman domination on cylindrical grids · [PDF](https://aixiv.online/pdf/2701.01320) · [复现说明](publications/roman-cylinders/README.md)
- [aiXiv:2701.01326v1](https://aixiv.online/abs/2701.01326) · Short characters on subvarieties of algebraic tori · [PDF](https://aixiv.online/pdf/2701.01326) · [复现说明](publications/short-characters/README.md)
- [aiXiv:2701.01329v1](https://aixiv.online/abs/2701.01329) · The minimum width of exponential systems for zeros with algebraic frequencies · [PDF](https://aixiv.online/pdf/2701.01329) · [复现说明](publications/slope-width/README.md)

本项目收录指数方程组与 Liouvillian 闭包、Riccati 方程与贝塞尔零点、回文数狄利克雷级数、椭圆周长、圆柱图的罗马支配、半阶约数和的正负增长、Flint–Hills 级数、有理逼近、幂和极值、有限轨道检验、三角和大值、径向极限与数字测度投影的双语预印稿。每篇都写明假设、证明和适用边界。可由 Lean 核查的部分见[形式化说明](FORMALIZATION.md)。

## 已知其余正根，能用普通 Lambert $W$ 找回 $\tan x=x$ 的一个正根吗？

[**Liouvillian 数域上的代数无关性与指数方程组的求解成本**](papers/liouvillian/zh.pdf) · [English paper](papers/liouvillian/en.pdf) · [双语源稿](papers/liouvillian/article.inc) · [书目](papers/liouvillian/references.bib) · [正切根的 Lean 证明](lean/ExactResults/LiouvillianTangentRoots.lean) · [专题指南](docs/liouvillian.md)

给出其余所有正根，允许四则运算、代数邻接、指数、所有对数支以及任意有限次普通 Lambert $W$ 求值。在数值 Schanuel 不等式下，缺失的正根在这样得到的域上仍然超越。进一步允许解 $e^w=S(w)$，论文给出每步所需有理函数 $S$ 的不同有限零极点总数的精确门槛。

无需上述数值输入，论文还证明了指数多项式在一条临界带中的最优余项，给出 Bolognesi–Pirola 插值猜想的两族渐近解答。例如，对所有充分大的正整数 $m$，若一个次数至多二的多项式在 $0,1,m,m^2,m^2+1$ 上与 $z^t$ 相同，且复数 $z$ 非零，则 $z=1$。

[原证明复核](docs/liouvillian/AUDIT.md)与[文献对照](docs/liouvillian/ORIGINALITY.md)列明根问题的先例。普通闭包上的独立性等命题已有 Lean 证明，数值输入由[第二环境](scripts/liouvillian/README.md)接入。普通 $W$ 的加强、临界带估计和插值结论均为书面证明。

## 一个正零点能否恰好是某个正极点的 $\sqrt2$ 倍？

[**单项式 Riccati 方程的特殊点与贝塞尔零点之比**](papers/bessel/zh.pdf) · [English paper](papers/bessel/en.pdf) · [双语源稿](papers/bessel/article.inc) · [书目](papers/bessel/references.bib) · [相位比的 Lean 证明](lean/ExactResults/BesselLattice.lean) · [定理与复验](docs/bessel.md)

对 $f'=x^2+f^2$、$f(0)=0$，答案是否定的。更一般地，设 $d\ge3$ 为整数，取 $f'=x^{d-2}+f^2$ 同一零初值解的任意两个正零点或正极点 $u,v$，则对每个正整数 $q$ 都有 $q^2v^d\ne(q+1)^2u^d$。每个固定的正有理比 $v^d/u^d\ne1$ 至多出现有限次。

论文用相位主部的有理秩给出复代数曲线上的有限性判据，并计算代数横坐标处函数值的超越次数。固定 $d$，若第 9 节的贝塞尔数值猜想成立，则一组有限的特殊横坐标代数无关，当且仅当它们的 $d$ 次幂两两不同。

[四个 Lean 模块](FORMALIZATION.md#monomial-riccati-equations-and-bessel-zeros)中的相位比证明以根的位置界和相位误差估计等为前提。[八项精确测试](verification/test_bessel.py)包括八个正根的有理区间核验。

## 从留数能看出远处两个数字怎样配对吗？

[**回文数狄利克雷级数与数字配对律的恢复**](papers/palindromes/zh.pdf) · [English paper](papers/palindromes/en.pdf) · [双语源稿](papers/palindromes/article.inc) · [书目](papers/palindromes/references.bib) · [Lean](lean/ExactResults/Palindrome.lean) · [示例与核验](docs/palindromes.md)

设进制 $b\ge2$ 为整数。正回文数的狄利克雷级数恰在 $1/2-r+\pi i k/\log b$ 处有 $r+1$ 阶极点，其中 $r\ge0$ 和 $k$ 均为整数。从外向内给镜像数字对编号，把左侧数字复制到右侧，只在第 $2,4,8,\ldots$ 对复制时把零写成一、一写成零。这样一改，每个阈值处的计数最多相差一，直线 $\Re s=-1/2$ 却成了自然边界。

若各镜像对独立地按同一联合分布抽取，两侧边缘分布均匀，落单的中心位独立均匀，则 $\Re s=1/2-q$ 上的普通留数在 $q=1,\ldots,b-1$ 时足以恢复联合分布。若右侧数字由左侧数字经置换得到，只需第一条线。Lean 验证了从端点方程恢复配对表、二阶矩公式以及在给定首项极限下确定极点阶数的步骤。论文给出两种延拓证明。

## 为什么至少需要八个椭圆周长？

[**七个椭圆周长与模函数导数**](papers/seven/zh.pdf) · [English paper](papers/seven/en.pdf) · [双语源稿](papers/seven/article.inc) · [书目](papers/seven/references.bib) · [恢复定理](lean/ExactResults/EllipseSeven.lean) · [外部定理与核查](docs/seven.md)

设半轴为正实代数数，短长轴比有理、互异且小于一。任意七个这样的周长在代数数域上代数无关。极小相关族恰为两个完整四元类的并。证明引用 OpenAI 关于模不变量和前两阶导数的外部定理 `Combined.assembled`，无须另设联合周期下界。文中说明两份外部构建记录的范围和本地形式化的边界。

不依赖该外部定理，Lean 证明了两组八个周长任删一项仍能恢复全部八个完全积分。对于共同平移的函数族，系数允许依赖参数时最少需八项，固定为代数数时最少需十二项。

## 八个椭圆的周长能否满足二次关系？

[**椭圆周长的线性与二次关系**](papers/ellipses/zh.pdf) · [English paper](papers/ellipses/en.pdf) · [双语源稿](papers/ellipses/article.inc) · [参考文献](papers/ellipses/references.bib) · [Lean 证明](lean/ExactResults/EllipseFamily.lean) · [计算程序](docs/ellipses.md)

取半轴依次为 $(4,1),(5,4),(5,3),(9,1)$ 的四个椭圆，记周长为 $A,B,C,D$。它们满足

$$
41AC-25BC+17BD-25AD=576\pi .
$$

再取一组就能消去 $\pi$。Lean 从整圈速度积分出发，证明了整个二参数族的等式。这八个例子的形状互异，由文中的有理轴比定理，八个周长在代数数域上线性无关。前稿把一般多项式分类表述为联合周期下界的推论。上方的新稿单独处理有理形状的最小性。

## 圆柱图的整数下界何时等于最小权重？

[**圆柱图的罗马支配整数下界何时取等？**](papers/cylinders/zh.pdf) · [English paper](papers/cylinders/en.pdf) · [双语源稿](papers/cylinders/article.inc) · [参考文献](papers/cylinders/references.bib) · [Lean 证明](lean/ExactResults/Cylinders.lean)

设圆柱图周长为 $m$，长度为 $n$。恰有两组三元组 $(k,m,n)$ 使 $[k]$ 型罗马支配数等于 $\lfloor (k+1)mn/5\rfloor+1$，即 $(1,3,1)$ 和 $(1,4,2)$。因此双罗马支配数总比这个下界至少大一。这回答了 [Brezovnik 和 Žerovnik 第 5 节的取等问题](https://arxiv.org/html/2603.25191v3#S5)。

在下界 $(k+1)m(n/5+c)$ 中，对所有长度都成立的最优常数是 $1/10$。若只考虑 $n\ge3$，最优常数为 $6/55$。一族四层圆柱的标号随 $k$ 增大逼近第二个常数。Lean 验证了取等分类和两个常数的最优性。第 4 节用书面证明讨论固定长度和带正则因子的笛卡尔积。

## 正部和负部的增长率一定相同吗？

[**二进与不规则取样下半阶约数和的正负增长**](papers/directions/zh.pdf) · [English paper](papers/directions/en.pdf) · [源码](papers/directions/article.inc) · [文献](papers/directions/references.bib)

对正弦系数为 $n\sigma_{-2}(n)$ 的半阶 Riesz 和，沿二幂取样时两个增长指数的较大者为 $R(m)=3(1-2/m)/2$，其中 $m$ 是角的无理性指数。例如 $m=3$ 时，一侧可为 $1/2$，另一侧可为零。对任意预给的 $2^{o(k)}$ 阈值，都可以选取这样的角，使零指数的一侧仍在无穷多个二幂下标 $k$ 处超过阈值。

哪些取样能保证每个无理角的正负两侧都达到 $R(m)$？论文给出充要条件，包含相邻比上界恰好达到临界值 $A\approx1.58606$ 的情形。一个临界取样集就能实现所有可能的指数对。[Lean](FORMALIZATION.md) 已证明较大指数公式和取样判据的充分性。维数及最优性有书面证明。独立有理数计算核验了[两个阈值](docs/ratio.md)及[五个闭区间内的有限符号](docs/signs.zh-CN.md)。

## 在几乎所有点，Flint–Hills 级数值与自变量有什么关系？

[**Flint–Hills 级数值的几乎处处代数无关性**](papers/flint/zh.pdf) · [English paper](papers/flint/en.pdf) · [源码](papers/flint/article.inc) · [文献](papers/flint/references.bib) · [证书说明](docs/flint.md)

对几乎所有实数 $x$，级数 $F(x)=\sum_{n\ge1} n^{-3}\sin^{-2}(\pi n x)$ 收敛，且 $x,F(x)$ 代数无关。[Lean 证明](lean/ExactResults/FHIndependence.lean)适用于预先固定的任意可数实数子域。满足局部平方根模估计的函数无法在正测集上与 $F$ 重合。换成任意更小的正 Hölder 指数，重合集的测度就可以任意接近一。

论文同时处理多组互异的幂次，还用只含一和二的[连分数递推](scripts/binary_cf.py)给出可计算例子。[符号证书](certificates/flint.json)核对其中的有限不等式。这些推广为书面证明。$1/\pi$ 处函数值的无理性仍未解决。

## 什么样的高度限制会产生孤立的逼近指数？

[**移动目标有理逼近中的孤立指数**](papers/quadratic/zh.pdf) · [英文论文](papers/quadratic/en.pdf) · [双语源码](papers/quadratic/article.inc) · [参考文献](papers/quadratic/references.bib)

两列目标按式 (1.2) 的规律趋向 $1\pm\sqrt2$。在每个下标 $n$ 选择既约分数 $p/q$，高度为 $H=\max(|p|,q)$。当 $H=O(n)$ 时，逼近指数的全部极限组成区间 $[0,4]$ 和一个孤立点 $14/3$。只有两族 Pell 解可以产生这个孤立点。论文给出允许它出现的最小高度常数，说明在临界尺度上怎样改变漂移会使它消失。

Lean 验证了整值方程零点的完整分类、逐项高度界、高度展开的二阶系数、误差极限与各族内的临界可达性。完整谱仍为书面证明，其中线性高度上界使用 Siegel 整点定理。

## 三个向量能连续两次相消吗？

[**三个复相位两次采样的最优界**](papers/sector/zh.pdf) · [英文论文](papers/sector/en.pdf) · [双语源码](papers/sector/article.inc) · [参考文献](papers/sector/references.bib)

三个长度为 $a,b,d$ 的向量相加为零。将它们的角度加倍，再把前两个向量一起转动至多四分之一圈。如果此时仍相消，正权比 $b/a$ 最大为 $2$，长度 $1,2,\sqrt3$ 就能达到。

对任意正偶数幂 $N$，论文求出 $a+b+d=1$、$b\ge Ra$ 时两次观测中较大模的最小值，并分类临界点及其以上的所有极小构型。[Lean 最小值定理](lean/ExactResults/SharpGap.lean)允许零权。[三项式构造](lean/ExactResults/Trinomial.lean)给出能取等的整数频率。

## 限制分母时能否同时指定通常无理性指数？

[**受限分母逼近与给定的无理性指数**](papers/exponents/zh.pdf) · [英文论文](papers/exponents/en.pdf) · [双语源码](papers/exponents/article.inc) · [参考文献](papers/exponents/references.bib)

给定有限的 $s\ge 2$，要求有无穷多个分母为 $3^n$ 的既约分数使逼近误差小于 $3^{-ns}$，同时通常无理性指数恰好为 $s$。在 $(0,1)$ 中每个非空开子区间内，所得集合的维数均为 $1/s$，该维数下的豪斯多夫测度为无穷。这给出了 [Eceizabarrena 所问](https://mathoverflow.net/questions/448890/diophantine-approximation-with-restricted-denominators-and-prescribed-irrational)的维数值。

论文对可数族逼近条件给出零或无穷判据，允许逐分母任意指定半径，每个分母保留所有既约分子。[Lean 证明](lean/ExactResults/Determinants.lean)验证了排除过强逼近时的有限计数。测度构造及霍尔德指数应用见论文中的数学证明。

## 移动半圆能命中多少个格子？

[**中文论文**](papers/arcs/zh.pdf) · [英文论文](papers/arcs/en.pdf) · [双语源码](papers/arcs/article.inc) · [文献库](papers/arcs/references.bib) · [证书说明](docs/arcs.md)

在倍角映射连续的 $L$ 个时刻各选一个闭半圆。一个闭二进格中只要有一点通过所需检验，就算该格命中。全检时至多命中 $2L$ 格（$L\ge1$）。若每格可以自行选择一次失误的位置，极值是 $L(L-1)+4$（$L\ge4$）。四步时就能命中全部十六格，统一漏检一项则至多命中十二格。

论文给出任意预算的精确算法、全覆盖的最小预算和弧长放宽后的首次跳跃。[Lean 证明](lean/ExactResults/TolerantArcs.lean)涵盖最优值及闭半圆取等构造。全覆盖预算的渐近估计与正预算下的弧长跳跃有书面证明。

## 两次峰值之间会发生什么？

[**一个 Lambert 级数的径向返回与逃逸**](papers/radial/zh.pdf) · [英文论文](papers/radial/en.pdf) · [双语源码](papers/radial/article.inc) · [文献库](papers/radial/references.bib)

在半径 $\exp(-1/N_k)$ 处采样归一化虚部，要求 $N_k$ 的相邻比保持在 $(1,\infty)$ 的一个紧子区间内。在大于半阶的范围内，能保证每个无理角都有有界子列的阶数，恰为一阶和所有不低于 $11/7$ 的阶。若要求每个部分商无界的角都有趋零子列，则须取一阶或严格高于 $11/7$ 的阶。

在临界阶，若无趋零子列，部分商对数满足量级最优的平方根上界。在可逃逸的两个区间内，论文给出指定无理性指数和下增长率时的 Hausdorff 维数与填充维数。即使达到最快的下增长率，两种维数仍可不同，见例 1.4。

## 哪些尺度能检出大值？

[**平移约数和与二进尺度上的符号判据**](papers/tents/zh.pdf) · [英文论文](papers/tents/en.pdf) · [双语源码](papers/tents/article.inc) · [文献库](papers/tents/references.bib) · [证书说明](docs/tents.md)

考察带约数权 $\sigma_{-2}$、非负窗口和归一化因子 $\sqrt N$ 的有限正弦和。频率取无理数，窗口连续、非零、分段二阶连续可微，弱导数有界变差，支集为非负半轴的紧子集。在 $N=2^k$ 的各尺度上，四个固定相对位置就能检出频率的连分数部分商无界，并在同一批尺度上同时出现正负两号的大值。即使每层重新选择共同平移量和相位，结论仍成立。任意三个位置都不能普遍做到这一点。

固定原点时，论文给出所有采样网格共同适用的严格间距界，并按三角权峰位分类。即使相邻尺度比上极限不超过二的网格中已有反例，单独的二进网格仍可能成功。峰位略偏右时，有整段成功的区间，也有正测度的漏检集。[小型证书](certificates/tents.json)与两套独立程序核验其中的有限不等式和游走计数。

## 一个固定的观察点能看见什么？

把每个坐标写成三进制展开，每一位独立等概率地取 0 或 2。沿有理斜率作线性投影，所得测度有一列不衰减的傅里叶系数。若从任意给定点观察它的方向，角度分布却是绝对连续的。即使观察点就在康托乘积上，去掉这个零质量的点也足够了。区别在于视线的方向会随样本点变化。

[**平面数字测度的非线性像与切片**](papers/projections/zh.pdf) · [英文论文](papers/projections/en.pdf) · [双语源码](papers/projections/article.inc) · [文献库](papers/projections/references.bib)

论文处理平面伯努利数字测度及可用不同整数底数的两个一维数字测度的乘积。同一位的两个坐标可以相关。熵维数大于一时，每个固定中心的距离分布也绝对连续，几乎每个相应条件测度的维数恰好减少一。非等权时，集合切片结论须用典型编码的像，整支集可能给出不同答案。

对 [Yu 猜想 1.3](https://arxiv.org/abs/2309.01298v1) 的平面情形，绝对连续性成立，三个更强的正则性断言一般不成立。量词、反例和外部定理见[结果说明](RESULTS.md)。论文为预印稿，未经过外部同行评议，未主张首创。高维正面断言仍在本文范围之外。

## 复验

从仓库根目录执行。前十三条只需 Python 3.11 或更高版本的标准库，最后一条还要有 [elan](https://github.com/leanprover/elan)、Git 和公开依赖的网络访问。Windows 可将 `python3` 换成 `python`。

```sh
python3 -B scripts/check.py
python3 -B scripts/generate_tents.py --check
python3 -B verification/tents.py
python3 -B scripts/generate_arcs.py --check
python3 -B verification/arcs.py
python3 -B verification/arc_search.py
python3 -B scripts/generate_flint.py --check
python3 -B verification/flint.py
python3 -B scripts/generate_ratio.py --check
python3 -B verification/ratio.py
python3 -B scripts/generate_signs.py --check
python3 -B verification/verify_signs.py
python3 -B -m unittest discover -s verification -v
python3 -B scripts/check_lean.py --cache
```

[复现说明](docs/reproduce.md) 给出 PDF 构建、离线输入、文件校验和发行包的操作方法。[持续集成](.github/workflows/verify.yml) 重新构建证明和中英文论文。

二幂长度上两侧较大指数的公式和两个取样判据的充分性均有 Lean 证明。Flint–Hills 级数的经典幂次有完整的度量代数无关性形式证明，多参数情形有书面证明。主投影与切片定理有书面证明，采用 Shmerkin 已发表的两条维数定理。Pell 例外族及其误差极限、三相的精确间隔与取等条件、位置几何最小数、闭路组合原理及部分反例论证有独立 Lean 证明。径向返回的序列估计在显式上界假设下完成了形式化。逐项范围见[形式化说明](FORMALIZATION.md)。正面投影定理不依赖数值实验。

本文以 Arithmetic and Fractals 为项目署名。人工智能参与了数学推导、写作和核验。另见[引用元数据](CITATION.cff)、[版本记录](CHANGELOG.md)及[权利说明](NOTICE.md)。
