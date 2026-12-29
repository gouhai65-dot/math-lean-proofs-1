# 先例与贡献的边界 · Prior work and scope

The root-transfer argument and the normalization of mixed curves have a direct predecessor in Henriksson, Theorem 1 and Lemma 4. We credit that result and supply separate proofs and formalizations. The closest predecessors of the later results are listed here. No row claims priority. The [source register](SOURCES.md) pairs each key with its full title, authors, date, link, version and the result used. [Statements](INDEX.md) and [logical dependencies](DEPENDENCIES.md) are indexed separately.

## 读法和检索边界

截至 2026 年 12 月 29 日。A 表示已有同一公开结论，B 表示直接推论，C 表示与已有结果密切相关、仍需给出实质步骤，D 表示在所核文献中尚未定位相同强度的陈述，E 表示资料不足，F 表示现有结论的证明或形式化增量。复合标记分别对应前人成分和本文推进。D 不证明优先权。作者、题名、版本和固定链接依[来源表](SOURCES.md)同名键，可核对[原始书目](../../papers/liouvillian/references.bib)。论文中的定理号和问题号均以所指版本为准。

检索从 Liouvillian 数、隐式初等数、闭式数、指数图、有限秩、预维数和强嵌入出发，回溯作者稿与期刊，追踪被引记录及不同题名的存档。对谱问题另查半整数阶零点、正切根和水波方程。对后半篇另按临界带、共零点、稀疏公因式、环面异常交和插值降秩检索。使用 arXiv、Zenodo、原刊和作者页面、zbMATH、Crossref、OpenAlex、公开代码与讨论，未假定可完整访问付费全文或覆盖所有数据库。

- Joseph Fels Ritt 的 [1948 年专著](https://books.google.com/books/about/Integration_in_Finite_Terms.html?id=Qr8gAAAAMAAJ) 第 60 页和问题背景据 [Chow](https://doi.org/10.1080/00029890.1999.12005066) 第 442–443 页。函数反演和给定特殊值可否通过有限塔取得是两个量词。
- [Lin](https://www.jstor.org/stable/43836165) 的原文仅核到书目及 [Chow](https://doi.org/10.1080/00029890.1999.12005066) 定理 1 的明确转述。在 SC 下，一个不可约、两变量都出现的代数系数混合方程的非零根不在 $L$，归于 Lin。Lin 论文内是否有更强的多根引理暂列 E。[Chow](https://doi.org/10.1080/00029890.1999.12005066) 推论 1 在 SC 下把 $E$ 的代数部分刻画为根式可解数，故不能默认 $E$ 含全部代数数。$L$ 本身按定义包含它们。
- [Hen](https://doi.org/10.5281/zenodo.25138081) 的 Zenodo 元数据只有 *roots*。沿引文找到 [Roots-v1.pdf](https://zenodo.org/records/25138081/files/Roots-v1.pdf) 后，已将引理 2 从早期的 C 改列 A/B。该稿首页说明生成及待核验状态。公开先例与其证明接受程度分开。[Chen](https://doi.org/10.5281/zenodo.25453093)、[ChenRoots](https://doi.org/10.5281/zenodo.25436024) 和 [ChenPerm](https://doi.org/10.5281/zenodo.25436031) 依同一合集各篇的实际编号。
- 指数域的强性及闭包另核对 Aslanyan、Henderson、Kamsma、Kirby 的 [Independence relations for exponential fields，2023 年版](https://arxiv.org/pdf/2211.03071)（AHKK）。定义 3.16–3.18、引理 3.19、命题 6.2 涉及保核强扩张与强独立。本文只在固定复指数域内使用相应比较。引理 3.22 所需的核条件不能任意省略。
- [Ax](https://doi.org/10.2307/1970774) 定理 3 处理微分域。[BK](https://doi.org/10.2140/ant.2018.12.493) 的 §4 和事实 11.3、定理 11.4 处理强扩张及异常交。[KirbyEA](https://doi.org/10.1112/blms/bdq044) 的 §3、定理 6.3 证明与事实 6.4 给出指数代数闭包与微分工具。它们在论证中的位置与数值 SC 各自分明。数值输入的作者与复现边界见[上游核验](DEPENDENCIES.md)。

## 逐组对照

|组|判定|直接先例、假设与具体差异|
|---|---|---|
|T1|F|正根的区间编号和 Euler 公式是初等事实。[Rafiq 2026](https://doi.org/10.5281/zenodo.25509913) 命题 2、推论 4 已用同一代换。Lean 显式处理除零语义、存在、唯一及全部正根。|
|T2|B/F|[Steinerberger 2015，§2.2](https://arxiv.org/pdf/1410.0588#page=6) 无条件处理两根之比。[BKKP](https://arxiv.org/abs/2610.28477v1) 命题 8.2 在 SC 下取阶参数 1，[ChenPerm](https://doi.org/10.5281/zenodo.25436031) 引理 2.1 取 Cayley 函数，均覆盖相应无关性。本文另作无求导的多项式特化。|
|T3|B/F|[Chow](https://doi.org/10.1080/00029890.1999.12005066) 的 Division 和 Reduction 引理用于指数对数塔。[Hen](https://doi.org/10.5281/zenodo.25138081) 引理 4 的证明用混合闭包，[Chen](https://doi.org/10.5281/zenodo.25453093) 第二篇引理 1.2、1.4、1.5 处理有限取等基。本文形式化有向覆盖、重放任意塔和严格步。|
|T4|A/B/F|[Hen](https://doi.org/10.5281/zenodo.25138081) 引理 4 已给出混合曲线迁移，包括乘法单项式步骤。有理函数是特例，逐点双向代数落在混合曲线上。有限整组双向代数直接沿用两列各自独立的论证。|
|T5|B/F|[Hen](https://doi.org/10.5281/zenodo.25138081) 定理 1 取次数比 1，推论 5 的证明容许先放入其余有限个代表。无限指标由有限支撑得到。全体正根、相对命题、可数超越次数分别核验。|
|T6|A/B/F|[ChenRoots](https://doi.org/10.5281/zenodo.25436024) 定理 1.1、1.2 在代数数上分类。[Hen](https://doi.org/10.5281/zenodo.25138081) 定理 1 已在 $L$ 上给归一化正负类，其引理 2–3、命题 6、定理 7 还涉及中心及有限检验。本文提供全族 Lean 判据。|
|T7|A/B/F|[Hen](https://doi.org/10.5281/zenodo.25138081) 定理 1 明述关系理想。按有理方向选基立刻给秩。线性生成元及有限变量后果分别进入 Lean。|
|T8|B/C/F|[Hen](https://doi.org/10.5281/zenodo.25138081) 引理 4、推论 5 的有限基与 AHKK 命题 6.2 给强独立的直接路线。这里显式计算两个都容许全部 exp、log 的闭包之交，并给出相对仿射关系及任意子族的形式证明。对一般强域的扩展另见 G1。|
|T9|B/C/F|[Chen](https://doi.org/10.5281/zenodo.25453093) 第二篇定理 6.1 容许非零代数数的非零对数作斜率。取 $c=xu$，$1/x=e^{-c/x}$ 落在长度一的周期中，纯值结论为 B。5.3 同时放入全部配对代表，逐项选值或见证，控制唯一性和相对闭包。|
|G1|C/D|[KirbyFP](https://doi.org/10.2140/ant.2013.7.943) 命题 5.6、引理 5.9、定理 5.10 及紧后讨论已有简单层和依赖偏序，§9 已论及最小支持。[Droste](https://doi.org/10.1063/1.2147607) 定理 2.1 给抽象的有限过去偏序。1.1 在实际复指数域实现全部有限严格前驱集及所有基、目标共用的有理矩阵成本表，含反向实现。|
|G2|C/D|[Chen](https://doi.org/10.5281/zenodo.25453093) 第二篇定义 4.1、定理 4.2 研究串行元数。[Richardson](https://doi.org/10.1006/jsco.1997.0157) §5 定理 1 在 SC 下判零，[Richardson95](https://doi.org/10.1145/220346.220360) §2.6 在充分精度下恢复关系。9.1 同时给日程门槛和正实取等，12.2 对给定隔离链给完备关系的先验控制。|
|G3|C/D|[KirbyEA](https://doi.org/10.1112/blms/bdq044) 的微分独立性、[IK](https://doi.org/10.2140/pjm.2022.316.131) 定理 5.8 的基本有点代数和无重条件、[NS](https://doi.org/10.1016/j.jpaa.2006.04.003) 命题 2.2 后的分裂表示分别作比较。这里从临界商推出单因子约束，分离两张秩表并同时实现。28.1 还要求相对泛性和取等。|
|G4|C/D|[BK](https://doi.org/10.2140/ant.2018.12.493) 引理 4.5、4.7、4.8、4.12 与 [KirbyEA](https://doi.org/10.1112/blms/bdq044) 给强包和拟阵基础。29.6–29.10 比较在同一横截片上各日程的例外集、秩损失与缺口实现。局部横截和底域要求不可省略。|
|G5|A/C/D|31.1 明引 [VL](https://doi.org/10.5281/zenodo.25364469) 定理 A，30.1 亦为 [OAIReg](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-higher-dimensional-Erdos-distinct-distances-conjecture-September-23-2026/build/sections/polynomial.tex#L457-L475) 引理 3.8 的单分量情形。[Zeng](https://github.com/ZiconMiyonowiki/seac-endpoints/blob/1452299e5a5f95953f8be83c75a67fe1f6206a8e/SEAC-en.tex) 定理 1.1、推论 1.2、§7 有端点与步长二，[Chandler](https://doi.org/10.5281/zenodo.25343315) 定理 1.1 有三变量无穷性。30.2 给短字符的有效锐界，32.1 推进到步长三和指定基上的强泛性。37.4 处理加法像二维的严格情形，单凭它不保证存在。|
|G6|C/D|[Hen](https://doi.org/10.5281/zenodo.25138081) 定理 7 是单曲线根集判别。[Hils](https://doi.org/10.1112/jlms/jdr039) 引理 4.6 处理有界行列式。13–16 节对多坐标对应、窗口中的联合秩、带标签根集及二元同跨度刚性需要另证，有乘法自由、稳定子或明确标签限制。|
|A1|C/D|[AKM](https://doi.org/10.1093/imrn/rnab340) 定理 5.1 给加法投影支配时的存在及稠密性。[VL](https://doi.org/10.5281/zenodo.25364469) 定理 A 处理零秩。3.1 量化泛解所在格胞。4.1 独立于 SC 的部分计全部孤立解，包括投影不支配时主项为零的情形。|
|A2|C|[HW](https://doi.org/10.1007/s40315-020-00336-7) 定理 2.1 及式 (2.4)，[HITW](https://doi.org/10.1112/blms.12719) 式 (3.10)、例 3.6、[问题 2](https://arxiv.org/pdf/2202.01574#page=17)。[Dickson](https://doi.org/10.5486/PMD.1964.11.1-4.33) 已有一次情形。乘积例是原先例。17.1 的增量是每一条带的不积分计重上界达到 $O(R^{q-p})$，与每个参数对的下界障碍相合。|
|A3|C/D|[LiZeros](https://arxiv.org/abs/2611.12670v1) 定理 1.4 对微分方程初值有例外锥，给径向指数和角向高斯分布。18.1–18.2 对指定嵌套和直接计数并解析周期相位。18.3 的全族独立另有 SC 和标签条件。|
|A4|C/D|[Khov](https://www.math.utoronto.ca/askold/1981-CR%20Acad%20Sc%20Paris-292-french.pdf) 推论 1、[BY](https://www.math.u-bordeaux.fr/~ayger/exp-pol.pdf) 命题 1.1 与注 1.1 给实频全空间界，[Sop](https://doi.org/10.17323/1609-4514-2006-6-1-153-168) 定理 5.2 有谱和区域条件，[Kaz](https://arxiv.org/abs/2601.01458v3) §4.2 考察系数平均。此处按相位像维数、真闭集及各边长给界，分开固定方程的平均、逐平移存在和可见性。|
|A5|C/D|[Chandler](https://doi.org/10.5281/zenodo.25343315) 命题 3.2、§§4–7 提供三变量的条带与相位校正，[Kaz](https://arxiv.org/abs/2601.01458v3) §4.2 为另一种平均。25–26 节有不等尺度、多端、实剪切、对数切片及定量尾部假设，不能从平均公式直接换到任意给定平移。|
|A6|C/D|[AKM](https://doi.org/10.1093/imrn/rnab340) [猜想 1.1](https://arxiv.org/pdf/2105.12679#page=2) 问自由旋转簇的指数图点存在，定理 5.1 处理加法支配。[HSWW](https://arxiv.org/abs/2606.10817v2) §8 对比拓扑投影。40.1 给曲面充分条件，40.4–40.5 在特定多项式图上逐平移取得定量下界，未覆盖所有加法曲面。|
|A7|B/C|[HITW](https://doi.org/10.1112/blms.12719) [问题 1](https://arxiv.org/pdf/2202.01574#page=13)。SC 下定性有限性由反射与 [DMT14](https://doi.org/10.4171/CMH/328) 定理 5.7 连同因式分解归约推出，另见 [DE26](https://arxiv.org/abs/2611.11404v2) 定理 6.7 及 [Yao26](https://arxiv.org/abs/2612.14963v1) 定理 1.3、1.6。41.1 用每次增秩的损失和 [ESS](https://doi.org/10.2307/3062133) 定理 1.1 得到只看项数的显式界。|
|N1|C/D|[ASZ](https://doi.org/10.1007/s00209-017-1860-9) 定理 2.3、注 2.4、§3 允许挠平移，约束定义域绝对次数。[Delsinne](https://doi.org/10.24033/asens.2114) 定理 1.6 给阿贝尔相对次数下界。沿用 [Ge](https://hexagonmath.org/2611.01093v1) 工作稿 §§2–5 的方法，重证所用部分。34.1 同时让方向、系数和旧群有理幂沿曲线变化，保留商纤维维数和乘法独立性。|
|N2|C/D|[ALS15](https://doi.org/10.1007/s10208-014-9207-y) 定理 4.3 研究固定稀疏输入的算法，[AAS25](https://arxiv.org/abs/2502.10549v2) 定理 1.2 给整系数短关系，[ASZ](https://doi.org/10.1007/s00209-017-1860-9) 涵盖部分低高度特例。37–38 节保留参数及每纤维余维，处理非挠平移、群外根与精确重数。固定参数和低高度的重叠不列作独立推进。|
|N3|C/D|[Laurent84](https://doi.org/10.1007/BF01388597) 的有限秩交、[BGT](https://doi.org/10.1353/ajm.2010.a404144) 定理 1.3 的 étale 轨道以及 [BDN](https://doi.org/10.4171/LEM/66-1/2-9) 命题 3.2 的取值最大公因数周期性分别解释部分机制。39.2、39.4、39.7 同时计公根和每个重数层，允许指定有理函数相位和满足阈值的大扰动。|
|N4|C|[BP](https://doi.org/10.1002/mana.200810159) [猜想 1.2](https://arxiv.org/pdf/0711.1487#page=5) 及引理 1.1 已含三指数，[CZrank](https://doi.org/10.1002/mana.200810300) 与其附录给四指数、互素、模长大于一的有限性。[ASZ](https://doi.org/10.1007/s00209-017-1860-9) 定理 6.1 处理非挠降维。41.2 对两族全体非零复数给渐近充要判据，且可逐项任取单位根。41.3 对一般多项式路径给周期性，未证明异常全消失。|
|N5|B/C|[MBLambert](https://arxiv.org/abs/1408.3999v2) §2 提供广义反演，[MOQuad](https://mathoverflow.net/questions/217499/solution-to-ax2ex-b-with-lambert-w-function/217536) 与 [MSETan](https://math.stackexchange.com/questions/442332/express-solutions-of-equation-tan-x-x-in-closed-form) 提出具体问题。[Chen](https://doi.org/10.5281/zenodo.25453093) 第二篇定理 11.2 处理 $z(e^z+r)=f$，参数为非零代数数。41.4 沿用命题 11.3、§11.4 的首次进入和除子方法，精确数约分后不同有限零极点，并允许预给其余方向。|
|N6|C|[DLMF](https://dlmf.nist.gov/10) §§10.47、10.49、10.51 的递推及 [BKKP](https://arxiv.org/abs/2610.28477v1) 命题 8.2 的低阶独立性与 [Chen](https://doi.org/10.5281/zenodo.25453093) 第二篇 §11 的普通反演背景。41.6 用波解零点单性给出每一阶的准确反演上限，正切和球 Bessel 两族各自允许预给其他正根。|
|F1|F|[BDN](https://doi.org/10.4171/LEM/66-1/2-9) 命题 3.2 为互素多项式取值的最大公因数周期性。给定字符系统仍需相位相容、除公因子与分剩余类计数。形式化只核验这些算术步骤，不把全部几何归约并入。|

上述 A、B 同样值得核验。少数原文只核实书目、作者转述或部分证明的位置，详列于[版本和具体位置](SOURCES.md)。这些未核全文的来源不承担文献排他性论断。
