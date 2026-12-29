# 主要结果与适用范围 · Results and hypotheses

[English article](../../papers/liouvillian/en.pdf) · [中文全文](../../papers/liouvillian/zh.pdf) · [逐条双语索引](INDEX.md) · [机器清单](RESULTS.json) · [逻辑依赖](DEPENDENCIES.md) · [原证明复核](AUDIT.md)

The index links all 178 numbered statements, examples and remarks to **both PDFs and the exact source lines**. The section assumptions, referenced formulas and definitions are part of the statements. The following groups are a reading guide. The module references identify particular Lean signatures. A reference to a component of a paper argument certifies only that component.

## 如何读表

- U 表示独立于数值 Schanuel 不等式。SC 表示用到这条不等式，已另行接入上游证明。M 组兼有两种结论。各项仍以正文的数学假设为准。
- L3 有完整书面证明。L4 另有分开进行的项目内复核，范围见[复核与边界](OPEN_PROBLEMS.md)。L5 只给实际编译的 Lean 命题。文献归属按[对照表](ORIGINALITY.md)另计。
- 短名 `M.t` 对应发行版 `ExactResults.LiouvillianM.t`。本地开发版按模块 `Schanuel.M` 组织，在命名空间 `Liouvillian` 中。无 Lean 项的整组仅有纸面证明。
- 分组涵盖 42 节中的多条相互依赖结论。第 35、36 节给出 34.1 的证明，第 42 节说明核验范围。这些分组与条目数均不表示独立新定理的数量。

## 数值核心

取 $k=\overline{\mathbb Q}\subset\mathbb C$，$\mathcal L(A)$ 为含 $A$ 的最小代数闭复子域，要求对指数和非零元素的**全部**对数封闭。写 $L=\mathcal L(\varnothing)$，$E$ 为去掉代数闭要求所得的域，$\operatorname{ac}$ 为复数内的相对代数闭包，尖括号为有理线性张成。

若 $\operatorname{ac}(z)=\operatorname{ac}(e^z)$，称 $z$ 为配对点。令 $U,W$ 分别由任意两族配对点张成。在 SC 下，定理 5.1 给出

$$
\operatorname{trdeg}_{\mathcal L(W)}\mathcal L(W)(U)
=\dim_{\mathbb Q}\big((U+W)/W\big),\qquad
\mathcal L(U)\cap\mathcal L(W)=\mathcal L(U\cap W).
$$

两域在交上**线性无交**。第一式中的维数指商空间的维数。以第一族为自变量，全部关系理想由取值落在 $W$ 的有理线性式减去其取值生成。通常的域邻接与取 $\mathcal L$ 闭包是不同运算。把 $U\cap W$ 换成生成集合的交会出错，例如 $\{z\}$ 和 $\{-z\}$。

对 $k$ 上不可约且两边次数均为正的 $P_i(X,Y)$，取 $P_i(z_i,e^{z_i})=0$、$z_i\ne0$，令 $h_i=\deg_X P_i/\deg_Y P_i$。推论 5.2 的充要判据为 $(z_i/h_i)^2$ 两两不同。在同一曲线上只可能出现正负对，出现的充要条件是环面内的反演对称。该判据也处理不同曲线上的有理倍数。单条曲线的系数可以在 $k$ 中任取，不能简单放宽到任意 $L$ 系数。

## 日常形式的推论

1. **插值。** 固定 $N\ge3$，在 $0,1,m,\ldots,m^{N-2},h(m)$ 上插值 $t\mapsto z^t$，其中 $z\in\mathbb C^\times$，$h\in\mathbb Z[m]$ 最终为正并与其余指数不同。对所有充分大的正整数 $m$，能用次数至多 $N-2$ 的复多项式插值，当且仅当 $z=1$。这是推论 41.2 的特例，因非零节点有一个是 1。更一般的两族、逐项任意单位根扰动及最终周期性见 41.2–41.3。无须 SC，未给出统一可算起点。
2. **带内零点。** 取 $(e^{2\pi i z^2}-1)(e^{2\pi i z}-1)$。沿正实射线取正文的小角带，半径 $R$ 内计重有 $R^2+R+O(1)$ 个零点。平方项的正根是 $\sqrt j$，另一因子贡献正整数，相遇时要数两次。定理 17.1 证明一般的最优误差阶。无须 SC。
3. **两个方程。** 取 $D\ge2$，$\alpha,\beta,\gamma,\delta$ 是任意非零复数。方程 $\alpha e^x+\beta e^y=1$、$\gamma e^{x^D}+\delta e^{y^D}=1$ 在 40.4 所规定的两种尺度上有 $\gg R^{1+1/D}$ 个不同单解。数量结论无须 SC。40.5 还允许一般多项式 $P,Q$，条件为 $x,y,P,Q$ 模常数有理无关且最高次数 $D\ge2$。对纯幂，使用 SC 可再要求每个选出的点在指定域上满足四个量的代数无关性。
4. **普通 Lambert $W$ 的限制。** 在 SC 下拿走 $\tan x=x$ 的任一正根，即使把其余全部正根给出，任意有限次普通运算和任意分支的普通 $W$ 都无法还原缺失的根。对 $(A+x^2)e^x=B$ 的互异非零根也成立，$A,B\in k^\times$ 固定。普通运算包括代数邻接、指数及所有合法对数。41.4 中一步额外操作解 $e^w=S(w)$，按约分后有限平面上不同零点与极点的总个数设上限。成本按**单步上限**计算，允许任意有限多步。41.6 给出每一层的实例。
5. **竖线。** 对 $m+1\ge3$ 项的指数和，提出最小频率的指数因子后，其余 $m$ 个实频率须有理无关，所有系数非零。41.1 在 SC 下给出只依赖 $m$ 的显式界。对三项，无条件最佳界为两个不同零点。仅有互异实频率时，周期例可有无穷多零点。

## 方程对照表

下表使用 SC 和第 5 节的 5.1–5.3。所有有理函数与多项式均非常值且系数在 $k$ 中，输入避开极点。除特别注明外，删去零根并按实际数值去重。令 $Y=e^z$，二次式取含该点的不可约因子。

**每行的共同推论**为单根在 $L$ 上超越，因而在 $\mathbb Q$ 上超越且不属于 $L$ 或 $E$。经判据保留的族在 $L$ 上代数无关，故在 $k$、$\mathbb Q$ 上均代数无关、线性无关。任一子族在其余族的 $\mathcal L$ 闭包上仍代数无关。跨行合并须重新检查 $z$ 的方向。各自乘非零代数常数保持代数无关和普通闭包，有理秩公式应先用 $z$。自幂用 5.3。特征值的平方变换需要两向代数性。

|方程|参数或方程|选根与例外|
|---|---|---|
|$\tan x=x$|$z=2ix$，$(2-z)Y=2+z$|全体正根，或每对相反根取一个|
|$\tan x=x^2$|$z=2ix$，$(1-ix^2)Y=1+ix^2$|没有非零相反对|
|$\tan x=R(x)$|$z=2ix$，$(1-iR)Y=1+iR$|检查 $R$ 的奇对称性，或用 5.2|
|$\sin x=x$|$z=ix$，$Y^2-2ixY-1=0$|相反对取一|
|$\cos x=x$|$z=ix$，$Y^2-2xY+1=0$|不同根全取|
|$e^x=x$|$z=x$，$Y=x$|不同根全取|
|$e^x=P(x)$|$z=x$，$Y=P(x)$|非常值多项式没有反演对称|
|$xe^x=a$|$z=x$，$xY=a$|$a\in k^\times$，零目标只有零根|
|Lambert $W$ 分支|上行的所有实际取值|所有非零代数目标可合并。相反值将给出 $ab=-x^2$|
|$x^x=a$|$e^u=x$，$e^{xu}=a\in k^\times$|删去有理值。非有理值的见证唯一，每个值在 $x,u$ 中选一，与配对代表联合。零目标无解|
|$\sinh x=x$|$z=x$，$Y^2-2xY-1=0$|相反对取一|
|$\tanh x=x$|$z=2x$，$(1-x)Y=1+x$|与第一行可能有同方向，不能直接合并|
|$\sin x=P(x)$|$z=ix$，$Y^2-2iP(x)Y-1=0$|奇多项式有相反对|
|$\cos x=P(x)$|$z=ix$，$Y^2-2P(x)Y+1=0$|偶多项式有相反对|
|$J_{m+1/2},J_{-m-1/2}$ 零点|$z=2ix$，按 5 节递推，$m\ge1$|跨阶取相反对代表。阶数 $\pm1/2$ 的非零零点在 $\pi\mathbb Q$ 内|
|球 Bessel $j_m$ 零点|$xj_m(x)=\sqrt{\pi x/2}\,J_{m+1/2}(x)$|$m\ge1$，与上行去重。41.6 的加强按正零点合族使用|
|$-f''=\lambda f$，$f(0)=0$，$f'(1)=f(1)$|区间 $[0,1]$，$\lambda=x^2>0$|第一行正根的平方，删去 $f(t)=t$ 所给零特征值。不能和原根一起计为独立坐标|

## 证明层级和入口

|组|内容|输入|证据|范围与选定 Lean 入口|
|---|---|---|---|---|
|T1|正根编号与指数化|U|L5|对每个正整数 m，在 (mπ,mπ+π/2) 唯一一根，并穷尽全部正根。Lean 从下标 0 开始。 `Tangent.exp_of_tan_eq`、`TangentAnalytic.range_tangentRoot`、`TangentAnalytic.existsUnique_tan_eq_on_branch`|
|T2|引理 1|SC|L5|有限或任意指标的互异正根，按 z=2ix 作有理线性无关判据。 `Tangent.tangent_linearIndependent`、`TangentRoots.tangent_arguments_independent`|
|T3|塔覆盖与严格增量|U|L5|相对代数闭包，所有对数支，平凡步不计。允许步的严格扩张增加一个超越次数。 `Tower.finite_tower_cover`、`Tower.closure_minimal`、`Closure.strict_trdeg_abs`|
|T4|引理 2 与双向代数|SC|L5|各项可用不同非常值代数系数有理函数。逐项配对允许任意指标，整组双向代数版本要求有限。 `Applications.rational_transfer`、`Main.paired_transfer`、`Main.coupled_transfer`|
|T5|目标 T 与相对独立性|SC|L5|全体正根在 L 上代数无关，超越次数为 ℵ₀。互不相交子族在另一族的全部普通闭包上仍独立。 `TangentRoots.tangent_all`、`TangentRoots.tangent_no_polynomial`、`TangentRoots.tangent_finite`、`TangentRoots.tangent_all_trdeg`、`TangentRoots.tangent_relative`、`Applications.tangent_excluded`|
|T6|混合曲线与比例分类|SC|L5|混合不可约曲线，非零根，按有理比例类分开。不同曲线的次数需按变量方向比较。 `Applications.curves_iff_independent`、`PairedRoots.paired_iff_separated`、`CurveDegree.curve_family_criterion`、`RationalRoots.rational_family_criterion`|
|T7|秩与关系理想|SC|L5|配对族在 L 上的秩等于有理秩。核由有理线性式生成，代数依赖闭包等于族内的有理线性闭包。 `Applications.paired_rank`、`Applications.paired_relations`、`Applications.paired_algebraic_iff`、`Relations.relationIdeal_finite_generators`|
|T8|相对交与线性无交|SC|L5|配对族按共同有理直线计算普通闭包的交与线性无交。具体的正切根以索引集合交为准。 `Main.relative_transfer`、`TangentFields.tangent_fields_inf`、`Disjoint.paired_closures_disjoint`、`Disjoint.tangent_fields_disjoint`|
|T9|自幂的对数见证|SC|L5|限定非有理值，存在对数 u 使 x=exp u 且 exp(xu) 代数。唯一见证，对其他值及配对族的相对结论以签名为准。 `PowerUniversal.power_over_all_other_values`、`PowerUniversal.paired_over_all_power_values`、`PowerTower.power_unique_branch`|
|G1|有限图空间、强域和单批成本|SC|L3|第 1、2、6 至 8 节。强域的下集格、所有有限下集作为严格前驱集与成本表的实现。具体的解析系统到有限空间的双向对应为纸面证明。 `Strength.strong_iff_covered`、`Trace.trace_graphClosure`|
|G2|日程、串行与有效恢复|SC|L3|第 9 至 12 节。有限步、并行与串行要区分。算法有轨迹或隔离输入条件。 `FieldThreshold.field_threshold`|
|G3|微分、两种成本和相对日程|M|L3|第 27 节的代数分解及关联代数不需要 SC。两类成本同时实现及第 28 节的数值解释用 SC 和所述取等条件。Lean 模块 Incidence 只处理抽象线性部分。|
|G4|横截片与缺口谱|SC|L3|第 29 节。在给定横截片、基及拟阵秩层上，量化所有日程的例外维数并构造任意多缺口。|
|G5|短字符及泛性|M|L3|第 30 节有效次数界无条件。第 31 至 32 节及 33.5的泛性依赖 SC、自由旋转及指定旗标等条件。37.4 在加法像二维、n≥3、自由且严格的情形排除非泛点，未给出一般存在性。|
|G6|有理对应、窗口和二元刚性|M|L3|第 13 至 16 节。代数对应的有限界与数值根的联合秩及成本分开。后两项用 SC，二元标签需满足文中限制。|
|A1|格胞与全部孤立解|M|L3|第 3 至 4 节。主项及幂次余项不需要 SC。数值泛性使用 SC 以及投影和自由条件。|
|A2|单临界带最优阶|U|L4|定理 17.1 与第 41 节的第 2 小节。未积分计重，角半宽、按首项并组约定及锐性逐项见正文。|
|A3|嵌套方程的计数和相位|M|L3|第 17 至 18 节。计数与极限律不用 SC，涉及不同根的代数分类时另用 SC。|
|A4|相位维数、平均与平移|U|L3|第 19 至 24 节。孤立点、固定删集、可见性、投影与尺度条件分别见各定理。|
|A5|不等尺度与对数过渡|U|L4|第 25 至 26 节。按极限片计重，最短边、端点及边界条件不能任意删去。|
|A6|加法曲面与多项式图|M|L4|第 40 节。40.1 和 40.4 的解析结论无条件。40.5 的代数无关加强用 SC。五维例说明拓扑条件不自动成立。|
|A7|竖线一致界|SC|L4|定理 41.1。实频率有理无关，至少三项，全部系数非零。m=2 的锐界和一般插值下界无条件。|
|N1|特化与变动幂的维数界|U|L4|第 33 节的算术引理与第 34 至 36 节。34.1 的独立性、最小有理张成与商映射条件均保留。33.5 归入 G5。|
|N2|固定部分与额外公根|U|L4|37.1 至 37.3、38.1 至 38.3。可构条件每个参数纤维余维至少二，阈值以本原方向计，未给出有效值。|
|N3|准多项式公根与重数|U|L4|第 39 节。允许的有理函数幂、相位与足够大的扰动按 39.2、39.7。Lean 只覆盖给定字符系统的算术步骤。 `CharacterCount.characterCount_quasipolynomial`|
|N4|插值与降秩|U|L4|推论 41.2 和 41.3。两族渐近充要条件及任意多项式路径的最终周期性。一般猜想未在此解决。|
|N5|有理反演和普通 W|SC|L4|定理 41.4 与推论 41.5。上限按约分后不同有限零极点的总数计算。预给根须符合有理函数假设，且不得与目标有相同的有理方向。|
|N6|正切幂及球 Bessel 的层级|SC|L3|41.6。两族分开，m≥1，最小反演支撑上限为 2m。|
|F1|单一字符系统的计数|U|L5|独立的固定对数、有理函数数据、整系数方向提取正首项公因子后在 ℚ 上互素。兼容时每个剩余类上的计数等于该公因子乘常数，空集为零。 `CharacterCount.characterCount_quasipolynomial`、`PhaseComparison.phaseValue_zpow`、`PolynomialPeriods.valueGCD_certificate`|
