# 正切根与塔迁移的逐步核验

The two arguments are valid under the numerical Schanuel inequality. This note checks the elementary steps, including poles, negative exponents, tower coverage and every logarithm branch. The paper gives the English proof in Sections 2 and 5. The Lean replay supplies the numerical hypothesis for the indicated formal statements. See [logical dependencies](DEPENDENCIES.md) and [prior work](ORIGINALITY.md).

## 一、判定及证据

用 $k=\overline{\mathbb Q}\subset\mathbb C$，$\operatorname{ac}(S)$ 表示 $\mathbb Q(S)$ 在 $\mathbb C$ 中的相对代数闭包。$L(S)$ 是包含 $S$、代数闭且对复指数和每个非零元的全部对数封闭的最小复子域。$L=L(\varnothing)$，$E$ 只要求指数和对数封闭，故 $E\subseteq L$。SC 指对每个有理线性无关有限元组 $v$ 有 $\operatorname{trdeg}_{\mathbb Q}\mathbb Q(v,e^v)\ge |v|$。取相对代数闭包、将基域换成 $k$ 都不改变此绝对超越次数。任意有限元组先取有理基，清分母知其余指数均在基的指数上代数，故也可把右端写成有理秩。

|问题|初步独立核查|最终证据|
|---|---|---|
|正根编号及指数恒等式|VERIFIED|FORMALIZED，Tangent、TangentAnalytic|
|正根对应的指数自变量有理无关，引理 1|VERIFIED CONDITIONAL ON SC|FORMALIZED，Tangent、TangentRoots|
|塔覆盖、代数闭性、每个严格步秩增一|VERIFIED|FORMALIZED，Tower、Closure|
|有理函数迁移，引理 2|VERIFIED CONDITIONAL ON SC|FORMALIZED，Applications 的 `rational_transfer`|
|整组双向代数、逐坐标配对、混合曲线|VERIFIED CONDITIONAL ON SC|FORMALIZED，Main、Rational、Applications|
|目标 T，含任意不交子族与可数超越次数|VERIFIED CONDITIONAL ON SC|FORMALIZED，TangentRoots、Applications|
|把主结论加强到任意普通 Lambert W 有限塔|VERIFIED CONDITIONAL ON SC|第 41 节书面证明，未在 Lean 中核验此加强|

三份初审分别从域论、构造反例、Lean 接口出发，先独立记录判断，再与声明及其编译结果比对。这是项目内部交叉检查。初审中的条件标识保留原义。默认工程以 SC 为参数，第二环境将上游证明直接赋给该参数。形式化覆盖具体签名，不覆盖本页每一种可替代的纸面论证。

## 二、从正切到有理函数

1. 若 $\tan x=x>0$，通常定义要求 $\cos x\ne0$。在除零取零的形式系统里，分母为零也会推出 $x=0$。因此 $\sin x=x\cos x$，可以合法地除去余弦。
2. 设 $z=2ix$。欧拉公式和 $e^{-ix}\ne0$ 给出

$$
e^z=\frac{\cos x+i\sin x}{\cos x-i\sin x}
=\frac{1+ix}{1-ix}=\frac{2+z}{2-z}=R(z).
$$

两项 $2\pm z$ 的实部均为二。因 $R$ 有有理系数，对每个有限元组有 $\mathbb Q(z,e^z)=\mathbb Q(z)$。这一步没有把 $i$ 暗加到基域。

3. 对每个整数 $m\ge1$，$x-\arctan x$ 在正半轴严格增加，方程 $x-\arctan x=m\pi$ 在 $(m\pi,m\pi+\pi/2)$ 恰有一根。反向，任意正根满足这个方程且 $m\ge1$，因为 $0<\arctan x<x$。这给出定序、存在、唯一和穷尽，零根不入列。

## 三、引理 1 的九个风险点

1. **极小支撑。** 任何非零有理关系只有有限支撑。取支撑基数最小者，每个系数非零，任意真子族都无关。非零单点不能相关。清分母并整体调整符号得 $qz_{m+1}=\sum_{j=1}^m p_jz_j$，$q>0$，$p_j\in\mathbb Z\setminus\{0\}$。
2. **只对前项用 SC。** 前 $m$ 项有理无关，故其所生域的超越次数至少 $m$，又至多 $m$。若有代数关系，从中选出的极大代数无关子族至多有 $m-1$ 元，其余元素对它代数，矛盾。
3. **代入。** 由代数无关，$\mathbb Q[X_1,\ldots,X_m]\to\mathbb C$ 代入为单射。每个非零分母的像非零，从而唯一延至分式域单射。
4. **分母。** $H=\sum(p_j/q)X_j$ 非常值，$2\pm H$ 和 $2\pm X_j$ 均为非零多项式。数值端 $H(z)=z_{m+1}$，所有分母也非零。
5. **负幂。** 指数从不为零。$R(X_j)$ 在分式域中可逆，负指数用倒数，整数加法公式对所有符号成立。
6. **提升。** 对整系数关系取指数，用上述单射才得到

$$
 R(H)^q=\prod_jR(X_j)^{p_j}.
$$

不曾把一个有理次幂当作全局单值函数。

7. **形式对数导数。** 用商法则延拓 $\partial_j$。对非零 $f$，$\partial_j(f^p)/f^p=p\partial_j(f)/f$，负幂由逆元法则得到。$q\partial_j H=p_j$，在特征零中消去非零 $p_j$，用 $R'/R=4/(4-X^2)$ 得 $H^2=X_j^2$。这里只有有理函数的导子，没有对数支。
8. **分情形。** 整环中 $H=\pm X_j$。$m=2$ 时另一变量有非零系数，$m>2$ 时同理。$m=1$ 时对应两个根相同或互为相反数，分别被互异性和正性排除。
9. **不求导。** 先把等式变成多项式恒等式，才置 $H=2$。一边为零而另一边含 $4^q$，故至少一个 $X_j=\pm2$。只令 $X_j=2q/p_j$ 非零，得各 $p_j/q=\pm1$。若有两项，令 $X_j=p_j/q$ 在前两项成立、其余为零，则 $H=2$ 而没有 $X_j=\pm2$，矛盾。该路线见 `cayley_eq_or_neg_of_mem_span`。若先在有理函数中令分母为零则非法。

## 四、引理 2 的十二个风险点

取有限的有理无关族 $z_1,\ldots,z_n$，设 $e^{z_i}=R_i(z_i)$，$R_i\in k(T)$ 非常值且有定义。写 $R_i=P_i/Q_i$。多项式 $P_i(T)-e^{z_i}Q_i(T)$ 非零，否则比较任意非零分母系数即得 $R_i$ 恒定。代入 $z_i$ 后它为零。因此 $z_i$ 在 $k(e^{z_i})$ 上代数，逆向由定义成立。即使特化降次，非零且有根也足够。不可约混合曲线同理，两种变量分别作为主变量时本原，系数不会在同一纤维全消失。

1. **有限覆盖。** 从 $K_0=k$ 出发，若 $a\in K$ 或 $e^a\in K$，允许取 $\operatorname{ac}(K,a,e^a)$。先走一条塔，再从末层重放另一条塔，因包含关系保持每步仍合法。所有末层构成有向族，任意有限组元素落在一条塔中。
2. **删除平凡步。** 若域未变，后面的可用元素和允许操作都未变。只需保留严格步的参数。所谓有限塔指长度有限，并不要求每步是有限次代数扩张。
3. **闭包。** 每次在固定的 $\mathbb C$ 内取相对代数闭包。代数性传递，故每层代数闭。塔的并是域，其任一多项式的有限个系数可放入同一层，所有根也在该层。并对 $a$ 加入 $e^a$，对非零 $b$ 可加入任意 $e^a=b$ 的解。最小性和反向归纳给并恰为 $L$。
4. **严格秩增量。** 至少有一端已知，严格性使另一端在旧域之外。旧域代数闭，故另一端超越。添入后取代数闭包不改超越次数。第 $j$ 个严格步后绝对超越次数恰为 $j$。
5. **基步及绝对 SC。** $K_0$ 上用 SC 与指数对自变量代数，得 $z$ 代数无关。以后每次都把旧的全部严格参数与新参数和 $z$ 一起用于绝对 SC。旧域的超越部分由保留的指数对在代数意义下生成。
6. **要保持的量。** 设第 $j-1$ 层已知 $z,a_1,\ldots,a_{j-1}$ 有理无关，$z$ 在旧域 $K$ 上代数无关。若新关系成立，旧无关性要求新参数系数非零，写为 $m a_j=\sum p_i z_i+\sum_{\ell<j} q_\ell a_\ell$，整数系数且 $m\ne0$。
7. **旧自变量。** 若 $a_j\in K$，则 $\sum p_i z_i\in K$。旧代数无关性迫使 $p_i=0$。取指数得 $(e^{a_j})^m=\prod_{\ell<j}(e^{a_\ell})^{q_\ell}\in K$。取倒数可使 $m>0$，由代数闭性得 $e^{a_j}\in K$，与严格性矛盾。
8. **旧指数。** 若 $e^{a_j}\in K$，取指数得 $\prod_i R_i(z_i)^{p_i}\in K^\times$。因双向代数，指数元组在 $K$ 上的超越次数也为 $n$。非常 Laurent 单项式不可能为常数，清负幂后是两个不同单项式的关系。故 $p_i=0$，原加法关系遂给 $a_j\in K$，仍矛盾。也可逐个变量比较一个有限零点或极点处的阶。
9. **没有循环。** 上面两步只用了旧层的代数无关性，先得到新层联合有理无关，此后才用 SC。任意对数支均如此，$2\pi i$ 的倍数不会产生未检查的关系。
10. **加法公式。** 所有被测自变量和指数都在 $K_j(z)$ 内，所以 $n+j\le\operatorname{trdeg}_{\mathbb Q}K_j(z)=j+\operatorname{trdeg}_{K_j}K_j(z)\le j+n$。等号给出新层代数无关。超越基沿塔相接适用于无限代数扩张。
11. **任意系数与指标。** 多项式只用有限个系数和变量。把系数放入同一塔，再把断言用于涉及的有限子族。逐坐标配对对任何子族仍成立。若只知整组双向代数，则直接证明仅适用于给定的有限整组。
12. **结论范围。** 从未假设相对 SC。乘以非零 $2i\in L$ 或其逆保持独立。由第二节编号及有限支撑，全族在 $L$ 上代数无关，所生成域在 $L$ 上的超越次数为 $\aleph_0$。任意子族在补集的普通闭包上仍独立，需将补集实际用到的有限个配对代表先作为种子，见论文定理 5.1。

## 五、删去假设后的精确检查

|改动|判定与证据|
|---|---|
|允许常值函数或只保留指数对自变量代数|FALSE。$z=2\pi i\in L$ 且 $e^z=1$，单点有理无关。|
|只保留自变量对指数代数|FALSE。$z=1$ 已代数。|
|允许任意 $L$ 系数的非常值有理函数|FALSE。$z=1$，$R(T)=T+e-1$。|
|可约曲线只要求整体含两种变量|FALSE。$(X-1)(Y-1)=0$ 允许 $z=1$。|
|把互异性代替有理无关|FALSE。取正切根对应的 $z,-z$，两点同在该曲线上。|
|仅要求每步至少一个端点已知，仍对每步加一|FALSE。取 $a=0$。|
|平衡即保证在 $L$ 上无损|FALSE。$2\pi i$ 与其指数生成的绝对超越次数为一，但点已在 $L$ 内。|
|把可数超越次数本身倒推整列无关|FALSE。向可数超越基中再放一个重复元即知。|

初审未发现原命题需要降级。域论、反例和 Lean 接口三种初审所提出的展开要求均已在上述步骤或实际声明中落实。早期结果的归属详见[文献矩阵](ORIGINALITY.md)。
