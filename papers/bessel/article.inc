\def\VersionDate{2026-12-28}
\def\PaperName{\Bi{Special points of monomial Riccati equations and ratios of Bessel zeros}{单项式 Riccati 方程的特殊点与贝塞尔零点之比}}
\ifzh\else\font\headline="\heavyfile" at 18pt\fi \def\DisplayTitle{\Bi{Special points of monomial Riccati equations\\and ratios of Bessel zeros}{单项式 Riccati 方程的特殊点与贝塞尔零点之比}}
\def\ShortName{\Bi{Riccati special points and Bessel zeros}{Riccati 特殊点与贝塞尔零点}}
\def\FieldName{\Bi{DIFFERENTIAL EQUATIONS AND NUMBER THEORY}{微分方程与数论}}
\newcommand{\SL}{\mathrm{SL}_2}
\newcommand{\GM}{\mathbb G_m}
\newcommand{\trd}{\operatorname{trdeg}}
\newcommand{\pp}{\operatorname{pp}}
\newcommand{\diag}{\operatorname{diag}}
\newcommand{\Kalg}{\overline{\Q}}
\newcommand{\ZZ}{\mathcal Z}
\newcommand{\HH}{\mathcal H}
\newcommand{\Ai}{\mathcal A}
\newcommand{\ord}{\operatorname{ord}}
\begin{document}
\Front{\Bi{We study simultaneous algebraic conditions on solutions of $f'=x^{d-2}+f^2$ with $d\ge3$. On a complex algebraic curve, a target is met only finitely often if its codimension exceeds the rational rank of the polar parts of the phases at every end. We bound proximity to projective targets and classify infinite coincidences for two arguments with commensurable polar parts. For positive zeros and poles of the solution with $f(0)=0$, no pair of phases has ratio $(q+1)/q$ with $q$ a positive integer. For Bessel zeros of rational orders we prove finiteness at quadratic irrational ratios and a double logarithmic counting bound at algebraic ratios outside explicit exceptions. We also determine the transcendence degree of values at algebraic arguments. A numerical conjecture enters only in the final independence statement for special arguments.}%
{本文研究 $d\ge3$ 时方程 $f'=x^{d-2}+f^2$ 的解同时满足代数条件的问题。在复代数曲线上，若目标的余维在每个无穷端都超过相位主部的有理秩，则同时满足条件的点只有有限多个。我们给出逼近射影目标的幂次下界，并在两个相位主部成有理比例时分类所有无限重合。对 $f(0)=0$ 的解，任取两个正零点或正极点，相位之比均不可能为相邻正整数之比。对有理阶贝塞尔零点，二次无理比例只有有限多组解，一般代数比例在明确的例外之外有双对数计数上界。我们还计算了代数横坐标处函数值的超越次数。仅在最后推导特殊横坐标的代数无关性时使用一个数值猜想。}}%
{\Bi{Riccati equation, Bessel zeros, Picard--Vessiot theory, algebraic independence}{Riccati 方程，贝塞尔零点，微分伽罗瓦理论，代数无关性}}

\section{\Bi{Two problems about one equation}{同一个方程的两个问题}}
\Bi{Let $d\ge3$ be an integer. A nonzero solution of the linear equation below determines a meromorphic solution of its Riccati equation, and every finite initial value is obtained this way.}%
{设 $d\ge3$ 为整数。下列线性方程的每个非零解都给出相应 Riccati 方程的一个亚纯解，任意有限初值都可如此得到。}
\begin{equation}\label{eq:ode}
 u''+x^{d-2}u=0,\qquad f=-u'/u,\qquad f'=x^{d-2}+f^2 .
\end{equation}
\Bi{If $f$ has algebraic initial data, how many independent values can it take at algebraic arguments? When can two prescribed solutions meet algebraic targets at related arguments infinitely often? We use the projective value $[-u':u]$, so a pole corresponds to $[1:0]$. For example, let $S_d$ be the union of all positive real zeros and poles of the continuation of the solution $f(0)=0$.}%
{初值为代数数时，在一组代数横坐标处能得到多少个独立的函数值？两条给定的解在彼此相关的横坐标处何时能无穷多次同时达到代数目标？我们用 $[-u':u]$ 表示射影值，极点对应 $[1:0]$。例如，记初值 $f(0)=0$ 的解延拓后所有正实零点与正实极点的并集为 $S_d$。}

\begin{thm}\label{th:intro}
\Bi{For every $u,v\in S_d$ and integer $q\ge1$,}%
{对任意 $u,v\in S_d$ 及整数 $q\ge1$，都有}
\[
                         q^2v^d\ne(q+1)^2u^d .
\]
\Bi{For each fixed rational $a>0$ other than $1$, only finitely many pairs in $S_d^2$ satisfy $v^d=au^d$. For fixed real algebraic $a>0$, $a\ne1$, the number with $\max(u,v)\le H$ is $O_{a,d}(1+\log\log H)$ for $H\ge3$.}%
{固定正有理数 $a\ne1$，则 $S_d^2$ 中只有有限多对满足 $v^d=au^d$。固定正实代数数 $a\ne1$，再要求 $\max(u,v)\le H$，则对 $H\ge3$，这样的数对至多有 $O_{a,d}(1+\log\log H)$ 个。}
\end{thm}

\Bi{In particular, for $f'=x^2+f^2$ one cannot have $v=\sqrt2\,u$, even with a zero and a pole in either order. We will prove the exclusion by two real phases and the sparsity bound using three determinants. Whether every ratio of two different elements of $S_d$ is transcendental remains open here.}%
{特别地，对 $f'=x^2+f^2$，即使一个点是零点、另一个是极点，两种排列下也都不可能有 $v=\sqrt2\,u$。下文用两个实相位排除一整族比例，再用三个行列式证明稀疏性。我们仍未判定 $S_d$ 中任意两个不同元素之比是否超越。}

\say{The complex problem.}{复数情形。}
\Bi{Write $M_d$ for the fundamental matrix with first row $(A_d,B_d)$, second row $(A_d',B_d')$ and $M_d(0)=I$. The coefficient matrix has trace zero, so $\det M_d=1$. Put $\nu=1/d$ and $t=2x^{d/2}/d$ on a local branch. Comparing coefficients gives}%
{记 $M_d$ 为在零点等于单位阵的基本矩阵，其第一行为 $(A_d,B_d)$，第二行为 $(A_d',B_d')$。系数矩阵迹为零，故 $\det M_d=1$。令 $\nu=1/d$，在局部分支上记 $t=2x^{d/2}/d$。比较系数可得}
\begin{equation}\label{eq:AB}
 A_d(x)={}_0F_1(;1-\nu;-x^d/d^2),\quad
 B_d(x)=x\,{}_0F_1(;1+\nu;-x^d/d^2).
\end{equation}
\Bi{Here $\,{}_0F_1(;b;z)=\sum_{k\ge0}z^k/(k!(b)_k)$, with the rising factorial. For $\zeta^d=1$ put $D_\zeta=\diag(1,\zeta^{-1})$. Then}%
{这里 $\,{}_0F_1(;b;z)=\sum_{k\ge0}z^k/(k!(b)_k)$，$(b)_k$ 为上升阶乘。当 $\zeta^d=1$，令 $D_\zeta=\diag(1,\zeta^{-1})$，则}
\begin{equation}\label{eq:rotation}
              M_d(\zeta x)=D_\zeta M_d(x)D_\zeta^{-1}.
\end{equation}

\Bi{Let $X$ be a smooth connected projective complex curve, $K=\C(X)$. Choose nonconstant $x_i\in K$ and integers $d_i\ge3$ with pairwise distinct labels $(d_i,x_i^{d_i})$. Equality of labels means equality of functions. Choose $y_j\in K$ linearly independent over $\Q$ modulo constants. Either list may be empty. Form}%
{设 $X$ 是光滑连通射影复曲线，$K=\C(X)$。取非常数 $x_i\in K$ 和整数 $d_i\ge3$，要求标号 $(d_i,x_i^{d_i})$ 两两不同。比较标号时按函数恒等来判断。另取 $y_j\in K$，模常数后在 $\Q$ 上线性无关。两组中任一组可空。令}
\[
 G=\SL^r\times\GM^\ell,\qquad
 g=\big((M_{d_i}(x_i))_{i=1}^r,(\exp y_j)_{j=1}^{\ell}\big).
\]
\Bi{For a finite list of functions in $K[G]$, let $Z\subset G_K$ be its common zero set, of geometric codimension $c\ge1$. Take the smallest codimension of a component, or infinity for the empty set. A hit is a parameter point where the equations hold on $g$. Work off the poles of the data and coefficients. Any finite exceptional set of specializations may be discarded.}%
{给定 $K[G]$ 中有限个函数，设其公共零集 $Z\subset G_K$ 的几何余维为 $c\ge1$。有多个分支时取最小余维，空集取无穷大。若这些方程在参数点的 $g$ 上同时成立，就称目标在该点被命中。排除数据和系数的极点，并允许删去有限多个特化例外点。}

\Bi{At $p\in X$ take a uniformizer $z$ and set $z=s^4$. Write $\pp$ for the strictly negative powers of $s$ in a Laurent expansion. For a finite $x_i(p)$ put $P_i=0$. For the others, and for all exponential coordinates, set}%
{在 $p\in X$ 取局部参数 $z$，令 $z=s^4$。记 $\pp$ 为 Laurent 展开中严格负次幂之和。若 $x_i(p)$ 有限则取 $P_i=0$。对其余各项及全部指数坐标，令}
\begin{equation}\label{eq:rank}
 P_i=\pp(2\ii x_i^{d_i/2}/d_i),\qquad
 P_{r+j}=\pp(y_j),\qquad
 m_p=\dim_{\Q}\langle P_1,\ldots,P_{r+\ell}\rangle_{\Q}.
\end{equation}
\Bi{An integral relation here means a sum is bounded on the chosen cover. This is independent of parameter and further ramification. Changes of square root only change individual signs.}%
{整数关系恰表示相应的和在所选覆盖上有界，因而秩与局部参数及进一步分歧无关。改变平方根分支只会改变个别符号。}

\begin{thm}\label{th:rank}
\Bi{Every point $p$ with $m_p<c$ has a punctured neighborhood free of hits. If this inequality holds at all poles of the arguments, there are only finitely many hits on the curve.}%
{若 $m_p<c$，则 $p$ 有一个不含命中点的穿孔邻域。若每个自变量的每个极点都满足该不等式，则整条曲线上只有有限多个命中点。}
\end{thm}

\Bi{For example, two projective conditions on distinct blocks have codimension two. At common poles it suffices that $t_2=q_p t_1+O(1)$ with $q_p\in\Q^\times$, allowing different $q_p$ at different poles. We will give the two-block criterion including coincident labels.}%
{例如，两个不同矩阵块上的射影条件各给一个余维。在共同极点处只需 $t_2=q_p t_1+O(1)$ 且 $q_p\in\Q^\times$，不同极点可取不同的 $q_p$。下文将给出含标号相同情形的双块判据。}

\say{Relation to earlier work.}{与前人工作的关系。}
\Bi{Binyamini, Kiro, Kozma and Pila \cite[Thms.~1.2, 1.4]{BKKP} give an $O_\epsilon(H^\epsilon)$ bound for maximal Bessel special subvarieties up to height $H$ for one fixed order $\kappa\ge0$, $\kappa\ne1/2$. This counts points directly when there are no positive-dimensional special subvarieties. Their functional transcendence theorem yields the joint dimension used here. Their analysis of nonoscillatory Hankel amplitudes also suggests the low-rank real case. We give a direct proof for our orders and use a formal differential ring to handle general algebraic conditions on complex matrices with moving coefficients. The estimates for real ratios use a different arithmetic argument.}%
{Binyamini、Kiro、Kozma 和 Pila 在文献~\cite[定理 1.2、1.4]{BKKP} 中对固定阶 $\kappa\ge0$、$\kappa\ne1/2$，证明高度至多 $H$ 的极大贝塞尔特殊子簇个数为 $O_\epsilon(H^\epsilon)$。在没有正维特殊子簇时，这直接给出点数界。他们的函数超越性定理能推出这里使用的联合维数。他们对去振荡 Hankel 振幅的处理也提示了实数低秩情形。我们针对本文阶数直接证明联合维数，并用形式微分环处理复矩阵上允许系数变化的一般代数条件。实比例的估计另用算术论证。}

\section{\Bi{Independence over a curve}{曲线上的函数独立性}}\label{sec:curve}
\Bi{We first show why the labels of Section~1 are sufficient. A constant linear map between the two initial-value spaces can be detected by the directions in which the solutions decay. This will also give the sector choices needed at the boundary.}%
{先说明为什么按上述标号去重就足够。考察解沿哪些方向衰减，可以识别两个初值空间之间的常线性映射。这也给出处理边界所需的扇形。}

\subsection{\Bi{Decaying solutions}{衰减解}}
\Bi{For one block put $\rho=d/2$, $n=d-2$. For $\eta^d=1$, set $w=x/\eta$ and $t=w^\rho/\rho$ using the branch on $|\arg w|\le\pi/d+\epsilon$, $0<\epsilon<\pi/d$, positive for positive $w$. Use the two solutions}%
{对单块记 $\rho=d/2$，$n=d-2$。取 $\eta^d=1$，置 $w=x/\eta$，在 $|\arg w|\le\pi/d+\epsilon$ 上取 $t=w^\rho/\rho$ 的分支，其中 $0<\epsilon<\pi/d$，正实 $w$ 对应正实 $t$。两个解为}
\[
 U_+=\sqrt w\,H_\nu^{(1)}(t),\qquad U_-=\sqrt w\,H_\nu^{(2)}(t).
\]
\Bi{Indeed the substitution gives the Bessel equation. By the connection formulas and series \cite[10.2, 10.4]{DLMF}, $U_\sigma$ for $\sigma=\pm1$ is a nonzero constant times $\sqrt w\,(J_{-\nu}(t)-\ee^{-\sigma\ii\pi\nu}J_\nu(t))$. The two terms before the constant phase have leading terms $d^\nu/\Gamma(1-\nu)$ and $w d^{-\nu}/\Gamma(1+\nu)$ at zero. Thus both extend to entire solutions in $x$, with distinct initial slopes}%
{代入即得到贝塞尔方程。由连接公式和级数~\cite[10.2, 10.4]{DLMF}，$U_\sigma$（$\sigma=\pm1$）是 $\sqrt w\,(J_{-\nu}(t)-\ee^{-\sigma\ii\pi\nu}J_\nu(t))$ 的非零常数倍。去掉常相位，两项在零点的首项为 $d^\nu/\Gamma(1-\nu)$ 和 $w d^{-\nu}/\Gamma(1+\nu)$。故两解均可延拓为 $x$ 的整函数，初始斜率分别为}
\begin{equation}\label{eq:lines}
 -U_\sigma'(0)/U_\sigma(0)
 =\eta^{-1}\ee^{-\sigma\ii\pi/d}d^{-2/d}
 \frac{\Gamma(1-1/d)}{\Gamma(1+1/d)} .
\end{equation}
\Bi{On this closed sector both Hankel expansions hold, since $|\arg t|<\pi$ with room to spare \cite[10.17.5--6]{DLMF}. After removing $\ee^{\sigma\ii t}$, the column $(U_\sigma,U_\sigma')^{\mathsf t}$ has a full expansion in powers of $1/t$ times the respective leading factors}%
{此闭扇形中 $|\arg t|$ 与 $\pi$ 留有正间隔，故两种 Hankel 展开同时有效~\cite[10.17.5--6]{DLMF}。抽出 $\ee^{\sigma\ii t}$ 后，列向量 $(U_\sigma,U_\sigma')^{\mathsf t}$ 的两项均有按 $1/t$ 展开的全阶渐近式，其首因子分别是}
\[
        a_\sigma w^{-n/4},\qquad
        \sigma\ii\eta^{-1}a_\sigma w^{n/4},\qquad a_\sigma\ne0 .
\]
\Bi{Differentiation follows by Cauchy estimates on a slightly larger sector. Along a ray strictly inside $0<|\arg w|<\pi/d$ the logarithm of the norm of $M_d(x)v$ is $+|\Im t|+O(\log|x|)$ except for the unique decaying line of initial columns $v\ne0$, where the sign is negative. The same holds along paths tending to such a direction. Formula \eqref{eq:lines} gives exactly $d$ different decaying lines as the direction varies. Each occurs in two of the $d$ bases.}%
{取稍宽扇形作 Cauchy 估计即可逐项求导。在 $0<|\arg w|<\pi/d$ 的内部射线上，$\log\|M_d(x)v\|$ 等于 $+|\Im t|+O(\log|x|)$，仅有一条初值直线取负号，对应衰减解。这里 $v\ne0$。沿趋向上述方向的路径结论相同。由式~\eqref{eq:lines}，方向变化时恰有 $d$ 条不同的衰减直线，每条出现在 $d$ 组基中的两组。}

\begin{lem}\label{lem:glue}
\Bi{If $P\in\mathrm{GL}_2(\C)$ is constant and the entries of $M_{d_j}(x_j)P M_{d_i}(x_i)^{-1}$ are algebraic over $K$, then $d_i=d_j=d$, $x_j=\zeta x_i$ with $\zeta^d=1$, and $P$ is proportional to $D_\zeta$.}%
{若 $P\in\mathrm{GL}_2(\C)$ 为常矩阵且 $M_{d_j}(x_j)P M_{d_i}(x_i)^{-1}$ 的各项都代数于 $K$，则 $d_i=d_j=d$，$x_j=\zeta x_i$ 且 $\zeta^d=1$，并且 $P$ 与 $D_\zeta$ 成比例。}
\end{lem}
\begin{prf}
\Bi{The matrix is single-valued off the poles. The polynomial root bound gives at most power growth near them, also for the inverse since the determinant is constant and nonzero. In a parameter $z$ at any pole, for each $v\ne0$,}%
{该矩阵在极点外单值。由多项式根界，各项在极点附近至多按幂增长。行列式为非零常数，逆矩阵也有此界。取极点处局部参数 $z$，对每个 $v\ne0$ 有}
\[
 \log\norm{M_{d_j}(x_j)Pv}-\log\norm{M_{d_i}(x_i)v}
                         =O(\log |z|^{-1}).
\]
\Bi{Avoid the finitely many ray directions giving a boundary or central direction in either block. A pole on only one side would give power growth of the absolute logarithm there and a bounded logarithm on the other side. Hence the poles coincide. The two signs must agree, so $P$ carries the decaying line for each direction to its counterpart. As $x_i\sim a z^{-h}$ with $h>0$, all open direction intervals are swept out. The correspondence of lines is bijective and gives $d_i=d_j$.}%
{避开使任一块处在扇形边界或中心方向的有限条射线。若仅一边有极点，该边对数的绝对值按幂增长，另一边有界，矛盾。因此极点相同。两个符号也必须相同，故 $P$ 将各方向的衰减线送到对应的衰减线。因 $x_i\sim a z^{-h}$ 且 $h>0$，辐角扫过所有开方向区间。两组直线一一对应，故 $d_i=d_j$。}

\Bi{On a small open sector the signs of the imaginary parts are fixed. Thus $\Im(t_j\pm t_i)=O(\log|z|^{-1})$ along its rays with one fixed choice of sign. A negative leading Puiseux power would contradict this on a generic ray. Consequently $t_j=\pm t_i+O(1)$ and $(x_j/x_i)^d=1+O(|x_i|^{-d/2})$. The quotient tends to a root $\zeta_p$ of unity. We get $x_j-\zeta_p x_i=O(|x_i|^{1-d/2})=o(1)$ on the entire punctured disk by the order of the meromorphic difference.}%
{在一个小开扇形内，两虚部的符号固定。因此沿其中各条射线有 $\Im(t_j\pm t_i)=O(\log|z|^{-1})$，符号选择固定。若 Puiseux 首项有负次幂，则在一般射线上矛盾。于是 $t_j=\pm t_i+O(1)$，$(x_j/x_i)^d=1+O(|x_i|^{-d/2})$。比值趋于单位根 $\zeta_p$。按亚纯差的阶，在整个穿孔圆盘中都有 $x_j-\zeta_p x_i=O(|x_i|^{1-d/2})=o(1)$。}

\Bi{By \eqref{eq:rotation}, $P$ and $D_{\zeta_p}$ agree projectively on all $d\ge3$ decaying lines. They are proportional, so $\zeta_p$ is independent of $p$. The difference is holomorphic on a compact curve and vanishes at a pole, hence is identically zero.}%
{由式~\eqref{eq:rotation}，$P$ 和 $D_{\zeta_p}$ 在全部 $d\ge3$ 条衰减线上的射影作用相同，因而成比例。故 $\zeta_p$ 与极点无关。上述差在紧曲面上全纯且在极点处为零，所以恒为零。}
\end{prf}

\subsection{\Bi{A differential ring for all the blocks}{全部矩阵块的微分环}}
\Bi{Fix a nonzero $\C$-derivation $D$ of $K$. Write $Y_i,Z_j$ for the matrix and invertible coordinates on $G$. On $K[G]$ set}%
{固定 $K$ 的非零 $\C$ 线性导子 $D$。记 $Y_i,Z_j$ 为 $G$ 上的矩阵坐标与可逆坐标。在 $K[G]$ 上定义}
\begin{equation}\label{eq:diff}
 DY_i=(Dx_i)\begin{pmatrix}0&1\\-x_i^{d_i-2}&0\end{pmatrix}Y_i,\qquad
 DZ_j=(Dy_j)Z_j .
\end{equation}

\begin{prop}\label{pr:pv}
\Bi{The joint Picard--Vessiot group is $G$. The differential ring $K[G]$ is simple. Substitution of a solution of \eqref{eq:diff} in $G(R)$ is injective on this ring for every nonzero differential $K$-algebra $R$.}%
{联合 Picard--Vessiot 群为 $G$。微分环 $K[G]$ 是单环。在任意非零微分 $K$ 代数 $R$ 的 $G(R)$ 中，代入满足式~\eqref{eq:diff} 的解所给出的同态都是单射。}
\end{prop}
\begin{prf}
\Bi{Use meromorphic germs at an ordinary point to realize $K(g)$ with constants $\C$. We use the Picard--Vessiot correspondence and dimension formula \cite[Section 1.3]{Singer}. The group $B\subset G$ acts by right multiplication. Each element fixed by $B^\circ$ is algebraic over $K$ because its orbit is finite.}%
{在普通点取亚纯函数芽实现 $K(g)$，其常数域为 $\C$。使用 Picard--Vessiot 基本对应和维数公式~\cite[第 1.3 节]{Singer}。群 $B\subset G$ 按右乘作用。被 $B^\circ$ 固定的元素轨道有限，因而代数于 $K$。}

\Bi{A proper connected projection to $\SL$ would have solvable Lie algebra of dimension at most two, hence an invariant line by Lie's theorem. For a column on that line, $-u'/u$ would be algebraic over $K$ and hence over $\C(x_i)$. This is impossible. Indeed a local inverse for $x_i$ and the entire linear solution give a single-valued meromorphic continuation to the whole finite plane. Algebraicity and the polynomial root bound make it rational. All finite poles have residue $-1$, since zeros of $u$ are simple. At infinity the Riccati equation forces $d-2=2h$, $h\ge1$, $f\sim a x^h$, $a^2=-1$. Then}%
{若到某个 $\SL$ 因子的连通投影为真子群，则其李代数维数至多二，必可解。由 Lie 定理存在不变直线，取线上非零列，则 $-u'/u$ 代数于 $K$，因而代数于 $\C(x_i)$。这是不可能的。取 $x_i$ 的局部反函数，利用线性方程的整函数解即可单值亚纯延拓到整个有限平面。由代数性和多项式根界，该函数有理。因 $u$ 的零点都简单，所有有限极点的留数均为 $-1$。在无穷处，Riccati 方程迫使 $d-2=2h$，$h\ge1$，$f\sim a x^h$，$a^2=-1$。于是}
\[
                    f-a x^h=\frac{f'}{f+a x^h}\sim\frac h{2x},
\]
\Bi{contradicting the nonpositive sum of finite residues.}%
{这与有限极点留数之和非正矛盾。}

\Bi{A Lie subalgebra of $\mathrm{sl}_2^r$ projecting onto each factor is either the whole sum or has a two-factor projection that is the graph of an isomorphism. Indeed, induct on $r$. If the projection onto the first $r-1$ factors is full, its kernel is an ideal of the last factor. A zero kernel gives a surjection from the first factors to the last, with commuting ideal images. Exactly one is nonzero. The other possible kernel gives the whole sum. Every automorphism of $\mathrm{sl}_2$ is inner. To see this, the adjoint eigenvalues $0,2,-2$ force the image of the standard $h$ to be conjugate to $h$, and the two root vectors can then only be multiplied by reciprocal scalars.}%
{在 $\mathrm{sl}_2^r$ 中，投到各因子均满的李子代数要么为全直和，要么有两个因子的投影是同构的图。对 $r$ 归纳即可。若前 $r-1$ 个因子的投影全满，其核是最后一项的理想。若核为零，则有从前面各项到末项的满同态，各因子的像是两两交换的理想，恰有一个非零。另一种核直接给出全直和。$\mathrm{sl}_2$ 的自同构均为内自同构。由伴随谱可取基使标准 $h$ 的像为 $h$，此后两根向量只可乘互逆常数。}

\Bi{In the graph case, connectedness gives $b_j=P b_iP^{-1}$ for all $b\in B^\circ$. The matrix of Lemma~\ref{lem:glue} is then fixed, contrary to distinct labels. Thus the matrix projection is full. The exponential projection is also full. Otherwise a nontrivial character of the torus is trivial on that projection, giving $\exp(\sum m_j y_j)\in K$ for some nonzero integral vector $m$. A pole of the nonconstant sum gives an essential singularity. The derived Lie algebra projects onto all the matrix factors jointly and is zero on the torus. Hence $B=G$ by dimension and connectedness of $G$.}%
{在同构图情形，由连通性，对所有 $b\in B^\circ$ 有 $b_j=P b_iP^{-1}$。引理~\ref{lem:glue} 中的矩阵因此被固定，与标号不同矛盾。故矩阵部分全满。环面投影也全满，否则会有非平凡特征标在投影上恒为一，给出 $\exp(\sum m_j y_j)\in K$，其中整数向量 $m$ 非零。非常数和的极点会产生本性奇点。导出李代数在全部矩阵因子上的联合投影全满，在环面上的投影为零。由维数及 $G$ 的连通性得 $B=G$。}

\Bi{By the dimension formula, the evaluation map from the integral ring $K[G]$ to the analytic solution ring has zero kernel. Its image is the Picard--Vessiot ring, generated by the entries and inverse determinant of the block fundamental matrix. It is differentially simple. Any further substitution as in the statement has a proper differential kernel, hence zero. In particular we need no hypothesis on the constants of a formal target ring.}%
{由维数公式，从整环 $K[G]$ 到解析解环的代入映射核为零。其像为块基本矩阵的条目及行列式的逆所生成的 Picard--Vessiot 环，因而是微分单环。命题中任意一次代入的核都是真微分理想，故只能为零。特别地，无须假定形式目标环的常数域。}
\end{prf}

\section{\Bi{Finiteness from the polar parts}{从主部推出有限性}}\label{sec:formal}
\subsection{\Bi{Separating the exponentials}{分离指数因子}}
\Bi{Fix $p$ and a direction in $s$ with $z=s^4$. At a pole of $x_i$, choose $\eta_i$ so the limiting argument of $w_i=x_i/\eta_i$ lies in $[-\pi/d_i,\pi/d_i]$. The wider sectors of Section~\ref{sec:curve} allow a closed angular neighborhood of the direction, including either endpoint. Use a common small sector for all blocks. Normalize the two Hankel columns to determinant one by constant factors. The resulting matrix $V_i$ satisfies $M_{d_i}(x_i)=V_i C_i$ with $C_i\in\SL(\C)$ constant. With the sign of $P_i$ chosen to agree with $w_i$, put}%
{固定 $p$ 及 $z=s^4$ 中的一个 $s$ 方向。在 $x_i$ 的极点处选 $\eta_i$，使 $w_i=x_i/\eta_i$ 的极限辐角在 $[-\pi/d_i,\pi/d_i]$ 内。第~\ref{sec:curve} 节稍宽的扇形允许在该方向取闭角邻域，端点也不例外。对所有块取共同的小扇形。用常因子将两条 Hankel 列的行列式归一为一，所得矩阵 $V_i$ 满足 $M_{d_i}(x_i)=V_i C_i$，其中 $C_i\in\SL(\C)$ 为常矩阵。选择与 $w_i$ 对应的 $P_i$ 符号，令}
\[
            L_i=V_i\diag(\ee^{-P_i},\ee^{P_i}).
\]
\Bi{For finite $x_i$ use $L_i=M_{d_i}(x_i)$ and $C_i=I$. For the scalar coordinates put $L_{r+j}=\exp(y_j-P_{r+j})$ and $C_{r+j}=1$. Every entry of $L$ has a full asymptotic Laurent expansion in $s$, uniformly on the closed sector. Indeed the order of a pole of $w_i$ on this cover is divisible by four, so all prefactors have Laurent expansions and the remaining exponential is a holomorphic unit. On a slightly narrower sector these expansions can be differentiated to any fixed order. We retain such a margin throughout and take a finite covering of the circle of directions.}%
{若 $x_i$ 有限则取 $L_i=M_{d_i}(x_i)$ 和 $C_i=I$。标量坐标取 $L_{r+j}=\exp(y_j-P_{r+j})$ 和 $C_{r+j}=1$。在闭扇形上，$L$ 的每一项都有关于 $s$ 的全阶一致渐近 Laurent 展开。因为覆盖上 $w_i$ 的极点阶是四的倍数，各前因子都有 Laurent 展开，所剩指数因子是全纯单位。在稍窄扇形上可逐项求任意固定阶导数。下文始终留出这样的余量，再用有限个扇形覆盖全部方向。}

\Bi{The additive group generated by the $P_i$ is free abelian of rank $m=m_p$. Choose a basis $Q_1,\ldots,Q_m$, write $P_i=a_i\cdot Q$ and put $T^{a_i}=\prod T_j^{a_{ij}}$. Define a homomorphism $\tau:\GM^m\to G$ with coordinates $\diag(T^{a_i},T^{-a_i})$ and $T^{a_{r+j}}$. We have the exact identity and the asymptotic expansion}%
{$P_i$ 生成的加法群是秩 $m=m_p$ 的自由阿贝尔群。选基 $Q_1,\ldots,Q_m$，写 $P_i=a_i\cdot Q$，记 $T^{a_i}=\prod T_j^{a_{ij}}$。定义同态 $\tau:\GM^m\to G$，其坐标为 $\diag(T^{a_i},T^{-a_i})$ 与 $T^{a_{r+j}}$。于是有精确等式及渐近展开}
\begin{equation}\label{eq:sector}
             g=L\,\tau(\ee^Q)C,\qquad L\sim\widehat L\in G(\C((s))).
\end{equation}
\Bi{The determinant identities persist under expansion. If $m=0$ use the trivial group.}%
{行列式恒等式在取展开后仍成立。若 $m=0$，环面取平凡群。}

\begin{lem}\label{lem:formal}
\Bi{For independent Laurent symbols $T_j$ the map}%
{对相互独立的 Laurent 符号 $T_j$，下列映射是单射。}
\begin{equation}\label{eq:inject}
 K[G]\longrightarrow\C((s))[T_1^{\pm1},\ldots,T_m^{\pm1}],
             \qquad F\longmapsto F(\widehat L\,\tau(T)C)
\end{equation}
\Bi{is injective.}{}
\end{lem}
\begin{prf}
\Bi{Choose $z$ rational on $X$ with a simple zero at $p$. Extend the derivation by $D=(Dz)(4s^3)^{-1}\partial_s$ on Laurent series and $DT_j=(DQ_j)T_j$. Differentiating the exact factorization cancels the exponentials. In particular, if $A_i^*$ is the coefficient matrix in \eqref{eq:diff},}%
{选取在 $p$ 有单零点的有理局部参数 $z$。在 Laurent 级数上令 $D=(Dz)(4s^3)^{-1}\partial_s$，并规定 $DT_j=(DQ_j)T_j$。对精确分解求导即可消去指数。若 $A_i^*$ 是式~\eqref{eq:diff} 中的系数矩阵，则}
\[
 DL_i=A_i^*L_i-L_i\diag(DP_i,-DP_i),\qquad
 DL_{r+j}=D(y_j-P_{r+j})L_{r+j}.
\]
\Bi{Take expansions in these equations. The formal tuple in \eqref{eq:inject} now satisfies \eqref{eq:diff}. Apply Proposition~\ref{pr:pv}. No summation of a possibly divergent series is involved.}%
{在这些等式中取展开，式~\eqref{eq:inject} 中的形式元组即满足式~\eqref{eq:diff}。应用命题~\ref{pr:pv} 即可，无须对可能发散的级数求和。}
\end{prf}

\subsection{\Bi{Producing an equation with a nonzero leading term}{构造首项非零的方程}}
\Bi{Let $I\subset K[G]$ be the ideal of the given list of equations, without taking its radical. On a fixed sector suppose that the Zariski closure of}%
{记 $I\subset K[G]$ 为所给方程生成的理想，不取根理想。在固定扇形上，设下列集合在 $G_K$ 中的 Zariski 闭包是真子集。}
\begin{equation}\label{eq:closure}
                      Z C^{-1}\tau(\GM^m)
\end{equation}
\Bi{is proper in $G_K$. This is automatic if $c>m$, by the dimension of the source of multiplication. We claim that some $H\in I$ and constants $b>0$, $N\ge0$ satisfy}%
{若 $c>m$，从乘法映射源空间的维数就可知这一点。我们断言存在 $H\in I$ 和常数 $b>0$、$N\ge0$，使得在该扇形靠近顶点处有}
\begin{equation}\label{eq:lower}
                           |H(g(s))|\ge b |s|^N
\end{equation}
\Bi{near the vertex of this sector.}{}

\Bi{Indeed, with $Y$ the universal point of $G$, the map}%
{事实上，以 $Y$ 表示 $G$ 的通用点，考虑映射}
\[
          K[G]\longrightarrow(K[G]/I)[T^{\pm1}],
        \qquad F\longmapsto F(Y C^{-1}\tau(T))\bmod I
\]
\Bi{has nonzero kernel. Over an algebraic closure take a nonzero function vanishing on \eqref{eq:closure}. Its image is nilpotent, so a power lies in the kernel and remains nonzero by geometric integrality. Kernels of linear maps commute with field extension. Choose a nonzero $F$ in the kernel over $K$. Expand}%
{其核非零。在代数闭包上取一个在式~\eqref{eq:closure} 上消失的非零函数。其像幂零，故有一个幂在核中，由几何整性该幂仍非零。线性映射的核与扩域相容。因此可在 $K$ 上的核中取 $F\ne0$。展开}
\[
                     F(Y\tau(T))=\sum_w F_w(Y)T^w.
\]
\Bi{At least one $F_w$ is nonzero. Then $F_w(YC^{-1})\in I$ and $F_w(Y\tau(T))=T^w F_w(Y)$ by comparing coefficients twice. There is a nonzero function $W$ of weight $-w$. In a polynomial representative take a monomial of weight $w$, swap the two columns in each matrix variable and invert each scalar variable. Every factor remains nonzero in the coordinate domain. For $w=0$ take $W=1$. Now $H_0=W F_w$ is invariant, so $H(Y)=H_0(YC^{-1})$ lies in $I$ and}%
{至少有一个 $F_w$ 非零。两次比较系数得 $F_w(YC^{-1})\in I$ 和 $F_w(Y\tau(T))=T^w F_w(Y)$。存在权为 $-w$ 的非零函数 $W$。在多项式代表中取权 $w$ 的一个单项式，交换每个矩阵变量的两列并对标量变量取逆，所得各因子在坐标整环中均非零。若 $w=0$ 则取 $W=1$。于是 $H_0=W F_w$ 不变，故 $H(Y)=H_0(YC^{-1})$ 属于 $I$，而且}
\[
 H(g)=H_0(L),\qquad
 H_0(\widehat L)=H(\widehat L\,\tau(T)C)\ne0 .
\]
\Bi{The last inequality follows from Lemma~\ref{lem:formal}. A nonzero first Laurent coefficient gives \eqref{eq:lower}, also when its exponent is negative. If $I$ is the unit ideal one can simply take $H=1$.}%
{最后的不等式来自引理~\ref{lem:formal}。首个非零 Laurent 系数给出式~\eqref{eq:lower}，负次幂的情形也包括在内。若 $I$ 为单位理想，可直接取 $H=1$。}

\begin{prf}[\Bi{Proof of Theorem~\ref{th:rank}}{定理~\ref{th:rank} 的证明}]
\Bi{Away from finitely many poles of the coefficients expressing $H$ in the generators, a hit forces $H(g)=0$. Estimate \eqref{eq:lower} excludes every sufficiently close hit. Use the finite sector cover. At a point where all arguments are finite the rank is zero, even if a coefficient has a pole. The global assertion follows by compactness.}%
{避开将 $H$ 表示为生成元组合时各系数的有限个极点，每个命中点都使 $H(g)=0$。式~\eqref{eq:lower} 排除了充分接近顶点的全部命中点。再用有限扇形覆盖即可。各自变量都有限时，即使某个系数有极点，主部秩也为零。紧性给出整体结论。}
\end{prf}

\begin{cor}\label{cor:dense}
\Bi{In a single matrix block, take an irreducible hypersurface over $K$. On any nonempty Zariski open set of $X$ where its closure is used as the target, every infinite subset of the graph hits is Zariski dense in that closure.}%
{对单个矩阵块，取 $K$ 上的不可约超曲面。在 $X$ 上任一非空 Zariski 开集中以其闭包为目标，则解图像上命中点的任一无限子集在该闭包中 Zariski 稠密。}
\end{cor}
\begin{prf}
\Bi{A proper closed subset has vertical components over finitely many points and remaining components of generic codimension at least two. Here $m_p\le1$.}%
{真闭子集的垂直分支只在有限个参数点上，其余分支的泛纤维余维至少二。此时 $m_p\le1$。}
\end{prf}

\section{\Bi{Projective targets and repeated labels}{射影目标与重复标号}}\label{sec:proj}
\Bi{Take only matrix blocks. In each fix $v_i\in\C^2\setminus\{0\}$ and a nonzero homogeneous form $F_i\in K[Y,Z]$ of degree $k_i\ge1$. With $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ put}%
{本节只取矩阵块。每块固定 $v_i\in\C^2\setminus\{0\}$ 和非零齐次式 $F_i\in K[Y,Z]$，次数 $k_i\ge1$。令 $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$，记}
\[
 b_i=JM_{d_i}(x_i)v_i,\qquad
 R_i=\frac{|F_i(b_i)|}{\norm{F_i}_{\rm cf}\norm{b_i}_2^{k_i}} ,
\]
\Bi{where the coefficient norm is the largest absolute coefficient at the parameter point. Locally divide out the common order of the coefficients. The expression is unchanged by rescaling either the form or the vector.}%
{其中系数范数为该参数点上各系数绝对值的最大值。局部约去系数的公共阶。对齐次式或向量作非零数乘都不改变此量。}

\begin{thm}\label{th:sep}
\Bi{Under the distinct-label hypothesis, if $m_p<r$ then in a punctured neighborhood of $p$ there are $c_0>0$, $N\ge0$ with}%
{设标号两两不同。若 $m_p<r$，则存在 $c_0>0$、$N\ge0$，在 $p$ 的一个穿孔邻域内有}
\begin{equation}\label{eq:dist}
                         \max_i R_i\ge c_0|z|^N .
\end{equation}
\Bi{If this rank condition holds at every common pole of all $x_i$, the simultaneous zero set is finite.}%
{若在所有 $x_i$ 的每一个共同极点都满足此秩条件，则同时命中点只有有限多个。}
\end{thm}
\begin{prf}
\Bi{On a single block each condition $F_i(JY_i v_i)=0$ is a finite union of cosets over $\overline K$. Indeed an invertible matrix sends an input line to a prescribed output line exactly when it is upper triangular in adapted frames. With determinant one this leaves two parameters. The joint codimension is therefore $r$, so finiteness follows already from Theorem~\ref{th:rank}. At any other pole at most $r-1$ phases have a polar part.}%
{在 $\overline K$ 上，单块条件 $F_i(JY_i v_i)=0$ 是有限个陪集的并。选取适配基之后，可逆矩阵将给定输入线送到指定输出线恰好等价于矩阵为上三角。行列式为一时剩两个参数。联合余维因此为 $r$，有限性已由定理~\ref{th:rank} 得到。非共同极点至多有 $r-1$ 个相位含主部。}

\Bi{For the estimate normalize coefficients at $p$ to have bounded norm bounded away from zero. Work on a sector of \eqref{eq:sector} with $h=|s|<1$. Let $e_\pm$ denote the coordinate vectors, $w_{i,\sigma}=J L_i e_\sigma$ and $\alpha_{i,\sigma}=(C_i v_i)_\sigma$. Then}%
{为证明定量估计，在 $p$ 处归一化系数，使其范数有正的上下界。在式~\eqref{eq:sector} 的一个扇形内令 $h=|s|<1$。以 $e_\pm$ 表示两个坐标向量，令 $w_{i,\sigma}=J L_i e_\sigma$、$\alpha_{i,\sigma}=(C_i v_i)_\sigma$。于是}
\[
 b_i=\sum_{\sigma=\pm1}\alpha_{i,\sigma}\ee^{\sigma P_i}w_{i,\sigma},
 \qquad \norm{w_{i,\sigma}}\ll h^{-B},\qquad |F_i(w_{i,\sigma})|\gg h^B
\]
\Bi{for some common $B\ge0$. For the last inequality, the nonzero polynomial $F_i(JY_i C_i^{-1}e_\sigma)$ maps in \eqref{eq:inject} to a single monomial times $F_i(J\widehat L_i e_\sigma)$. This gives a nonzero leading term even when a target has multiple roots.}%
{其中 $B\ge0$ 可统一选取。最后一个不等式来自式~\eqref{eq:inject}。非零多项式 $F_i(JY_i C_i^{-1}e_\sigma)$ 的像是一个单项式乘 $F_i(J\widehat L_i e_\sigma)$，因此即使目标有重根也有非零首项。}

\Bi{Choose $D>1+B\max k_i$. If $|\ee^{\sigma P_i}|>h^{-D}$, then either the corresponding coefficient is zero and only the other column remains, or a rescaling gives $w_{i,\sigma}+O(h^{2D})w_{i,-\sigma}$. The change in the form in the latter case is $O(h^{2D-k_iB})=o(h^B)$. In both cases $R_i\gg h^{(1+k_i)B}$.}%
{取 $D>1+B\max k_i$。若 $|\ee^{\sigma P_i}|>h^{-D}$，则相应系数为零时只剩另一列，否则缩放后得到 $w_{i,\sigma}+O(h^{2D})w_{i,-\sigma}$。后一种情形中齐次式的变化量为 $O(h^{2D-k_iB})=o(h^B)$。两者都给出 $R_i\gg h^{(1+k_i)B}$。}

\Bi{Otherwise all matrix entries are $O(h^{-B-D})$. Express the function $H$ of \eqref{eq:lower} in the ideal as \[H(Y)=\sum_i A_i(Y)F_i(JY_i v_i).\] The multipliers have polynomial representatives with meromorphic coefficients. Thus $h^{N_0}\ll |H(g)|\ll h^{-E}\max_i R_i$ for some $N_0,E$. Combine the finitely many sectors and use $h=|z|^{1/4}$, rounding the exponent up. This proof does not specify an effective radius or constant.}%
{其余情形下，各个矩阵条目均为 $O(h^{-B-D})$。把式~\eqref{eq:lower} 所给的函数写作 \[H(Y)=\sum_i A_i(Y)F_i(JY_i v_i).\] 各乘子有亚纯系数的多项式代表，故存在 $N_0,E$ 使 $h^{N_0}\ll |H(g)|\ll h^{-E}\max_i R_i$。合并有限个扇形，使用 $h=|z|^{1/4}$ 并将指数向上取整即可。这里未给出有效半径和乘法常数。}
\end{prf}

\Bi{The same conclusion holds for the maximum of the chordal distances to the nearest root lines. Indeed normalize both representatives to unit length and choose their phases to minimize Euclidean separation, which is at most $\sqrt2$ times chordal distance. The normalized forms have a uniform Lipschitz bound on the unit ball depending only on the degree.}%
{把左侧换成各块到最近根线的弦距之最大值，结论仍成立。将两个代表元归一化为单位向量，再选择相位使欧氏距离最小，该距离至多为弦距的 $\sqrt2$ 倍。归一化齐次式在单位球上的 Lipschitz 常数有只依赖次数的上界。}

\begin{thm}\label{th:two}
\Bi{Allow repeated labels for two blocks. Suppose that at each common pole $t_2=q_p t_1+O(1)$ on a local cover, $q_p\in\Q^\times$. There are infinitely many simultaneous hits exactly when all three conditions hold.}%
{对两个块允许标号重复。设在每个共同极点的局部覆盖上有 $t_2=q_p t_1+O(1)$，$q_p\in\Q^\times$。同时命中点无穷多当且仅当下列三个条件同时成立。}
\begin{enumerate}
\item $d_1=d_2=d,\quad x_2=\zeta x_1,\quad \zeta^d=1$.
\item $[v_2]=[D_\zeta v_1]$.
\item \Bi{$F_1(Y,Z)$ and $F_2(\zeta^{-1}Y,Z)$ have a common factor of positive degree over $K$.}%
{$F_1(Y,Z)$ 与 $F_2(\zeta^{-1}Y,Z)$ 在 $K$ 上有正次数公因子。}
\end{enumerate}
\end{thm}
\begin{prf}
\Bi{Distinct labels give finiteness by Theorem~\ref{th:sep}. Otherwise use \eqref{eq:rotation} to pull the second input back to $D_\zeta^{-1}v_2$ and the form back as in condition 3. Two distinct input lines and prescribed distinct images leave just one parameter. Equal images are impossible for distinct inputs. Thus if condition 2 fails the codimension in one block is at least two and Theorem~\ref{th:rank} applies. For a common input, a nonzero homogeneous resultant excludes all but finitely many specializations when condition 3 fails.}%
{若标号不同，定理~\ref{th:sep} 给出有限性。否则由式~\eqref{eq:rotation} 将第二个输入拉回到 $D_\zeta^{-1}v_2$，齐次式按条件 3 拉回。两条不同输入线指定不同像后只剩一个参数，指定相同像则不可能。因此条件 2 失败时单块余维至少二，可用定理~\ref{th:rank}。输入相同时，若条件 3 失败，非零齐次结式排除除有限个特化点外的所有参数。}

\Bi{Conversely choose a linear factor $\lambda$ of a common factor on a finite cover, and a point above a pole of $x_1$. By \eqref{eq:lines}, at most two of the $d$ possible centers have a zero coefficient in the expansion of $v_1$ in the corresponding basis. Choose another center. Both coefficients are nonzero. Taking a local inverse branch over $t\to+\infty$ is possible since $x_1$ has a pole. Each column tested by $\lambda J$ after removal of its full exponential has a nonzero leading Puiseux term, as in the preceding proof applied on the cover. Removing the full phase instead of its polar part only changes a holomorphic unit. The equation therefore reads}%
{反之，在有限覆盖上取公因子的一个线性因子 $\lambda$，并取 $x_1$ 的一个极点的原像。由式~\eqref{eq:lines}，在 $d$ 个中心方向中，至多两个方向使 $v_1$ 在相应基下有零系数。另选一个中心，两个系数都非零。因 $x_1$ 有极点，可在 $t$ 趋于正实无穷时取局部逆支。在覆盖上应用前证，去掉完整指数因子后的两列经 $\lambda J$ 作用均有非零 Puiseux 首项。去完整相位与仅去主部相差一个全纯单位。因此方程形如}
\[
       \ee^{2\ii t}=A t^\kappa(1+O(t^{-\epsilon})),
                   \qquad A\ne0,\quad\kappa\in\Q,\quad\epsilon>0 .
\]
\Bi{The error is analytic on a sector. Take logarithms near the positive ray. On each circle of radius $1/4$ about $T_j=\pi j+(\log A+\kappa\log(\pi j))/(2\ii)$ the equation becomes $2\ii(t-T_j)=o(1)$ uniformly as $j\to+\infty$. Rouché's theorem gives a root inside each disk for large $j$. The cover has finite fibers.}%
{误差在扇形上解析。沿正实射线附近取对数。令 $T_j=\pi j+(\log A+\kappa\log(\pi j))/(2\ii)$，在以 $T_j$ 为中心、半径 $1/4$ 的圆周上，方程可写为 $2\ii(t-T_j)=o(1)$，误差当 $j\to+\infty$ 时一致趋零。由 Rouché 定理，对充分大的 $j$，每个圆盘内有根。覆盖的纤维有限。}
\end{prf}

\Bi{This includes, on all branches, the curves $t_2=q t_1+a$ and $t_2^2=q^2 t_1^2+a$ for $q\in\Q^\times$, $a\in\C$. At their common poles the second curve has $t_2=\pm q t_1+O(1/t_1)$. A relation at a single end only gives a local conclusion there.}%
{这包括 $q\in\Q^\times$、$a\in\C$ 时 $t_2=q t_1+a$ 和 $t_2^2=q^2t_1^2+a$ 的全部分支。第二条曲线在共同极点处满足 $t_2=\pm q t_1+O(1/t_1)$。若关系仅在一个无穷端成立，则只能在该处得到局部结论。}

\section{\Bi{A sharp power for affine relations}{仿射关系的最佳统一幂次}}\label{sec:cubic}
\Bi{For an affine comparison one can sharpen the separation argument using three terms of the zero expansions. We give the details for complex coefficients and arbitrary branches. For the classical expansions see \cite[10.17, 10.21]{DLMF} and \cite[Section 3.3.1]{Gil}.}%
{对仿射关系，将零点展开保留三项即可得到更精确的分离界。这里处理复系数和任意分支。经典展开见文献~\cite[10.17, 10.21]{DLMF} 及~\cite[第 3.3.1 节]{Gil}。}

\begin{thm}\label{th:cubic}
\Bi{Let $\nu_i\in\Q\setminus\Z$, $|\nu_i|\ne1/2$, and let $\ZZ_i$ be the nonzero zeros on all branches of a fixed nontrivial complex combination of $J_{\nu_i},J_{-\nu_i}$, $i=1,2$. Fix $q\in\Q^\times$ and $a\in\C$. Unless $q^2=1$, $a=0$ and $\nu_1^2=\nu_2^2$ all hold, for all $\alpha\in\ZZ_1$, $\beta\in\ZZ_2$ with $|\alpha|$ sufficiently large,}%
{设 $\nu_i\in\Q\setminus\Z$ 且 $|\nu_i|\ne1/2$。对 $i=1,2$，记 $\ZZ_i$ 为 $J_{\nu_i},J_{-\nu_i}$ 的一个固定非平凡复线性组合在所有分支上的非零零点集。固定 $q\in\Q^\times$ 和 $a\in\C$。除非 $q^2=1$、$a=0$、$\nu_1^2=\nu_2^2$ 三者同时成立，否则当 $\alpha\in\ZZ_1$、$\beta\in\ZZ_2$ 且 $|\alpha|$ 充分大时，一致地有}
\[
                         |\beta-q\alpha-a|\gg|\alpha|^{-3}.
\]
\Bi{The exponent cannot be decreased uniformly, even for positive poles of zero-initial solutions of \eqref{eq:ode} of two different degrees, in the variables $t_i$.}%
{即使仅考虑两个不同次数的式~\eqref{eq:ode} 的零初值解的正极点，并在 $t_i$ 变量中比较，该指数也不能统一降低。}
\end{thm}

\begin{prf}
\Bi{Rational orders give only finitely many coefficient pairs up to scalar under continuation and reflection through the origin. Thus it suffices to analyze the closed right half-plane for each pair. In a slightly wider sector put $\mu=4\nu^2$ and write the solution in the form}%
{阶数有理，解析延拓及绕原点转半圈只产生有限多组相差常数倍意义下的系数。因此只需对各组系数考察闭右半平面。在稍宽扇形上令 $\mu=4\nu^2$，将解写成}
\[
 t^{-1/2}(c_+\ee^{\ii t}S_+(t)+c_-\ee^{-\ii t}S_-(t)),\qquad
 S_\pm(t)\sim\sum_{j\ge0}\frac{(\pm\ii)^j\prod_{k=1}^j(\mu-(2k-1)^2)}
                                      {j!\,8^j t^j}.
\]
\Bi{These are actual Hankel amplitudes after constant factors have been absorbed. If one coefficient vanishes there are no large zeros. Otherwise choose $\delta$ with $\ee^{2\ii\delta}=-c_-/c_+$ and logarithms of $S_\pm$ tending to zero. All large zeros satisfy}%
{这里 $S_\pm$ 是抽去常因子后的实际 Hankel 振幅。若某系数为零则没有大零点。否则取 $\ee^{2\ii\delta}=-c_-/c_+$，并选趋于零的 $\log S_\pm$。所有充分大的零点均满足}
\[
 t=K+\frac{\log S_-(t)-\log S_+(t)}{2\ii},\qquad K=\pi n+\delta,\quad n\in\Z.
\]
\Bi{Conversely for every sufficiently large positive $n$ this equation has one zero near $K$ by Rouché on $|t-K|=1/4$. Set $Q_\nu=\nu^2-1/4$, $a_\nu=Q_\nu/2$, $b_\nu=Q_\nu(Q_\nu-6)/24$. Expanding the logarithms gives the correction $-a_\nu/t-b_\nu/t^3+O(t^{-5})$. Indeed the first three real Hankel coefficients are $Q_\nu/2$, $Q_\nu(Q_\nu-2)/8$, $Q_\nu(Q_\nu-2)(Q_\nu-6)/48$, and even powers cancel. Substitution first gives $t=K+O(1/K)$ and then}%
{反之，对每个充分大的正整数 $n$，在 $|t-K|=1/4$ 上用 Rouché 定理可知该方程在圆内恰有一根。令 $Q_\nu=\nu^2-1/4$，$a_\nu=Q_\nu/2$，$b_\nu=Q_\nu(Q_\nu-6)/24$。展开对数得修正项 $-a_\nu/t-b_\nu/t^3+O(t^{-5})$。事实上前三个实 Hankel 系数为 $Q_\nu/2$、$Q_\nu(Q_\nu-2)/8$、$Q_\nu(Q_\nu-2)(Q_\nu-6)/48$，偶次幂相消。代入先得 $t=K+O(1/K)$，再得}
\begin{equation}\label{eq:mc}
 \begin{aligned}
 t&=K+A_\nu/K+B_\nu/K^3+O(K^{-5}),\\
 A_\nu&=-a_\nu=(1-\mu)/8,\qquad
 B_\nu=-a_\nu^2-b_\nu=A_\nu(7\mu-31)/48 .
 \end{aligned}
\end{equation}
\Bi{Reflection preserves this form with signed centers. If the asserted bound fails, pass to a sequence with $|\alpha|\to\infty$ and scaled residual tending to zero, and fix two of the finitely many strings. The center difference $K_2-qK_1-a$ tends to zero and belongs to a fixed translate of a discrete lattice since $q$ is rational. Thus it is eventually zero. Write $K=K_1$. Then}%
{反射后采用带符号的中心，展开形式不变。若所求界失败，取 $|\alpha|\to\infty$ 且缩放残差趋零的序列，进而固定有限多串中的两串。中心差 $K_2-qK_1-a$ 趋于零，又因 $q$ 有理而属于离散格的一个固定平移，故最终为零。记 $K=K_1$，则}
\[
\begin{aligned}
 \beta-q\alpha-a
   &= (A_2/q-qA_1)K^{-1}-aA_2q^{-2}K^{-2}\\
   &\quad+((a^2 A_2+B_2)/q^3-qB_1)K^{-3}+O(K^{-4}).
\end{aligned}
\]
\Bi{Vanishing of the first two coefficients forces $A_2=q^2 A_1$ and $a=0$. Then $B_2-q^4 B_1=A_2(q^2-1)/2$, which cannot vanish outside the excluded case.}%
{前两项系数为零迫使 $A_2=q^2 A_1$ 和 $a=0$。此时 $B_2-q^4 B_1=A_2(q^2-1)/2$，在所排除的情形之外不可能再为零。}

\say{Sharpness.}{最优性。}
\Bi{Use $J_{-1/4}$ and $J_{-1/14}$. For $J_\nu$ the centers are $\pi(n+\nu/2-1/4)$. Put $q=8/7$ and take the positive roots $\alpha_j,\beta_j$ near the centers}%
{取 $J_{-1/4}$ 和 $J_{-1/14}$。对 $J_\nu$，中心为 $\pi(n+\nu/2-1/4)$。令 $q=8/7$，在下列中心附近分别取正根 $\alpha_j,\beta_j$}
\[
                   K=\pi(7j+5/8),\qquad qK=\pi(8j+5/7).
\]
\Bi{For large $j$ these are uniquely specified by the disks above and real by conjugation, without an indexing convention for negative orders. Now $A_1=3/32$, $A_2=6/49=q^2 A_1$, so}%
{当 $j$ 充分大时，上述圆盘唯一指定两根，共轭对称性保证根为实数，无须选定负阶零点的编号。此时 $A_1=3/32$，$A_2=6/49=q^2 A_1$，故}
\begin{equation}\label{eq:sharp}
 \lim_{j\to\infty}\alpha_j^3(\beta_j-\tfrac87\alpha_j)
          =\frac{A_2(q^2-1)}{2q^3}=\frac{45}{3584}.
\end{equation}
\Bi{By \eqref{eq:AB} these are the phases of poles for $d=4,14$, respectively. The limit establishes optimality of the exponent.}%
{据式~\eqref{eq:AB}，它们分别为 $d=4,14$ 时的极点相位。该极限证明指数最优。}
\end{prf}

\section{\Bi{A ratio that never occurs}{一族绝不出现的比例}}\label{sec:exact}
\Bi{On the positive axis, $A_d(x)$ is proportional to $\sqrt{x}J_{-1/d}(t)$ and hence to $t^{1/d}J_{-1/d}(t)$. The identity $(t^{-\tau}J_\tau)'=-t^{-\tau}J_{\tau+1}$ \cite[10.6]{DLMF} gives}%
{在正半轴，$A_d(x)$ 与 $\sqrt{x}J_{-1/d}(t)$ 成比例，因而也与 $t^{1/d}J_{-1/d}(t)$ 成比例。由恒等式 $(t^{-\tau}J_\tau)'=-t^{-\tau}J_{\tau+1}$~\cite[10.6]{DLMF} 得}
\begin{equation}\label{eq:S}
  \{2x^{d/2}/d:x\in S_d\}=Z_{-1/d}\cup Z_{1-1/d},\qquad
                 Z_\tau=\{X>0:J_\tau(X)=0\}.
\end{equation}
\Bi{The first set on the right comes from poles, the second from zeros. A solution and its derivative have no common zero unless the solution vanishes identically.}%
{右侧第一组来自极点，第二组来自零点。非零线性解与其导数没有公共零点。}

\begin{thm}\label{th:adj}
\Bi{Let $-1/2<\sigma\le0$. If $X,Y\in Z_\sigma\cup Z_{\sigma+1}$ and $q$ is a positive integer, then $qY\ne(q+1)X$.}%
{设 $-1/2<\sigma\le0$。若 $X,Y\in Z_\sigma\cup Z_{\sigma+1}$ 且 $q$ 为正整数，则 $qY\ne(q+1)X$。}
\end{thm}

\subsection{\Bi{Two shifts and their errors}{两种平移及误差}}
\Bi{Call $\sigma$ the lower order and $\sigma+1$ the upper order, denoted by signs $-$ and $+$. Define}%
{称 $\sigma$ 为低阶，$\sigma+1$ 为高阶，分别记作 $-$ 和 $+$。定义}
\[
\begin{gathered}
 b=\tfrac14+\tfrac\sigma2\in(0,\tfrac14],\quad c=\tfrac12-b,\qquad
 \delta_-=-c,\quad \delta_+=b,\\
 Q_-=|\sigma^2-\tfrac14|=2b-4b^2,\qquad
 Q_+=|(\sigma+1)^2-\tfrac14|=2b+4b^2 .
\end{gathered}
\]
\Bi{In particular $Q_-\le c$, $Q_+\le3b$ and $Q_-+Q_+=4b\le1$. For either order $\tau$, set $w(t)=\sqrt t J_\tau(t)$ and use a continuous Prüfer angle $w=R\cos\theta$, $w'=-R\sin\theta$, $R>0$. Choose the lift with $\theta(t)-t+\pi\tau/2+\pi/4\to0$, possible by the large argument expansions for the function and its derivative \cite[10.17.3, 10.17.9]{DLMF}. The Bessel equation gives}%
{特别地，$Q_-\le c$，$Q_+\le3b$，且 $Q_-+Q_+=4b\le1$。对任一阶 $\tau$，令 $w(t)=\sqrt t J_\tau(t)$，取连续 Prüfer 角 $w=R\cos\theta$、$w'=-R\sin\theta$，其中 $R>0$。由函数及导数的大变量展开~\cite[10.17.3, 10.17.9]{DLMF}，可以选取满足 $\theta(t)-t+\pi\tau/2+\pi/4\to0$ 的分支。贝塞尔方程给出}
\[
 \theta'=1-\frac{\tau^2-1/4}{t^2}\cos^2\theta,\qquad
 E_\tau(X):=\theta(X)-X+\pi\tau/2+\pi/4
 =(\tau^2-\tfrac14)\int_X^\infty\frac{\cos^2\theta(t)}{t^2}\dd t .
\]
\Bi{At a root $X$ of order $s\in\{-,+\}$, write $E_s$ for the corresponding correction. Then}%
{在属于 $s\in\{-,+\}$ 这一阶的根 $X$ 处，以 $E_s$ 表示相应的修正量。于是}
\begin{equation}\label{eq:grid}
 X+E_s(X)\in\pi(\Z+\delta_s),\qquad
        0<\pm E_\pm(X)< Q_\pm/X.
\end{equation}
\Bi{For $Y>X$ of the same order,}%
{对同一阶的 $Y>X$，有}
\begin{equation}\label{eq:between}
       0< |E_s(X)|-|E_s(Y)| < Q_s(1/X-1/Y).
\end{equation}
\Bi{Strictness follows since $\cos^2\theta$ cannot be identically zero or one on an interval by the differential equation. The series of $J_\tau$ has no zero for $0<X\le2\sqrt{\tau+1}$ in this range of orders. After removing the positive prefactor the consecutive term ratio in absolute value is $X^2/(4(j+1)(j+\tau+1))$. Pair the alternating terms starting at $j=0$. Only the first pair can sum to zero. Upper roots exceed 2. A lower root first exceeds 1, so $X+E_-(X)>0$ by $Q_-\le1/4$. Thus $X>\pi(1-c)>\pi/2$ by \eqref{eq:grid}.}%
{因微分方程排除了 $\cos^2\theta$ 在区间上恒为零或一的可能，故不等式严格。对这些阶，$J_\tau$ 的级数在 $0<X\le2\sqrt{\tau+1}$ 无零点。去掉正前因子后，相邻两项的绝对值之比为 $X^2/(4(j+1)(j+\tau+1))$。从 $j=0$ 起将交错项两两配对，只有首对的和可能为零。因此高阶根大于 2。低阶根先有 $X>1$，因 $Q_-\le1/4$ 得 $X+E_-(X)>0$，再由式~\eqref{eq:grid} 得 $X>\pi(1-c)>\pi/2$。}

\Bi{One sharper estimate at a root is useful. Multiply the following identity by $t^{-2}$ and integrate from $X$ to infinity.}%
{在根处还可得到较精细的估计。将下式乘 $t^{-2}$，从 $X$ 积分到无穷。}
\[
 \cos(2\theta)=\tfrac12(\sin(2\theta))'
     +(\tau^2-\tfrac14)t^{-2}\cos(2\theta)\cos^2\theta.
\]
\Bi{The boundary term vanishes since $\sin(2\theta(X))=0$. The integral of $t^{-2}\cos(2\theta)$ has modulus at most $1/(2X^2)+Q_s/(3X^3)$. As $Q_s\le3/4$,}%
{因 $\sin(2\theta(X))=0$，分部积分的边界项为零。$t^{-2}\cos(2\theta)$ 的积分模至多为 $1/(2X^2)+Q_s/(3X^3)$。由 $Q_s\le3/4$ 得}
\begin{equation}\label{eq:better}
 X|E_s(X)|\le Q_s\left(\frac12+\frac1{4X}+\frac{Q_s}{6X^2}\right)
 <\begin{cases}
   3Q_s/4 & (X>3/2),\\
   2Q_s/3 & (X>2).
 \end{cases}
\end{equation}
\Bi{Each line is a valid implication on its indicated range.}%
{两行分别在所列范围内成立。}

\subsection{\Bi{Excluding consecutive ratios}{排除相邻整数之比}}
\begin{prf}[\Bi{Proof of Theorem~\ref{th:adj}}{定理~\ref{th:adj} 的证明}]
\Bi{Suppose $qY=pX$ with $p=q+1$. Set $r=p/q\in(1,2]$, $t=Y-X=X/q$. For orders $s,s'$ of $X,Y$ put $e=|E_s(X)|$, $f=|E_{s'}(Y)|$. By \eqref{eq:grid},}%
{假设 $qY=pX$ 且 $p=q+1$。令 $r=p/q\in(1,2]$，$t=Y-X=X/q$。设 $X,Y$ 的阶分别为 $s,s'$，记 $e=|E_s(X)|$，$f=|E_{s'}(Y)|$。由式~\eqref{eq:grid}，}
\[
         q E_{s'}(Y)-p E_s(X)\in\pi(\Z+q\delta_{s'}-p\delta_s).
\]
\Bi{If $s=s'$, $D=pe-qf=e+q(e-f)>0$ belongs to $\pi(\Z+|\delta_s|)$. But by \eqref{eq:between} we have $DX<2Q_s$. This contradicts $D\ge\pi|\delta_s|$, using $X>3/2$, $Q_-\le c$ for the lower order and $X>2$, $Q_+\le3b$ for the upper.}%
{若 $s=s'$，则 $D=pe-qf=e+q(e-f)>0$ 属于 $\pi(\Z+|\delta_s|)$。但由式~\eqref{eq:between} 得 $DX<2Q_s$。对低阶用 $X>3/2$、$Q_-\le c$，对高阶用 $X>2$、$Q_+\le3b$，均与 $D\ge\pi|\delta_s|$ 矛盾。}

\Bi{For different orders, $D=pe+qf$ belongs to $\pi(|\delta_s|+\tfrac12\Z)$ by taking the sign of the displayed difference that makes it positive. Thus $D\ge\pi|\delta_s|$. Also $e+f<1/2$ by \eqref{eq:better} and $Q_-+Q_+\le1$. If the lower root comes first, $t+e+f$ is an odd half-integer multiple of $\pi$, hence $t>1$. Since $b\le c$,}%
{若两阶不同，将上式的差取正号后得 $D=pe+qf\in\pi(|\delta_s|+\tfrac12\Z)$，故 $D\ge\pi|\delta_s|$。式~\eqref{eq:better} 及 $Q_-+Q_+\le1$ 给出 $e+f<1/2$。若低阶根在先，则 $t+e+f$ 为 $\pi/2$ 的奇数倍，故 $t>1$。由 $b\le c$ 得}
\[
               Dt=r(eX)+r^{-1}(fY)<\tfrac34 c(r+3/r)\le3c .
\]
\Bi{This contradicts $D\ge\pi c$. In the reverse order $t-e-f$ is an odd half-integer multiple of $\pi$ greater than $-1/2$, hence $t>3/2$. Both roots exceed 2.}%
{这与 $D\ge\pi c$ 矛盾。若高阶根在先，则 $t-e-f$ 是大于 $-1/2$ 的 $\pi/2$ 的奇数倍，故 $t>3/2$。两个根都大于 2。}
\Bi{To use only $\pi>3$, keep the cancellation between the two coefficients. We have $eX<2b$ and $eX+fY<(2/3)Q_++(3/4)Q_-<3b$. Therefore}%
{只用 $\pi>3$ 即可得到矛盾，做法是保留两系数之间的抵消。由 $eX<2b$ 及 $eX+fY<(2/3)Q_++(3/4)Q_-<3b$ 得}
\[
 Dtr=(r^2-1)eX+(eX+fY)<(2r^2+1)b\le\tfrac92 br,
\]
\Bi{since $(4r-1)(r-2)\le0$. This contradicts $D\ge\pi b$ and $t>3/2$.}%
{最后一步用 $(4r-1)(r-2)\le0$。这与 $D\ge\pi b$ 和 $t>3/2$ 矛盾。}
\end{prf}

\begin{cor}\label{cor:bound}
\Bi{Let $\sigma=-1/d$ and let $X,Y$ be positive roots of orders $s,s'$ respectively, as in Theorem~\ref{th:adj}. For integers $p>q>0$ with $qY=pX$, put $D_0=4d/\gcd(d-2,4)$. Then}%
{取 $\sigma=-1/d$，设 $X,Y$ 分别为定理~\ref{th:adj} 中 $s,s'$ 两阶的正根。任取满足 $qY=pX$ 的整数 $p>q>0$，令 $D_0=4d/\gcd(d-2,4)$，则}
\[
 X<\frac{D_0}\pi
 \begin{cases}
  Q_s(p-q)(1+q/p)&s=s',\\
  p Q_s+(q^2/p)Q_{s'}&s\ne s'.
 \end{cases}
\]
\end{cor}
\begin{prf}
\Bi{Both shifts have denominator dividing $D_0$. The difference of corrections above has nonzero modulus by signs or strict decrease, hence modulus at least $\pi/D_0$. Apply \eqref{eq:grid} and, for the same order, \eqref{eq:between} to $(p-q)e+q(e-f)$.}%
{两个平移的分母均整除 $D_0$。前证的修正量之差由符号或严格递减性知非零，故模至少为 $\pi/D_0$。使用式~\eqref{eq:grid}，同阶时再对 $(p-q)e+q(e-f)$ 使用式~\eqref{eq:between} 即得结论。}
\end{prf}

\section{\Bi{Quadratic slopes and a three-point estimate}{二次无理斜率与三点估计}}\label{sec:ratios}
\begin{thm}\label{th:ratios}
\Bi{Fix $\kappa,\nu\in\Q$ and a positive real algebraic $\lambda$. Consider pairs $(X,Y)\in Z_\kappa\times Z_\nu$ with $Y=\lambda X$. Except as described below, the set of pairs is finite if $\deg_\Q\lambda\le2$. In all degrees outside the exceptions, the count with $X\le H$ is $O_{\kappa,\nu,\lambda}(1+\log\log H)$ for $H\ge3$. Indeed for some $\eta>0$ each interval $[T,T^{1+\eta}]$ contains at most two such $X$ for all large $T$.}%
{固定 $\kappa,\nu\in\Q$ 及正实代数数 $\lambda$，考察满足 $Y=\lambda X$ 的数对 $(X,Y)\in Z_\kappa\times Z_\nu$。除下列例外，若 $\deg_\Q\lambda\le2$，则数对集有限。除这些例外，对任意次数和 $H\ge3$，满足 $X\le H$ 的数对个数为 $O_{\kappa,\nu,\lambda}(1+\log\log H)$。更精确地说，存在 $\eta>0$，使每个充分大的区间 $[T,T^{1+\eta}]$ 至多含两个这样的 $X$。}
\begin{enumerate}
\item \Bi{For $\lambda=1$ the sets agree whenever the orders coincide or are opposite integers.}%
{若 $\lambda=1$，且两阶相同或为互为相反数的整数，则两根集相同。}
\item \Bi{For $|\kappa|=|\nu|=1/2$, put $\epsilon_{1/2}=0$, $\epsilon_{-1/2}=1/2$. There are infinitely many pairs precisely for reduced $\lambda=p/q$ with $p\epsilon_\kappa-q\epsilon_\nu\in\Z$, and none otherwise.}%
{若 $|\kappa|=|\nu|=1/2$，令 $\epsilon_{1/2}=0$，$\epsilon_{-1/2}=1/2$。恰在 $\lambda=p/q$ 为既约分数且 $p\epsilon_\kappa-q\epsilon_\nu\in\Z$ 时有无穷多数对，其余情形无解。}
\end{enumerate}
\end{thm}
\Bi{The exceptions follow from $J_{-n}=(-1)^nJ_n$ for integers and the sine and cosine formulas \cite[10.4, 10.16]{DLMF}. For opposite nonintegral orders at ratio one the Wronskian $-2\sin(\pi\kappa)/(\pi X)$ excludes common zeros. All fixed orders here have only finitely many positive zeros in a bounded interval by the series at zero and isolation of zeros.}%
{两个例外分别来自整数阶关系 $J_{-n}=(-1)^nJ_n$ 和正弦、余弦公式~\cite[10.4, 10.16]{DLMF}。非整数反号阶在比例一时，Wronskian 为 $-2\sin(\pi\kappa)/(\pi X)$，故无公共零点。由零点孤立及原点级数，各固定阶在有界区间内只有有限多个正零点。}

\subsection{\Bi{A discrete norm}{离散的二次范数}}
\Bi{We now use the argument of the complex Hankel function. It differs in general from the real angle of Section~\ref{sec:exact}. For real $\tau$ put}%
{现在使用复 Hankel 函数的辐角。一般而言，它与第~\ref{sec:exact} 节的实相位不同。对实阶 $\tau$ 令}
\[
 \Theta_\tau(X)=\arg H_\tau^{(1)}(X)+\pi\tau/2+\pi/4,\qquad
                          \Theta_\tau(X)-X\to0.
\]
\Bi{Since $H^{(1)}_\tau=J_\tau+\ii Y_\tau$, the Wronskian gives $\Theta_\tau'=2/(\pi X|H_\tau^{(1)}|^2)>0$. A zero of $J_\tau$ is equivalent to $\Theta_\tau/\pi\in\Z+\tau/2-1/4$. The same logarithm expansion as in Section~\ref{sec:cubic} gives}%
{这里 $H_\tau^{(1)}=J_\tau+\ii Y_\tau$。由 Wronskian 得 $\Theta_\tau'=2/(\pi X|H_\tau^{(1)}|^2)>0$。$J_\tau$ 的零点等价于 $\Theta_\tau/\pi\in\Z+\tau/2-1/4$。由第~\ref{sec:cubic} 节同样的对数展开得}
\[
        \Theta_\tau(X)=X+a_\tau/X+b_\tau/X^3+O(X^{-5}).
\]
\Bi{This expansion can be differentiated with an extra inverse power in the error, by applying Cauchy estimates to $(\log S_+-\log S_-)/(2\ii)$ near the positive ray. Write $A=\Theta_\kappa(X)/\pi$, $B=\Theta_\nu(\lambda X)/\pi=F(A)$. At a hit both belong to $D^{-1}\Z$ for some fixed positive integer $D$. Then}%
{在正实射线附近对 $(\log S_+-\log S_-)/(2\ii)$ 用 Cauchy 估计，求导后误差多衰减一个幂次。写 $A=\Theta_\kappa(X)/\pi$，$B=\Theta_\nu(\lambda X)/\pi=F(A)$。在命中点两者均属 $D^{-1}\Z$，其中 $D$ 为固定正整数。于是}
\begin{equation}\label{eq:tilt}
 \begin{aligned}
 B-\lambda A&=\frac{a_\nu/\lambda-\lambda a_\kappa}{\pi X}
       +\frac{b_\nu/\lambda^3-\lambda b_\kappa}{\pi X^3}+O(X^{-5})\\
 &=c/A+R(A),\qquad c=(a_\nu/\lambda-\lambda a_\kappa)/\pi^2 ,
 \end{aligned}
\end{equation}
\Bi{with $R=O(A^{-3})$, $R'=O(A^{-4})$ since $X=\pi A+O(1/A)$ and $\dd X/\dd A=\pi+O(A^{-2})$.}%
{其中 $R=O(A^{-3})$，$R'=O(A^{-4})$，因为 $X=\pi A+O(1/A)$ 且 $\dd X/\dd A=\pi+O(A^{-2})$。}

\Bi{If $\lambda$ is rational, the left side lies in a fixed discrete lattice and tends to zero. It must eventually vanish along hits. If $c=0$ then $Q_\nu=\lambda^2 Q_\kappa$, with $Q_\tau=\tau^2-1/4$ as in Section~\ref{sec:cubic}, and}%
{若 $\lambda$ 有理，左端属于固定离散格且趋于零，故在充分大的命中点必为零。若 $c=0$，则 $Q_\nu=\lambda^2 Q_\kappa$，其中 $Q_\tau=\tau^2-1/4$ 沿用第~\ref{sec:cubic} 节记号，且}
\[
          b_\nu-\lambda^4 b_\kappa=Q_\kappa\lambda^2(\lambda^2-1)/4.
\]
\Bi{The first or third inverse power is therefore nonzero outside the cases already treated. This proves rational finiteness.}%
{因此在已处理的情形以外，负一次或负三次项非零，得到有理比例时的有限性。}

\Bi{If $\lambda$ is quadratic irrational with conjugate $\lambda'$ and minimal integral polynomial $hT^2+kT+l$, $h>0$, then along hits with $X\to\infty$}%
{若 $\lambda$ 为二次无理数，共轭为 $\lambda'$，最小整系数多项式为 $hT^2+kT+l$，$h>0$，则沿 $X\to\infty$ 的命中点有}
\[
 (hD^2)^{-1}\Z\ \ni\
 (B-\lambda A)(B-\lambda' A)\ \longrightarrow\ (\lambda-\lambda')c.
\]
\Bi{When $c\ne0$, the limit is a nonzero algebraic number divided by $\pi^2$, hence transcendental by Lindemann's theorem. For $c=0$ the norm would eventually be zero, impossible since $B/A$ is rational.}%
{若 $c\ne0$，极限为非零代数数除以 $\pi^2$，由 Lindemann 定理知它超越。若 $c=0$，范数最终必为零，与 $B/A$ 有理矛盾。}

\subsection{\Bi{Three determinants at higher degree}{高次比例下的三个行列式}}
\Bi{For degree at least three we have $c\ne0$, since its vanishing would force $\lambda^2\in\Q$ unless both orders have absolute value $1/2$. Here $c^2=L/\pi^4$ with $L>0$ algebraic. We need a fixed exponent $M\ge1$ such that}%
{若次数至少三，则 $c\ne0$，因为除非两个阶的绝对值均为 $1/2$，否则 $c=0$ 将迫使 $\lambda^2\in\Q$。此时 $c^2=L/\pi^4$，其中 $L>0$ 为代数数。需要固定指数 $M\ge1$，使}
\begin{equation}\label{eq:height}
          |c^2-p/q|\gg q^{-M},\qquad p\in\Z,\quad q\in\Z_{\ge1}.
\end{equation}
\Bi{Cijsouw's logarithm estimate \cite[Section 1, (4)]{Cij}, with $\log(-1)=\ii\pi$, gives $|\ii\pi-\xi|\gg H(\xi)^{-M_0}$ for algebraic $\xi$ of bounded degree. Here $H$ is the maximum coefficient modulus of the primitive minimal polynomial. It suffices to consider $p/q$ in a small fixed positive neighborhood of $c^2$. Take $\xi=\ii(Lq/p)^{1/4}$ and a minimal integral polynomial $P$ for $L$ of degree $d_0$. Then $\xi$ is a root of $q^{d_0}P(pT^4/q)$ of height $O(q^{d_0})$. Its roots have bounded modulus, and by Gauss's lemma the leading coefficient of the primitive minimal factor divides the leading coefficient. Thus $H(\xi)\ll q^{d_0}$. The mean value theorem now gives \eqref{eq:height}.}%
{对 $\log(-1)=\ii\pi$ 用 Cijsouw 的对数估计~\cite[第 1 节式 (4)]{Cij}，对次数有界的代数数 $\xi$ 有 $|\ii\pi-\xi|\gg H(\xi)^{-M_0}$。这里 $H$ 是本原最小多项式系数绝对值的最大值。只需考虑 $p/q$ 在 $c^2$ 的一个固定小正邻域内。取 $\xi=\ii(Lq/p)^{1/4}$，设 $L$ 的最小整系数多项式 $P$ 次数为 $d_0$。则 $\xi$ 是高度为 $O(q^{d_0})$ 的多项式 $q^{d_0}P(pT^4/q)$ 的根。该多项式的根的模一致有界，且由 Gauss 引理，本原最小因子的首项系数整除原首项系数。因此 $H(\xi)\ll q^{d_0}$。再用中值定理得式~\eqref{eq:height}。}

\Bi{Suppose $T\le A_1<A_2<A_3\le T^{1+\eta}$ are three hits, and $B_i=F(A_i)$. With a star denoting the model in which $R$ is omitted, put}%
{假设有三个命中点满足 $T\le A_1<A_2<A_3\le T^{1+\eta}$，$B_i=F(A_i)$。星号表示略去 $R$ 的模型。令}
\[
 E_{ij}=A_i B_j-A_j B_i,\qquad E_{ij}^*=c(A_i/A_j-A_j/A_i).
\]
\Bi{All $E_{ij}$ for $i<j$ are nonzero for large $T$, because $(F(A)/A)'=-2c/A^3+O(A^{-5})$ has a strict sign. Uniformly, $E_{ij}^*=O(T^\eta)$ and $E_{ij}-E_{ij}^*=O(T^{\eta-2})$. Write $u=E_{12},v=E_{23},w=E_{13}$ and}%
{当 $T$ 充分大时，$(F(A)/A)'=-2c/A^3+O(A^{-5})$ 有严格固定符号，故 $i<j$ 时 $E_{ij}$ 均非零。一致地有 $E_{ij}^*=O(T^\eta)$ 和 $E_{ij}-E_{ij}^*=O(T^{\eta-2})$。记 $u=E_{12},v=E_{23},w=E_{13}$，令}
\[
            U=(w^2-u^2-v^2)^2-4u^2v^2,\qquad V=(uvw)^2.
\]
\Bi{Direct multiplication gives $c^2 U^*=V^*$. For instance the three ideal determinants are $2c$ times $\sinh s,\sinh t,\sinh(s+t)$ with $s=\log(A_1/A_2)$ and $t=\log(A_2/A_3)$. Use $\sinh^2(s+t)-\sinh^2s-\sinh^2t=2\sinh s\sinh t\cosh(s+t)$. Replacing one factor at a time yields}%
{直接乘开得 $c^2 U^*=V^*$。例如，令 $s=\log(A_1/A_2)$、$t=\log(A_2/A_3)$，三个理想行列式分别为 $2c$ 乘 $\sinh s,\sinh t,\sinh(s+t)$。使用恒等式 $\sinh^2(s+t)-\sinh^2s-\sinh^2t=2\sinh s\sinh t\cosh(s+t)$ 即可。逐个替换因子得}
\[
         |c^2 U-V|\ll T^{6\eta-2},\qquad |U|\ll T^{4\eta}.
\]
\Bi{Both $D^{12}U$ and $D^{12}V$ are integers, the latter nonzero. Choose $0<\eta<2/(6+4(M-1))$. Then $U=0$ is impossible for large $T$. If $U\ne0$, \eqref{eq:height} gives $|c^2 U-V|\gg T^{-4\eta(M-1)}$, again impossible.}%
{$D^{12}U$ 和 $D^{12}V$ 均为整数，后者非零。取 $0<\eta<2/(6+4(M-1))$。当 $T$ 充分大时 $U=0$ 不可能。若 $U\ne0$，则式~\eqref{eq:height} 给出 $|c^2 U-V|\gg T^{-4\eta(M-1)}$，仍矛盾。}

\Bi{As $A\sim X/\pi$, reducing $\eta$ transfers the two-point bound to $X$. Iterating $T\mapsto T^{1+\eta}$ takes $O(1+\log\log H)$ intervals to reach $H$. This proves Theorem~\ref{th:ratios}. For \eqref{eq:S}, apply it to the four ordered pairs of orders with $\lambda=\sqrt a$ and phase cutoff $2H^{d/2}/d$. Together with Theorem~\ref{th:adj} this proves Theorem~\ref{th:intro}.}%
{由 $A\sim X/\pi$，略减 $\eta$ 即将至多两点的界转回 $X$。迭代 $T\mapsto T^{1+\eta}$，只需 $O(1+\log\log H)$ 个区间即可覆盖到 $H$。这证明了定理~\ref{th:ratios}。对式~\eqref{eq:S} 中四种有序阶数组合，取 $\lambda=\sqrt a$ 和相位上界 $2H^{d/2}/d$，再结合定理~\ref{th:adj} 即证明定理~\ref{th:intro}。}

\section{\Bi{What happens at algebraic arguments}{代数横坐标上的取值}}\label{sec:alg}
\Bi{Write $k=\Kalg$, $k_{\exp}=k(\ee^\alpha:\alpha\in k)$. We now fix algebraic initial data $f(a)=b$. The arithmetic issue is that the convenient fundamental matrix in $x$ does not directly consist of $E$-functions. For example the logarithm of the modulus of the coefficient of $x^{dj}/(dj)!$ in $A_d$ grows as $(d-2)j\log j+O_d(j)$. A common parameter resolves this difficulty.}%
{记 $k=\Kalg$，$k_{\exp}=k(\ee^\alpha:\alpha\in k)$。本节固定代数初值 $f(a)=b$。算术上的困难在于，以 $x$ 为自变量的基本矩阵不能直接作为 $E$ 函数矩阵使用。例如 $A_d$ 中 $x^{dj}/(dj)!$ 的系数绝对值的对数为 $(d-2)j\log j+O_d(j)$。采用公共参数可解决这个问题。}

\begin{prop}\label{pr:alg}
\Bi{For $\alpha_i\in k^\times$ and pairwise distinct $(d_i,\alpha_i^{d_i})$, the matrices $M_{d_i}(\alpha_i)$ have joint transcendence degree $3r$ over $k_{\exp}$. Their only relations are generated by the determinants minus one.}%
{若 $\alpha_i\in k^\times$ 且 $(d_i,\alpha_i^{d_i})$ 两两不同，则 $M_{d_i}(\alpha_i)$ 在 $k_{\exp}$ 上的联合超越次数为 $3r$。全部关系由各块的行列式减一生成。}
\end{prop}
\Bi{This is a specialization of known Bessel independence results. Compare Gorelov's hypergeometric criteria \cite{Gor} and the nonresonant blocks and exponentials in Zhang \cite{Zha}. We give a deduction from Proposition~\ref{pr:pv} to make explicit which normalization permits specialization.}%
{这是已有贝塞尔独立性结果的特例。可比较 Gorelov 的超几何判据~\cite{Gor} 和 Zhang 关于非共振块及指数函数的结果~\cite{Zha}。下面从命题~\ref{pr:pv} 推出结论，以说明哪一种归一化允许特化。}
\begin{prf}
\Bi{For one block take $x=\alpha z^{2/d}$ on a finite cover, using the branch with $x(1)=\alpha$. Put $\lambda^2=4\alpha^d/d^2$ and $H_\pm(z)={}_0F_1(;1\pm\nu;-\lambda^2z^2/4)$. Then}%
{对每块在有限覆盖上取 $x=\alpha z^{2/d}$，选择 $x(1)=\alpha$ 的分支。令 $\lambda^2=4\alpha^d/d^2$，$H_\pm(z)={}_0F_1(;1\pm\nu;-\lambda^2z^2/4)$。则}
\[
 H_\pm''+\frac{1\pm2\nu}{z}H_\pm'+\lambda^2H_\pm=0,\qquad
 M_d(x)=\begin{pmatrix}
 H_-&xH_+\\
 dzH_-'/ (2x)&H_++dzH_+'/2
 \end{pmatrix}.
\]
\Bi{The change of four entries is invertible over the cover and at $z=1$. The functions $H_\pm$ are strict $E$-functions. Their odd coefficients vanish and the coefficients of $z^{2j}/(2j)!$ are}%
{在覆盖上以及 $z=1$ 处，这个四项变换都可逆。$H_\pm$ 是严格意义下的 $E$ 函数。奇数项为零，$z^{2j}/(2j)!$ 的系数为}
\[
              (-\lambda^2/4)^j\binom{2j}{j}\,
                        \frac{d^j j!}{\prod_{h=1}^j(dh\pm1)} .
\]
\Bi{All conjugates have exponential bounds by the product formula displayed here. For a prime not dividing $d$, each prime power up to $dj+1$ divides at most one more denominator factor than it divides factors in $j!$. Primes dividing $d$ contribute none. A common denominator up to $j=N$ thus divides a fixed integer to the power $N$ times $\operatorname{lcm}(1,\ldots,dN+1)$, which is exponentially bounded. For instance $L_{2n}\mid L_n\binom{2n}{n}$ for $L_n=\operatorname{lcm}(1,\ldots,n)$, by prime valuations. Derivatives inherit the bounds by a shift.}%
{由上述乘积，所有共轭有指数界。对不整除 $d$ 的素数，每个不超过 $dj+1$ 的素数幂在分母因子中整除的项数至多比在 $j!$ 中多一项。整除 $d$ 的素数无贡献。因此至 $j=N$ 的公共分母可取一个固定整数的 $N$ 次幂乘 $\operatorname{lcm}(1,\ldots,dN+1)$，它有指数界。例如令 $L_n=\operatorname{lcm}(1,\ldots,n)$，按素数赋值有 $L_{2n}\mid L_n\binom{2n}{n}$。导数只移一位，界仍成立。}

\Bi{Adjoin $\exp(\beta_j z)$ for any finite $\Q$-independent list of algebraic $\beta_j$. On a common cover the labels are $(d_i,\alpha_i^{d_i}z^2)$. Proposition~\ref{pr:pv} gives joint degree $3r+\ell$ over $\C(z)$. Over $k(z)$ the same upper bound follows from the determinants after the invertible algebraic change. Apply Siegel--Shidlovskii \cite[Thm.~1]{AR} to all $H_\pm,H_\pm'$ and the exponentials. The rational differential system over $k$ is ordinary at $1$. Thus the specialized degree is $3r+\ell$ over $k$. Any finite list of algebraic exponents is generated over $\Q$ by a basis, so its exponentials are algebraic over those of the basis. Every putative relation uses only finitely many constants. The result follows by dimension and geometric integrality of $\SL^r$.}%
{对任意有限组在 $\Q$ 上线性无关的代数数 $\beta_j$，加入 $\exp(\beta_j z)$。在共同覆盖上，标号为 $(d_i,\alpha_i^{d_i}z^2)$。命题~\ref{pr:pv} 给出在 $\C(z)$ 上的联合次数 $3r+\ell$。在 $k(z)$ 上，可逆代数变换后的行列式给出同样的上界。对全部 $H_\pm,H_\pm'$ 和指数函数应用 Siegel--Shidlovskii 定理~\cite[定理 1]{AR}。这个在 $k$ 上的有理系数微分系统在 $1$ 处正则，故特化后在 $k$ 上次数仍为 $3r+\ell$。任意有限组代数指数均可选有理线性基，其指数函数值都代数于基的指数函数值所生成的域。任何可能的关系只用有限多个常数。最后利用维数和 $\SL^r$ 的几何整性即得结论。}
\end{prf}

\begin{thm}\label{th:orbit}
\Bi{For fixed $d,a,b$ as above every algebraic argument different from $a$ gives a finite transcendental value. For a finite set $U\subset k$, delete $a$ and group the remaining nonzero points into $\mu_d$-orbits, where $\mu_d$ denotes the $d$th roots of unity. Let $h_O$ be the number observed in $O$. When $a\ne0$ put $O_a=\mu_d a$, allowing $h_{O_a}=0$. The transcendence degree of the values on $U$ over either $k$ or $k_{\exp}$ is}%
{固定上述 $d,a,b$，则除 $a$ 外每个代数横坐标处的值都有限且超越。对有限集 $U\subset k$，删去 $a$，将余下非零点按 $\mu_d$ 的作用分轨道，其中 $\mu_d$ 为 $d$ 次单位根群。记 $h_O$ 为轨道 $O$ 中观测到的点数。若 $a\ne0$，令 $O_a=\mu_d a$，允许 $h_{O_a}=0$。在 $k$ 或 $k_{\exp}$ 上，$U$ 处函数值的超越次数均为}
\begin{equation}\label{eq:orbit}
 \begin{cases}
 \#\{O:h_O>0\},&a=b=0,\\[2pt]
 \displaystyle\sum_O\min(3,h_O),&a=0,\ b\ne0,\\[4pt]
 \displaystyle\mathbf1_{0\in U}+\min(2,h_{O_a})+
       \sum_{O\ne O_a}\min(3,h_O),&a\ne0 .
 \end{cases}
\end{equation}
\end{thm}
\begin{prf}
\Bi{Let $h_M$ denote the Möbius map of $M$ in the coordinate $-u'/u$, so $h_M(t)=(M_{22}t-M_{21})/(M_{11}-M_{12}t)$. For each nonzero orbit take a representative $\rho_O$, choosing $a$ on its orbit if nonzero. Include that orbit even if unobserved. By Proposition~\ref{pr:alg} the corresponding Möbius maps are jointly generic, since $\SL\to\mathrm{PGL}_2$ has finite fibers and is dominant. Set $T=h_{M_d(a)}^{-1}(b)$. Formula \eqref{eq:rotation} gives}%
{以 $h_M$ 表示矩阵 $M$ 在坐标 $-u'/u$ 下的 Möbius 变换，故 $h_M(t)=(M_{22}t-M_{21})/(M_{11}-M_{12}t)$。每个非零轨道取代表 $\rho_O$。若 $a\ne0$，即使没有观测该轨道也把它加入并以 $a$ 为代表。由于 $\SL\to\mathrm{PGL}_2$ 占优且纤维有限，命题~\ref{pr:alg} 表明相应的 Möbius 变换是联合一般点。令 $T=h_{M_d(a)}^{-1}(b)$，由式~\eqref{eq:rotation} 得}
\[
          f(0)=T,\qquad \zeta f(\zeta\rho_O)=h_{M_d(\rho_O)}(\zeta T).
\]
\Bi{For $a=0$ we have $T=b$. If $T=0$ there is one free output per occupied orbit. Otherwise the inputs on each orbit are distinct. Images of up to three distinct inputs can be chosen arbitrarily subject to distinctness, and three determine the entire map by cross-ratios. This proves the first two lines.}%
{若 $a=0$，则 $T=b$。当 $T=0$ 时每个非空轨道只有一个自由输出。否则同一轨道内各输入互异。至多三个不同输入的像除互异外可自由指定，三个像经交比确定整个变换。这给出前两行。}

\Bi{For $a\ne0$, $T$ is generic on the projective line, in particular finite and nonzero. Replace each map by $g_O(t)=h_{M_d(\rho_O)}(Tt)$. This is a birational change from the original family to $T$ and the maps $g_O$, subject only to $g_{O_a}(1)=b$. Indeed the inverse replaces $t$ by $t/T$. Now the observed scaled values are $g_O(\zeta)$. The fixed image on $O_a$ leaves two free images. The parameter $T$ contributes precisely if $0$ is observed. This proves the third line. In all cases unintended poles or prescribed constant outputs at a free input would be proper closed conditions, so the generic outputs are finite and each is transcendental.}%
{若 $a\ne0$，则 $T$ 是射影直线的一般点，特别地有限且非零。将各映射换成 $g_O(t)=h_{M_d(\rho_O)}(Tt)$。从原映射族到 $T$ 和这些 $g_O$ 的变换双有理，唯一限制为 $g_{O_a}(1)=b$，因为逆向只需将 $t$ 换成 $t/T$。现在所观测的缩放值为 $g_O(\zeta)$。在 $O_a$ 上已给定一个像，故还剩两个自由像。参数 $T$ 恰在观测零横坐标时贡献一维。这证明第三行。在各情形中，出现额外极点或自由输入的像等于预先给定常数都是真闭条件，故一般输出均有限且各自超越。}
\end{prf}

\Bi{For completeness consider the relation ideal. Remove constants and repeated scaled outputs first. In each orbit invert the pairwise differences of the remaining scaled outputs, including the known $y_1=b$ on the nonzero initial orbit. Use three anchors $p,q,r$ when available, including $1$ on that orbit. For every other input $v$ impose the cross-ratio equation $(U-V)(y_v-y_r)=U(y_p-y_r)$, where $U=y_q-y_r$ and $V=(v-p)(q-r)(y_q-y_p)/((v-r)(q-p))$. The right side is a unit, so $U-V$ is invertible. Eliminating the extra images leaves a localization of the polynomial ring in the free anchors, on the open set where all images are finite and distinct within the orbit. These anchors are independent by \eqref{eq:orbit}. Contraction to the polynomial ring gives all relations.}%
{再看关系理想。先消去常值和重复的缩放输出。在每个轨道内倒置其余缩放输出的两两差值，对非零初点轨道还要计入已知的 $y_1=b$。有三个锚点时选 $p,q,r$，初点轨道须包含 $1$。对每个额外输入 $v$，令 $U=y_q-y_r$，$V=(v-p)(q-r)(y_q-y_p)/((v-r)(q-p))$，列交比方程 $(U-V)(y_v-y_r)=U(y_p-y_r)$。右端可逆，所以 $U-V$ 可逆。消去额外的像后，所得环是自由锚点多项式环的局部化，对应各轨道内所有像都有限且互异的开集。式~\eqref{eq:orbit} 表明这些锚点独立。将理想收缩回多项式环即给出全部关系。}

\section{\Bi{Special arguments and a conditional deduction}{特殊横坐标与条件推论}}\label{sec:cond}
\Bi{Keep $d$ fixed and $a,b\in k$. Call a transcendental $x$ special if $f(x)$ is algebraic over $k(x)$ or is a pole. These are precisely the transcendental arguments satisfying some positive-degree homogeneous target over $k(x)$. For each fixed irreducible $P\in k[X,Y]$ of positive $Y$-degree there are infinitely many finite hits. Indeed homogenize in $Y$ and apply the one-input construction in Theorem~\ref{th:two} to the same target twice. Only finitely many hits can be at infinity in the value coordinate since the leading coefficient is nonzero. By Theorem~\ref{th:orbit}, among algebraic arguments only $a$ is possible. Irreducibility prevents a vertical fiber.}%
{固定 $d$ 和 $a,b\in k$。若超越数 $x$ 处的 $f(x)$ 代数于 $k(x)$ 或为极点，就称 $x$ 为特殊横坐标。这恰好表示在该超越横坐标处命中某个 $k(x)$ 上正次数齐次目标。给定正 $Y$ 次数的不可约多项式 $P\in k[X,Y]$，存在无穷多个有限值命中点。事实上，对 $Y$ 齐次化，将定理~\ref{th:two} 的同一输入构造用于两份相同目标。因首项系数非零，纵坐标为无穷远的命中点只有有限个。由定理~\ref{th:orbit}，代数横坐标只有 $a$ 可能出现。不可约性排除了垂直纤维。}

\Bi{Every such transcendental hit is transverse. If $P$ divided $P_X+(X^{d-2}+Y^2)P_Y$, a regular local branch at which $P_Y\ne0$ would give an algebraic Riccati solution, excluded in Proposition~\ref{pr:pv}. Hence the resultant in $Y$ is nonzero, and any tangency has algebraic argument. At a pole the reciprocal chart has derivative $-1$.}%
{每个这样的超越命中点均为横截交点。若 $P$ 整除 $P_X+(X^{d-2}+Y^2)P_Y$，则在 $P_Y\ne0$ 处取正则局部分支就会得到代数 Riccati 解，这已在命题~\ref{pr:pv} 中排除。因此关于 $Y$ 的结式非零，任何相切点的横坐标都代数。极点处倒数坐标的导数为 $-1$。}

\say{The missing numerical input.}{尚缺的数值下界。}
\Bi{Use the following specialization of \cite[Conj.~8.4]{BKKP} with $\nu=1/d$. Take nonzero complex $t_i$ distinct up to sign and $\Q$-linearly independent complex $z_j$ within the second list. Let $W^*_\nu$ have columns formed by $\Gamma(1+\nu)J_\nu$, $\Gamma(1-\nu)J_{-\nu}$ and their respective derivatives. The assumption is}%
{取文献~\cite[猜想 8.4]{BKKP} 中 $\nu=1/d$ 的情形。取非零复数 $t_i$，模符号两两不同。另取复数 $z_j$，要求后一组内部在 $\Q$ 上线性无关。$W^*_\nu$ 的两列由 $\Gamma(1+\nu)J_\nu$、$\Gamma(1-\nu)J_{-\nu}$ 及其各自导数组成。所需假设为}
\begin{equation}\label{eq:bs}
 \trd_k k\big((t_i,W^*_\nu(t_i))_{i=1}^s,(z_j,\ee^{z_j})_{j=1}^\ell\big)
                              \ \ge\ 3s+\ell .
\end{equation}
\Bi{For $t=2x^{d/2}/d$, the normalized functions are $(t/2)^{\pm\nu}\,{}_0F_1(;1\pm\nu;-t^2/4)$. Thus the two lists $(t,W^*_\nu(t))$ and $(x,M_d(x))$ generate the same field up to algebraic extension by \eqref{eq:AB} and the chain rule at $x\ne0$. No arithmetic assertion about the separate Gamma factors is needed. The functional theorem over a curve and the ordinary exponential Schanuel statement do not supply \eqref{eq:bs} here.}%
{在 $t=2x^{d/2}/d$ 时，归一化函数为 $(t/2)^{\pm\nu}\,{}_0F_1(;1\pm\nu;-t^2/4)$。由式~\eqref{eq:AB} 和 $x\ne0$ 时的链式法则，$(t,W^*_\nu(t))$ 与 $(x,M_d(x))$ 所生域取代数闭包后相同，无须对单独的 Gamma 因子作算术断言。本文的曲线上函数定理以及普通指数函数的 Schanuel 命题均未提供式~\eqref{eq:bs}。}

\begin{thm}\label{th:conditional}
\Bi{Assume \eqref{eq:bs} for all finite lists of this order. For any finite family of special arguments from possibly different algebraic initial data of this same equation, the transcendence degree over $k_{\exp}(\pi)$ equals the number of distinct $d$th powers. One may also adjoin any fixed finite list of matrices $M_d(\alpha)$ at algebraic arguments to the base.}%
{假设式~\eqref{eq:bs} 对该阶的任意有限组成立。取同一方程的任意有限组特殊横坐标，允许来自不同代数初值。它们在 $k_{\exp}(\pi)$ 上的超越次数等于不同 $d$ 次幂的个数。还可在基域中加入任意固定有限组代数横坐标处的矩阵 $M_d(\alpha)$。}
\end{thm}
\begin{prf}
\Bi{Choose one representative $X_i$ from each of the $r$ special orbits and one from each of the $h$ nonzero algebraic orbits used as initial points or extra base data. Write $\Ai$ for the latter matrices and $\mathcal M$ for the $r$ special matrices. Use any finite $\Q$-independent basis of the algebraic exponents under consideration and append $\ii\pi$ to it as the $z$-list of length $\ell$. This list is independent since $\pi$ is transcendental. Put $B=k(z,\ee^z,\Ai)$. Its transcendence degree over $k$ is at most $\ell+3h$, since $\ee^{\ii\pi}=-1$.}%
{从 $r$ 个特殊轨道各取代表 $X_i$，再从初点及额外基域数据用到的 $h$ 个非零代数轨道各取代表。后者的矩阵记为 $\Ai$，特殊矩阵记为 $\mathcal M$。对所涉及的有限组代数指数取有理线性基，添加 $\ii\pi$ 构成长度 $\ell$ 的 $z$ 列表。因为 $\pi$ 超越，此列表线性无关。令 $B=k(z,\ee^z,\Ai)$。由于 $\ee^{\ii\pi}=-1$，它在 $k$ 上的超越次数至多为 $\ell+3h$。}

\Bi{For the chosen observation at $X_i$ the input line is represented by $M_d(a_i)^{-1}(1,-b_i)^{\mathsf t}$ over $B$. The image line is algebraic over $B(X_i)$, including the pole line. Each such matrix therefore costs at most two parameters over $B(X_1,\ldots,X_r)$ by triangularization. Apply \eqref{eq:bs} simultaneously to both the algebraic and special representatives. Their labels are disjoint. With $X=(X_i)$,}%
{对于 $X_i$ 所选的观测，输入直线由 $B$ 上向量 $M_d(a_i)^{-1}(1,-b_i)^{\mathsf t}$ 表示。输出直线代数于 $B(X_i)$，包括极点线。由上三角形式，每块在 $B(X_1,\ldots,X_r)$ 上至多贡献两个参数。代数代表与特殊代表的标号不交，可一起应用式~\eqref{eq:bs}。记 $X=(X_i)$，有}
\[
 \ell+3(h+r)\le\trd_k B(X,\mathcal M)
 \le\ell+3h+\trd_B B(X)+2r\le\ell+3(h+r).
\]
\Bi{Thus $\trd_B B(X)=r$. The other arguments are algebraic multiples of representatives, and only finitely many constants occur in any relation. Including the initial matrices on both sides is essential.}%
{故 $\trd_B B(X)=r$。其余横坐标都是代表的代数数倍，每个关系只涉及有限多个常数。这里必须在上下界中同时计入初始矩阵。}
\end{prf}

\Bi{In fact, under the same assumption two special observations at $x,\zeta x$ with $\zeta^d=1$ must have initial data related by $(a',b')=(\zeta a,\zeta^{-1}b)$. If their pulled-back inputs differed, prescribing both images would lower the upper bound by one. Equal inputs give the same solution after rotation, and Theorem~\ref{th:orbit} makes the algebraic initial point unique. The converse follows unconditionally from \eqref{eq:rotation}. A joint assertion for different $d$ would require a corresponding joint numerical lower bound. Finiteness along a fixed curve does not rule out a single isolated dependence.}%
{事实上，在同一假设下，若 $x,\zeta x$ 均为特殊观测且 $\zeta^d=1$，则初值必须满足 $(a',b')=(\zeta a,\zeta^{-1}b)$。若拉回的输入不同，指定两个像会使上界再降一维。输入相同意味着旋转后为同一个解，而定理~\ref{th:orbit} 保证代数初点唯一。反向由式~\eqref{eq:rotation} 无条件成立。不同 $d$ 的联合结论还需要相应的联合数值下界。固定曲线上的有限性仍不能排除孤立的代数相关。}

\section{\Bi{Scope of the machine checks}{机器核验的范围}}\label{sec:lean}
\Bi{The accompanying Lean files use version 4.37.1. The following describes how their inputs arise. The analytic theorems as a whole have written proofs.}%
{随文 Lean 文件使用 4.37.1 版。下文说明各形式化定理的输入从何而来。完整解析论证采用书面证明。}

\say{Differential identities.}{微分恒等式。}
\Bi{\code{BesselODE} uses two complex differentiable functions satisfying the first-order system. It proves the Riccati derivative, constant Wronskian, the pole limit at a simple zero, rotation and a cross-ratio identity. Existence and uniqueness of normalized solutions there use a given fundamental frame.}%
{\code{BesselODE} 从满足一阶系统的两个复可微函数出发，证明 Riccati 导数、Wronskian 恒定、简单零点处的极点极限、旋转及交比恒等式。规范解的存在唯一性以给定一组基本解为前提。}

\say{Dimension bounds.}{维数界。}
\Bi{In \code{BesselRank}, \code{rank_obstruction} proves $3r+\ell\le s+m$ over arbitrary fields if the original entries are algebraic over $s$ parameters and the tuple becomes independent in three entries per matrix and one per scalar after a constant basis change and column rescaling by characters in $m$ variables. For a nonempty generic fiber one may use entries $11,12,21$ of each block and a basis change over $K$. To see the bound in this setting, suppose a sequence of distinct hits tends to a pole inside one sector. Pass to the field of sequences modulo a nonprincipal ultrafilter. Rational functions on the curve embed by evaluation. The hit coordinates $g_*$ have transcendence degree at most $s=3r+\ell-c$ over $K$. Adjoin $m$ independent symbols $T$. Then $g_*C^{-1}\tau(T)$ is generic. Indeed for any nonzero polynomial function on $G$ one weight component has a nonzero formal coefficient by Lemma~\ref{lem:formal}. On the sequence this coefficient, before multiplication by its nonvanishing exponential, has a nonzero first asymptotic term and is eventually nonzero. The characters in $T$ separate the weights. Hence the field bound gives $c\le m$. This interpretation of the inputs is a written argument.}%
{在 \code{BesselRank} 中，\code{rank_obstruction} 对任意域证明下述结论。若原条目代数于 $s$ 个参数，经过常基变换和用 $m$ 个变量的特征标缩放各列后，每块三个条目加每个标量联合独立，则 $3r+\ell\le s+m$。泛纤维非空时，可对每块选第 $11,12,21$ 项，基变换在 $K$ 上进行。为说明其作用，假设有一列互异命中点在一个扇形内趋于极点。取序列关于非主超滤子的商域。曲线上的有理函数通过逐点求值嵌入其中。命中坐标 $g_*$ 在 $K$ 上的超越次数至多为 $s=3r+\ell-c$。添入 $m$ 个独立符号 $T$，则 $g_*C^{-1}\tau(T)$ 是一般点。事实上，对 $G$ 上每个非零多项式函数，引理~\ref{lem:formal} 保证某个权分量的形式系数非零。在序列上，这个系数乘以不消失的指数以前已有非零渐近首项，故最终非零。$T$ 的特征标将不同的权分开。因此域论界给出 $c\le m$。这里对输入的解释为书面论证。}

\Bi{The same file proves \code{simultaneous_rank} for triangular incidence and \code{numerical_transfer} for the field deduction in Theorem~\ref{th:conditional}. In the latter, use $\ell+3h$ auxiliary coordinates for $B$ and an independent family of size $\ell+3h+3r$ in the algebraic closure of the observations. Its existence is the lower-bound input.}%
{同一文件中的 \code{simultaneous_rank} 处理上三角相交条件，\code{numerical_transfer} 证明定理~\ref{th:conditional} 中的域论推导。后者取 $\ell+3h$ 个辅助坐标表示 $B$，并在观测量生成域的代数闭包中取大小为 $\ell+3h+3r$ 的独立族。该族的存在正是所需的下界输入。}

\say{Real arithmetic.}{实数算术。}
\Bi{\code{BesselLattice.consecutive_excluded} handles all four order choices given the root cutoffs, the grids, the error bounds \eqref{eq:better} and the same-order estimate \eqref{eq:between}. In \code{BesselPhase}, \code{quadratic_finite} uses $DA,DB$ on the tail where $DA\ne0$. In \eqref{eq:tilt}, $DB-\lambda DA\to0$ and $DA(DB-\lambda DA)\to D^2c$. The algebraic numerator in the Lean statement is $D^2\pi^2c$, possibly zero. It uses Mathlib's transcendence of $\pi$. The cancellation and three-point identities are also checked. Hankel and Prüfer analysis, Picard--Vessiot theory, specialization, the approximation estimate and the full counting argument are outside these files.}%
{\code{BesselLattice.consecutive_excluded} 在给定首根界、相位格、误差界~\eqref{eq:better} 及同阶估计~\eqref{eq:between} 后处理四种阶数组合。\code{BesselPhase} 中的 \code{quadratic_finite} 使用尾部 $DA\ne0$ 时的整数坐标 $DA,DB$。式~\eqref{eq:tilt} 给出 $DB-\lambda DA\to0$ 和 $DA(DB-\lambda DA)\to D^2c$。Lean 声明中的代数分子为 $D^2\pi^2c$，允许它为零。证明调用 Mathlib 中 $\pi$ 的超越性。抵消公式与三点恒等式也已核验。Hankel 和 Prüfer 分析、微分伽罗瓦理论、特化、逼近估计及完整计数证明均在这些文件的范围之外。}

\Disclosure
\begin{sources}
\bibitem{AR} B. Adamczewski and T. Rivoal. Exceptional values of $E$-functions at algebraic points. \emph{Bull. London Math. Soc.} \textbf{50} (2018), 697--708. \RefArxiv{1708.00217v1}.
\bibitem{BKKP} G. Binyamini, A. Kiro, G. Kozma and J. Pila. Counting Bessel zeros and applications. Preprint, 2026. \RefArxiv{2610.28477v1}.
\bibitem{Cij} P. L. Cijsouw. \href{https://www.numdam.org/item/SDPP_1974-1975__16_1_A14_0.pdf}{On the approximability of the logarithms of algebraic numbers}. Séminaire Delange--Pisot--Poitou, \textbf{16} (1974--1975), no.~1, exp.~19, 1--6.
\bibitem{Gil} A. Gil and J. Segura. On the complex zeros of Airy and Bessel functions and those of their derivatives. \RefArxiv{1403.8113v1}.
\bibitem{Gor} V. Gorelov. On algebraic independence of solutions of generalized hypergeometric equations. \emph{Axioms} \textbf{10} (2021), 289. \DOI{10.3390/axioms10040289}.
\bibitem{DLMF} NIST. \href{https://dlmf.nist.gov/10}{Digital Library of Mathematical Functions}. Chapter 10, Sections 10.2, 10.4--6, 10.16--17 and 10.21.
\bibitem{Singer} M. F. Singer. Introduction to the Galois theory of linear differential equations. Section 1.3. \RefArxiv{0712.4124v2}.
\bibitem{Zha} R. Zhang. \href{https://ryzfsu.github.io/html/exponential-integrals-bessel-kummer-relations/}{Relations among exponential integrals, Bessel and Kummer functions}. Public manuscript, 17 November 2026.
\end{sources}
\end{document}
