\def\VersionDate{2026-12-26}
\def\PaperName{\Bi{Translated divisor sums and dyadic sign tests}{平移约数和与二进尺度上的符号判据}}
\def\DisplayTitle{\Bi{Translated divisor sums and\\dyadic sign tests}{平移约数和与二进尺度上的符号判据}}
\def\ShortName{\PaperName}
\def\FieldName{\Bi{DIOPHANTINE APPROXIMATION}{丢番图逼近}}
\newcommand{\sg}{\operatorname{sgn}}
\newcommand{\im}{\operatorname{Im}}
\newcommand{\La}{\Lambda}
\begin{document}
\Front{\Bi{We ask when large values of a sine sum with divisor weights detect unbounded partial quotients of its frequency. Four positions on each dyadic scale suffice for both signs simultaneously, even if a common translation and phase are chosen afresh at each scale. No choice of three fixed relative positions has this universal property. At a fixed origin the widest negative interval of a sine transform gives a sharp bound on the admissible ratios of consecutive samples. For a triangular weight we identify that interval and classify its width relative to doubling. For peaks just to the right of the midpoint we give explicit dyadic success intervals and construct positive-measure families of failures by counting closed walks and projecting a planar digit set.}%
{一个以约数函数为权的正弦和，在什么条件下能用大值检出频率的连分数部分商无界？我们证明，即使每个二进尺度都可重新选择共同平移量和相位，四个相对位置仍足以在同一批尺度上同时检出正负两号。任何三个固定相对位置都不能保证普遍检出。固定原点时，正弦变换中端点比最大的负区间给出相邻采样比的精确界。对三角权，我们找出这一负区间，并按峰位判定其端点比与二的大小关系。当峰位略偏右时，我们给出二进网格必定成功的显式区间，并通过闭路计数与平面数字集投影，构造正测度的漏检参数集。}}%
{\Bi{continued fractions, divisor sums, sine transform, dyadic sampling, radial projection}%
{连分数，约数和，正弦变换，二进采样，径向投影}}
\section{\Bi{Two sampling problems}{两类采样问题}}\label{s:start}

\Bi{Write $e(t)=\exp(2\pi\ii t)$ and $\sigma_{-2}(m)=\sum_{d\mid m,\,d>0}d^{-2}$. Fix a nonzero continuous $W\ge0$ on $\R$ with compact support in $[0,\infty)$. Assume that $W$ is piecewise $C^2$ with weak derivative of bounded variation, counting jumps at corners and support endpoints. For an irrational $\alpha$, integers $N\ge1$, $M\ge0$, and $\theta\in\R$, put}%
{记 $e(t)=\exp(2\pi\ii t)$，$\sigma_{-2}(m)=\sum_{d\mid m,\,d>0}d^{-2}$。固定 $\R$ 上的非零连续函数 $W\ge0$，支集为 $[0,\infty)$ 的紧子集。假定 $W$ 分段 $C^2$，弱导数有界变差，计入折点与支集端点处的跳跃。对无理数 $\alpha$、整数 $N\ge1$、$M\ge0$ 和 $\theta\in\R$，设}
\begin{equation}\label{e:sum}
 F(N,M,\theta)=\sqrt N\sum_{m\ge1} W\left(\frac{m-M}{N}\right)
 \sigma_{-2}(m)\sin(2\pi m\alpha+\theta).
\end{equation}
\Bi{The support moves while the divisor weight stays on $m$. We say $\alpha$ is of unbounded type if its regular continued fraction has unbounded partial quotients. Our tests characterize this property by demanding arbitrarily large values with a prescribed sign. Bounded type gives bounded sums uniformly in all three arguments.}%
{移动的是支集，约数权始终取在 $m$ 处。如果 $\alpha$ 的正规连分数部分商无界，就称它为无界型。我们要求和式在指定符号的一侧取得任意大的值，以此刻画无界型。有界型时，和式关于三个参数一致有界。}

\say{Moving origin.}{移动原点。}%
\Bi{For finite nonempty $P\subset[0,\infty)$ and arbitrary sequences $M_k,\theta_k$ as above, define}%
{给定非空有限集 $P\subset[0,\infty)$，任取符合上述条件的序列 $M_k,\theta_k$，记}
\begin{equation}\label{e:both}
 D_k(P)=\min_{s=\pm1}\max_{r\in P}sF(2^k,M_k+\lfloor 2^kr\rfloor,\theta_k),
 \qquad k=0,1,\ldots .
\end{equation}
\Bi{The minimum is outside the maximum. The positions can differ for the two signs, but the scale, translation and phase must agree.}%
{先对位置取最大值，再对符号取最小值。两种符号可以选择不同的位置，共用同一尺度、平移量和相位。}

\begin{thm}\label{t:four}
\Bi{If the support of $W$ fits in an interval of length $D>0$, take $P=D\{0,1,2,3\}$. For every $\alpha,M_k,\theta_k$ as above,}%
{若 $W$ 的支集可放在长为 $D>0$ 的区间内，取 $P=D\{0,1,2,3\}$。对上述每一组 $\alpha,M_k,\theta_k$，均有}
\[
 \limsup_{k\to\infty}D_k(P)=+\infty
 \quad\Longleftrightarrow\quad \Bi{\alpha\text{ is of unbounded type}}{\alpha\ \hbox{\zhbody 的部分商无界}} .
\]
\Bi{No $P$ of at most three positions works in this sense. For either chosen side there is a counterexample with $\theta_k=0$, any prescribed lower bounds on $M_k$, any prescribed continued-fraction prefix and irrationality exponent two.}%
{任何至多含三个位置的 $P$ 都不能普遍奏效。任意指定一侧，都可以构造反例，使 $\theta_k=0$，各 $M_k$ 满足任意预设下界，同时无理数具有任意预设连分数前缀，无理性指数为二。}
\end{thm}

\say{Fixed origin.}{固定原点。}%
\Bi{An infinite increasing sequence $T=(N_i)$ of positive integers detects if for every irrational $\alpha$ and each $s=\pm1$ we have}%
{称正整数严格递增无穷序列 $T=(N_i)$ 具有检出性，是指对每个无理数 $\alpha$ 及每个符号 $s=\pm1$ 都有}
\begin{equation}\label{e:det}
 \sup_{N\in T}sF(N,0,0)=+\infty
 \quad\Longleftrightarrow\quad \Bi{\alpha\text{ is of unbounded type}}{\alpha\ \hbox{\zhbody 的部分商无界}} .
\end{equation}
\Bi{Let $h(t)=t^{3/2}\int W(x)\sin(2\pi tx)\dd x$ for $t>0$. Define $\La$ as the supremum of the ratios of right to left endpoint of components of $\{h<0\}$, allowing infinity and using one for the empty set.}%
{令 $h(t)=t^{3/2}\int W(x)\sin(2\pi tx)\dd x$，其中 $t>0$。对 $\{h<0\}$ 的每个连通分支，计算右端点与左端点的比，记其上确界为 $\La$，允许为无穷。空集时约定 $\La=1$。}

\begin{thm}\label{t:grid}
\Bi{For finite $L\ge1$, every $T$ satisfying $\limsup N_{i+1}/N_i\le L$ detects if and only if $L<\La$. The particular grid $(2^k)_{k\ge0}$ detects if and only if each $x2^\Z$, $x>0$, meets $\{h<0\}$.}%
{设 $1\le L<\infty$。所有满足 $\limsup N_{i+1}/N_i\le L$ 的 $T$ 都有检出性，当且仅当 $L<\La$。特定网格 $(2^k)_{k\ge0}$ 具有检出性，当且仅当每条轨道 $x2^\Z$，$x>0$，都与 $\{h<0\}$ 相交。}
\end{thm}

\begin{thm}\label{t:tent}
\Bi{Take $0<a<c<b\le2a$ and a continuous tent with support $[a,b]$, height one at $c$ and linear sides. Put $p=(c-a)/(b-a)$. The first component $(A,B)$ of $\{h<0\}$ satisfies}%
{设 $0<a<c<b\le2a$。取支集为 $[a,b]$ 的连续三角权，两侧为直线，峰高为一，峰位为 $c$。令 $p=(c-a)/(b-a)$。若 $(A,B)$ 为 $\{h<0\}$ 的首个分支，则}
\begin{equation}\label{e:sharp}
 \La=B/A>39/20,\qquad \sg(\La-2)=\sg(1-2p).
\end{equation}
\Bi{For $(a,c,b)=(1,5/4,2)$ one has $2.01902<\La<2.01903$.}%
{特别地，$(a,c,b)=(1,5/4,2)$ 时有 $2.01902<\La<2.01903$。}
\end{thm}

\Bi{The endpoint matters. At $p=1/2$ a complete dyadic orbit misses strict negativity. For $p>1/2$ the ratio test guarantees a bad grid with gap bound two, yet the dyadic grid itself can still work. Theorem~\ref{t:bands} gives explicit intervals of success and positive-measure sets of failure arbitrarily close to symmetry. In the example with $p=1/4$, the nonzero terms at successive dyadic scales use disjoint intervals of integers.}%
{端点必须计入讨论。$p=1/2$ 时有整条二进轨道避开所有严格负值。$p>1/2$ 时，端点比判据保证存在间距比上限为二的失效网格，而二进网格本身仍可能奏效。定理~\ref{t:bands} 在任意接近对称的地方给出显式成功区间和正测度的失败集。在 $p=1/4$ 的上述例子中，相邻二进尺度上所有非零项用到的整数区间互不相交。}

\say{Related results.}{相关研究。}%
\Bi{The arithmetic coefficients have a classical source. If $B_1$ is the periodic sawtooth $\{x\}-1/2$ off the integers, then $-\pi\sum_{d\ge1}d^{-3}B_1(dx)$ has sine coefficient $\sigma_{-2}(m)/m$ by combining opposite frequencies in the Davenport series formula \cite[(5)]{DJ}. Thus differentiation in distributions produces our weights in the cosine series, up to $2\pi$. Petrykiewicz \cite{Pet1,Pet2} studies regularity of arithmetic Fourier series, including coefficients $\sigma_{k-1}(m)/m^{k+1}$ for even $k$. Here the question concerns the signs of finite, movable frequency windows. Our reduction keeps the oscillation introduced by the translation.}%
{算术系数有经典来源。令 $B_1$ 为周期锯齿函数，在非整数点取值 $\{x\}-1/2$。由 Davenport 级数的约数公式 \cite[(5)]{DJ}，合并正负频率后，$-\pi\sum_{d\ge1}d^{-3}B_1(dx)$ 的第 $m$ 个正弦系数为 $\sigma_{-2}(m)/m$。因此分布求导后，余弦系数恰为本文权重的 $2\pi$ 倍。Petrykiewicz \cite{Pet1,Pet2} 研究算术傅里叶级数的正则性，包括偶数 $k$ 时系数为 $\sigma_{k-1}(m)/m^{k+1}$ 的情形。我们研究有限频率窗口移动后和式的符号，因而在归约中保留平移产生的振荡。}

\Bi{For the location of Fourier zeros of positive densities, see Cho and Park \cite{CP} and their discussion of Pólya's results. Here a translated support changes the phase. We use the motion of the midpoints of level intervals to compare the first two relevant zeros multiplicatively. Glendinning and Sidorov \cite{GS} classify interval holes for one-dimensional doubling by the size of the surviving set. Our forbidden region comes from a two-variable trigonometric inequality. To get a positive length set of slopes we use a projection theorem at a specified centre \cite{proj}. Only that part of the proof needs this external geometric input.}%
{关于正密度傅里叶变换的零点位置，可参见 Cho 和 Park \cite{CP} 对 Pólya 结果的讨论及其推广。本文中平移支集会改变相位。我们跟踪水平截面中点的移动，比较前两个相关零点的比值。Glendinning 和 Sidorov \cite{GS} 根据被挖去区间的端点，对一维倍增映射下幸存集的大小进行分类。本文的禁区由二元三角不等式给出。为得到正长度的斜率集合，我们使用指定中心的投影定理 \cite{proj}。只有这一部分论证用到该几何结果。}

\section{\Bi{An expansion with a uniform error}{带一致误差的分数展开}}\label{s:reduction}

\Bi{For each reduced fraction $p/q$ with $q>0$ write}%
{对每个满足 $q>0$ 的既约分数 $p/q$，记}
\[
 \delta=\alpha-p/q,\quad d=|\delta|,\quad \epsilon=\sg\delta,
 \quad B=(q^2d)^{-1},\qquad H(t)=t^{3/2}\int W(x)e(tx)\dd x .
\]
\Bi{Thus $h=\im H$. Use $H_+=H$, $H_-=\overline H$. Subscripts $j$ refer to the regular convergents $p_j/q_j$ starting at the integer part, with $q_{-1}=0,q_0=1$. The letters $B$ and $p$ here are local to the fraction. Let}%
{于是 $h=\im H$。令 $H_+=H$，$H_-=\overline H$。下标 $j$ 表示从整数部分开始编号的正规连分数渐近分数 $p_j/q_j$，其中 $q_{-1}=0,q_0=1$。本节的 $B,p$ 依赖于所取分数。设}
\[
 C_0=\int W,\quad C_1=\frac{\operatorname{Var}(W')}{4\pi^2},
 \qquad L_j=\max(\{1\}\cup\{B_i:i<j\}).
\]

\begin{lem}\label{l:res}
\Bi{The following expansion is absolutely convergent, uniformly in $M,\theta$ for each $N$,}%
{下列展开绝对收敛，且对固定的 $N$ 关于 $M,\theta$ 一致收敛，}
\begin{equation}\label{e:frac}
 \frac{F(N,M,\theta)}{\zeta(3)}
  =\sum_{p/q} B^{3/2}\im\big\{\ee^{\ii\theta}e(M\delta)H_\epsilon(Nd)\big\}.
\end{equation}
\Bi{After omitting term $j$, the sum on the right has absolute value at most the following quantity, with $t=Nd_j$,}%
{从右边删去第 $j$ 个渐近分数的项后，余和的绝对值不超过下式，其中 $t=Nd_j$，}
\begin{equation}\label{e:err}
 12\left(\frac{C_0}{1-2^{-3/2}}+\frac{C_1}{1-2^{-1/2}}\right)
 +\frac{8C_1 L_j}{\sqrt{tB_j}}
 +\frac{128C_0t^{3/2}}{7B_j^{3/2}} .
\end{equation}
\Bi{Any subseries on which $B$ is bounded is uniformly absolutely bounded for all $N,M,\theta$.}%
{在任何 $B$ 有界的子级数上，逐项取绝对值后的和对所有 $N,M,\theta$ 一致有界。}
\end{lem}

\begin{prf}
\Bi{Apply Poisson summation on $u\Z$ to $W((x-M)/N)e(\alpha x)$, for each positive divisor $u$. There is no contribution from $x\le0$, since $M\ge0$ and $W(0)=0$. Frequency $v/u$ contributes}%
{对每个正约数 $u$，在格 $u\Z$ 上对 $W((x-M)/N)e(\alpha x)$ 作泊松求和。由于 $M\ge0$ 且 $W(0)=0$，$x\le0$ 的项没有贡献。频率 $v/u$ 对应的项为}
\[
 \frac Nu\, e\big(M(\alpha-v/u)\big)
 \int W(x)e\big(N(\alpha-v/u)x\big)\dd x .
\]
\Bi{Two integrations by parts, using the finite measure $\dd W'$ at the second step, give}%
{两次分部积分，第二次用有限测度 $\dd W'$，得到}
\begin{equation}\label{e:dec}
 |H(t)|\le \min(C_0t^{3/2},\, C_1t^{-1/2}).
\end{equation}
\Bi{This ensures absolute Fourier convergence of the continuous periodization. Multiplication by $\sqrt N/u^2$ and summation over $(v,u)=(rp,rq)$ give the factor $\zeta(3)N^{3/2}/q^3$. The bounds below apply to absolute values before taking the imaginary part, justifying the regrouping by summation of nonnegative majorants.}%
{所以连续周期化函数的傅里叶级数绝对收敛。乘以 $\sqrt N/u^2$ 后，按 $(v,u)=(rp,rq)$ 求和，得到因子 $\zeta(3)N^{3/2}/q^3$。下列估计在取虚部前就适用于绝对值，因而可以通过非负上界的求和来验证重排。}

\Bi{Legendre's criterion \cite[(1.4)]{BJ} gives $B\le2$ for nonconvergents. In any shell $D\le d<2D$ order those fractions on each side of $\alpha$ by increasing denominator, breaking ties arbitrarily. The first contributes at most $2^{3/2}$ to the sum of $B^{3/2}$. If the $(k+1)$st denominator is $q$, the first $k+1$ points are at least $q^{-2}$ apart. Thus $k/q^2<D$ and $B^{3/2}<k^{-3/2}$. Both sides together give less than $2(2^{3/2}+3)<12$, by integral comparison. Use shells $2^\ell\le Nd<2^{\ell+1}$, $\ell\in\Z$. On the negative indices take the upper endpoints in the first bound of \eqref{e:dec}, on the others the lower endpoints in the second. This gives the first term in \eqref{e:err}.}%
{由 Legendre 判据 \cite[(1.4)]{BJ}，非渐近分数满足 $B\le2$。在每层 $D\le d<2D$ 内，分别在 $\alpha$ 两侧将这些分数按分母从小到大排列，分母相同则任意排序。对 $B^{3/2}$ 求和时，两侧各自的首项不超过 $2^{3/2}$。若第 $k+1$ 个分母是 $q$，前 $k+1$ 个点的间距至少为 $q^{-2}$，故 $k/q^2<D$，该项满足 $B^{3/2}<k^{-3/2}$。由积分比较，两侧总和小于 $2(2^{3/2}+3)<12$。取壳层 $2^\ell\le Nd<2^{\ell+1}$，$\ell\in\Z$。负指标各层用 \eqref{e:dec} 的第一项界并取上端点，其他层用第二项界并取下端点，得到 \eqref{e:err} 中的首项。}

\Bi{For convergents, the determinant identity with the complete quotient $[a_{i+1};a_{i+2},\ldots]$ gives}%
{对渐近分数，把完全商 $[a_{i+1};a_{i+2},\ldots]$ 代入行列式恒等式，得}
\begin{equation}\label{e:cf}
 \epsilon_i=(-1)^i,\quad
 B_i=[a_{i+1};a_{i+2},\ldots]+q_{i-1}/q_i,\quad
 q_{i+1}/q_i<B_i<2q_{i+1}/q_i .
\end{equation}
\Bi{In particular $a_{i+1}<B_i<a_{i+1}+2$. We have $q_{i+2}\ge2q_i$ and $d_{i+2}<d_i/4$, since the linear errors $q_i d_i$ strictly decrease and each is at least the sum of the next two. This proves uniform absolute boundedness on the part with bounded $B_i$ by \eqref{e:dec}. Even for unbounded $B_i$, at fixed $N$ each term is at most $C_0N^{3/2}q_i^{-3}$.}%
{特别地，$a_{i+1}<B_i<a_{i+1}+2$。又有 $q_{i+2}\ge2q_i$，$d_{i+2}<d_i/4$，因为线性误差 $q_i d_i$ 严格递减，每项都不小于后两项之和。由 \eqref{e:dec}，$B_i$ 有界的部分逐项取绝对值后总和一致有界。即使 $B_i$ 无界，固定 $N$ 后每项也不超过 $C_0N^{3/2}q_i^{-3}$。}

\Bi{For $i<j$ use the second bound in \eqref{e:dec}. For $i>j$ use the first. The two resulting bounds on the individual terms are, respectively,}%
{对 $i<j$ 用 \eqref{e:dec} 的第二个界，对 $i>j$ 用第一个界。相应的单项上界分别为}
\[
 \frac{C_1 B_i^2 q_i}{q_j\sqrt{tB_j}}
 \le \frac{2C_1 B_i q_{i+1}}{q_j\sqrt{tB_j}},
 \qquad
 C_0t^{3/2}B_j^{3/2}\left(\frac{q_j}{q_i}\right)^3 .
\]
\Bi{Sum by parity using $\sum_{i<j} q_{i+1}/q_j\le4$ and $\sum_{i>j}(q_{j+1}/q_i)^3\le16/7$. Apply \eqref{e:cf} once more to $q_j/q_{j+1}$.}%
{分奇偶求和，用 $\sum_{i<j} q_{i+1}/q_j\le4$ 和 $\sum_{i>j}(q_{j+1}/q_i)^3\le16/7$。再对 $q_j/q_{j+1}$ 用一次 \eqref{e:cf} 即得。}
\end{prf}

\Bi{For unbounded type take successive strict records $B_j\to\infty$. Since $L_j\le B_j$, the error in \eqref{e:err} is $o(B_j^{3/2})$ uniformly for $Nd_j$ in any fixed compact subinterval of $(0,\infty)$. This allows the leading term to decide both sign and size.}%
{无界型时，依次取严格刷新纪录的 $B_j\to\infty$。由于 $L_j\le B_j$，只要 $Nd_j$ 位于 $(0,\infty)$ 的任一固定紧子区间内，\eqref{e:err} 的误差就一致为 $o(B_j^{3/2})$。此时可以由主项判断符号和大小。}

\section{\Bi{Prescribing a scale and a sign}{指定尺度与符号}}\label{s:prescribe}

\begin{lem}\label{l:scale}
\Bi{Fix a finite continued-fraction prefix, an integer $A\ge3$, a parity and $\eta>0$. For every sufficiently large real $X$ one can extend the prefix to force, for all irrational continuations, a convergent of the given parity with}%
{给定有限连分数前缀、整数 $A\ge3$、指标奇偶性以及 $\eta>0$。对每个充分大的实数 $X$，可将前缀延长，使其任意无理延拓都有一个满足指定奇偶性的渐近分数，并且}
\[
 a_{j+1}=A,\qquad |\log(1/d_j)-\log X|<\eta .
\]
\Bi{All other appended digits can be taken from $\{1,2\}$.}%
{其余新添数字均可取自 $\{1,2\}$。}
\end{lem}

\begin{prf}
\Bi{Append $u$ ones, $v$ twos, $A$, then $w$ ones. Stop the denominator recursion just before $A$. The matrix for digit $b$ is $\left(\begin{smallmatrix}b&1\\1&0\end{smallmatrix}\right)$ on the column of successive denominators, most recent first. With $\varphi=(1+\sqrt5)/2$ and $\rho=1+\sqrt2$, its eigenvalues for $b=1,2$ are respectively $\varphi,-1/\varphi$ and $\rho,-1/\rho$. The leading eigenvectors have strictly positive entries. Hence $q_j/(\varphi^u\rho^v)$ tends to a positive constant depending on the prefix, and $q_{j-1}/q_j\to\rho^{-1}$. The $w$ ones make the fractional part of the complete quotient after appending $A$ converge uniformly to $\varphi^{-1}$, by the same matrix calculation. Thus \eqref{e:cf} gives}%
{依次补入 $u$ 个一、$v$ 个二、$A$ 以及 $w$ 个一。在 $A$ 之前计算分母 $q_j$。把较新的分母放在列向量上方，则数字 $b$ 对应矩阵 $\left(\begin{smallmatrix}b&1\\1&0\end{smallmatrix}\right)$。记 $\varphi=(1+\sqrt5)/2$，$\rho=1+\sqrt2$。当 $b=1,2$ 时，两个特征值分别为 $\varphi,-1/\varphi$ 和 $\rho,-1/\rho$。主特征向量各分量都可取为正数，故 $q_j/(\varphi^u\rho^v)$ 趋向只依赖前缀的正常数，且 $q_{j-1}/q_j\to\rho^{-1}$。由同样的矩阵计算，最后 $w$ 个一保证以 $A$ 起头的完全商的小数部分一致趋向 $\varphi^{-1}$。于是 \eqref{e:cf} 给出}
\[
 \log(1/d_j)=C+2u\log\varphi+2v\log\rho+o(1)
 \qquad(\min(u,v,w)\to\infty),
\]
\Bi{uniformly in the remaining tail. Here $C$ also depends on $A$.}%
{余项对后续延拓一致，常数 $C$ 还依赖于 $A$。}

\Bi{The ratio $\log\varphi/\log\rho$ is irrational. A common positive power would lie in $\Q(\sqrt5)\cap\Q(\sqrt2)=\Q$, whereas conjugation changes its absolute value. Fix parities of $u,v$ to give the desired parity of $j$. Among sufficiently large $u$ of this parity a finite set of values $2u\log\varphi$ forms an $\eta/3$-net modulo $4\log\rho$, by density of irrational rotations. Subtract the parity offset for $v$ before using the net. Once $\log X$ is large, a suitable $v$ of the prescribed parity is automatically large. Choosing $w$ large makes the asserted approximation hold uniformly.}%
{比值 $\log\varphi/\log\rho$ 无理。否则会有两个正整数幂相等，公共值属于 $\Q(\sqrt5)\cap\Q(\sqrt2)=\Q$，而取共轭会改变其绝对值。固定 $u,v$ 的奇偶性使 $j$ 符合要求。由无理旋转的稠密性，在足够大且奇偶性指定的 $u$ 中，有限多个 $2u\log\varphi$ 就能在模 $4\log\rho$ 的圆上构成 $\eta/3$ 网。先扣除 $v$ 的奇偶性带来的偏移，再用此网逼近目标。当 $\log X$ 充分大时，配出的 $v$ 也必然足够大。取足够大的 $w$ 即得所需的一致逼近。}
\end{prf}

\Bi{We will repeat this lemma with $A_l=l+3$ at stages $l\ge1$. The designated terms have $B_{j_l}<A_l+2$. All other terms in \eqref{e:frac} have bounded $B$, with a bound allowed to depend on the initial prefix. The resulting irrational has exponent two, where the exponent is the supremum of $\gamma$ such that $|\alpha-p/q|<q^{-\gamma}$ infinitely often. Indeed, on the convergents $B_j=O(j+1)$ and $q_j$ grows at least exponentially. On the remaining fractions use $B\le2$. Conversely all convergents have $B_j>1$.}%
{下文将反复使用此引理，在第 $l\ge1$ 步指定 $A_l=l+3$。新增的特殊项满足 $B_{j_l}<A_l+2$，\eqref{e:frac} 的其余各项满足 $B$ 一致有界，上界允许依赖初始前缀。得到的无理数的无理性指数为二，即 $|\alpha-p/q|<q^{-\gamma}$ 有无穷多解的 $\gamma$ 的上确界为二。事实上，渐近分数满足 $B_j=O(j+1)$，且 $q_j$ 至少按指数速度增长。其余分数满足 $B\le2$。反向界则来自所有渐近分数均有 $B_j>1$。}

\section{\Bi{How many positions are needed?}{需要多少个位置？}}\label{s:move}

\begin{prop}\label{p:phase}
\Bi{A finite nonempty $P$ works in Theorem~\ref{t:four} precisely when, for each $x\in[1,2]$, some $t\in x2^\Z$ satisfies both conditions}%
{非空有限集 $P$ 满足定理~\ref{t:four} 中的普遍检出性质，当且仅当对每个 $x\in[1,2]$，都有某个 $t\in x2^\Z$ 同时满足}
\begin{equation}\label{e:test}
 H(t)\ne0,\qquad
 \Bi{\{e(rt):r\in P\}\ \text{is contained in no closed semicircle}.}%
 {\{e(rt):r\in P\}\ \hbox{\zhbody 不包含在任何闭半圆内。}}
\end{equation}
\end{prop}

\begin{prf}
\Bi{Define $g(t)=(\min_\phi\max_{r\in P}\sin(\phi+2\pi rt))_+$, where $z_+=\max(z,0)$. The minimum is over the phase circle. This continuous function is positive exactly under the second condition of \eqref{e:test}. Reflection of the configuration and reversal of the desired sign do not change $g$. When the test holds, a finite open cover of $[1,2]$ gives a finite set of exponents $n$ with}%
{定义 $g(t)=(\min_\phi\max_{r\in P}\sin(\phi+2\pi rt))_+$，其中 $z_+=\max(z,0)$，最小值在相位圆上取。此连续函数严格为正恰好等价于 \eqref{e:test} 的第二个条件。构型取镜像或指定符号反向都不改变 $g$。若判据成立，由 $[1,2]$ 的有限开覆盖可取有限多个指数 $n$，使}
\[
 \inf_{1\le x\le2}\max_n |H(2^nx)|g(2^nx)>0 .
\]
\Bi{At a record choose $m$ with $2^m d_j\in[1,2]$, then a maximizing $n$ and $k=m+n$. The exponents $k$ tend to infinity. The main term of \eqref{e:frac} divided by $B_j^{3/2}$ enjoys this lower bound on either chosen side after maximizing over $r$, up to $2\pi d_j\|H\|_\infty$ from rounding. Lemma~\ref{l:res} gives the claim.}%
{在纪录项处取 $m$ 使 $2^m d_j\in[1,2]$，再取达到最大值的 $n$，令 $k=m+n$。所得 $k$ 趋向无穷。对任一指定符号，在 $r$ 上取最大值后，\eqref{e:frac} 的主项除以 $B_j^{3/2}$ 具有上述下界，只需扣除取整产生的误差 $2\pi d_j\|H\|_\infty$。再用引理~\ref{l:res} 即得。}

\Bi{If an $x$ fails the test, fix a side $s$. At stage $l$ of the construction in Section~\ref{s:prescribe} put $\eta_l=2^{-l}(A_l+2)^{-3/2}$. Choose $[a_l,b_l]\subset(0,\infty)$ outside which $|H|<\eta_l$. Prescribe $d_{j_l}$ close to $x2^{-m_l}$ in relative error, so that}%
{若某个 $x$ 不满足判据，固定一侧 $s$。在第~\ref{s:prescribe} 节构造的第 $l$ 步，取 $\eta_l=2^{-l}(A_l+2)^{-3/2}$。选取 $[a_l,b_l]\subset(0,\infty)$，使区间外 $|H|<\eta_l$。令 $d_{j_l}$ 以足够小的相对误差接近 $x2^{-m_l}$，使}
\[
 |H(2^k d_{j_l})|g(2^k d_{j_l})<\eta_l
 \qquad(2^k d_{j_l}\in[a_l,b_l]).
\]
\Bi{This is possible because the product vanishes at the finitely many reference points of $x2^\Z$ in $[a_l/2,2b_l]$. Choose the integer $m_l$ large enough that these active ranges of $k$ are disjoint from earlier ones, even allowing the chosen tolerance, and that rounding costs at most $\eta_l$ after normalization.}%
{这是可行的，因为 $[a_l/2,2b_l]$ 中只有有限多个属于 $x2^\Z$ 的参照点，且乘积在这些点均为零。把整数 $m_l$ 取得充分大，使得即便计入所选误差，本步活跃的 $k$ 范围仍与前面各步不交，而且取整在归一化后至多带来 $\eta_l$ 的损失。}

\Bi{After constructing $\alpha$, set $\theta_k=0$. At each $k$ there is at most one active $l$. Rotation by $e(M_k\delta_{j_l})$ can approximate the minimizing phase for the chosen side with arbitrarily large integer $M_k$, since $\delta_{j_l}$ is irrational. Allow another $\eta_l$ of error. Each prescribed term, on the chosen side and simultaneously for all positions, is then bounded above by $3\eta_l B_{j_l}^{3/2}\le3\cdot2^{-l}$. This also holds at inactive scales by the choice of the compact interval. All remaining terms are uniformly bounded in absolute sum. Thus the chosen side is bounded above.}%
{构成 $\alpha$ 后令 $\theta_k=0$。每个 $k$ 至多有一个活跃的 $l$。由于 $\delta_{j_l}$ 无理，可以用任意大的整数 $M_k$ 使旋转 $e(M_k\delta_{j_l})$ 逼近指定一侧的极小相位，再允许 $\eta_l$ 的误差。对所有位置，指定一侧上每个特殊项均不超过 $3\eta_l B_{j_l}^{3/2}\le3\cdot2^{-l}$。由紧区间的选取，非活跃尺度上此界也成立。其余各项绝对值之和一致有界，于是指定一侧有上界。}
\end{prf}

\begin{prf}[\Bi{Proof of Theorem~\ref{t:four}}{定理~\ref{t:four} 的证明}]
\Bi{Every dyadic orbit contains $t$ with $z=Dt\in[1/5,2/5]$. Projecting the integral defining $H$ onto the direction of the support interval's midpoint gives $|H(t)|\ge C_0t^{3/2}\cos(2\pi/5)$. The largest circular gap among $0,z,2z,3z$ is at most $2/5$ of a turn. For $z\le1/3$ compare $z,1-3z$. For $z\ge1/3$ compare $3z-1,1-2z,z$. In any orientation each imaginary semiaxis is therefore within $1/5$ of a turn of some point. Proposition~\ref{p:phase} applies, with $g(t)\ge\cos(2\pi/5)$. For integral $D$ the leading term in \eqref{e:frac} on either side is at least}%
{每条二进轨道都含有某个 $t$ 使 $z=Dt\in[1/5,2/5]$。把 $H$ 的积分投影到支撑区间中点对应的方向，得 $|H(t)|\ge C_0t^{3/2}\cos(2\pi/5)$。圆上 $0,z,2z,3z$ 的最大间隙至多为整圈的 $2/5$。当 $z\le1/3$ 时比较 $z,1-3z$，当 $z\ge1/3$ 时比较 $3z-1,1-2z,z$。因此任意旋转后，每条虚半轴到某一点的角距不超过整圈的 $1/5$。由此可用命题~\ref{p:phase}，且 $g(t)\ge\cos(2\pi/5)$。$D$ 为整数时，选取相应位置后，\eqref{e:frac} 两侧各自的主项至少为}
\[
 B_j^{3/2} C_0(5D)^{-3/2}\cos^2(2\pi/5).
\]

\Bi{For at most three positions of positive diameter $d_*$, take the orbit $2^\Z/d_*$. When $td_*\le1/2$, all points lie in a closed semicircle. When $td_*\ge1$, the two endpoints coincide modulo one, leaving at most two points. A singleton always fails \eqref{e:test}. The construction in the proof of Proposition~\ref{p:phase} gives the remaining assertions.}%
{若至多有三个位置，且直径 $d_*>0$，取轨道 $2^\Z/d_*$。当 $td_*\le1/2$ 时，所有点都落在一个闭半圆内。当 $td_*\ge1$ 时，两端点模一重合，至多剩两个不同点。单点集也总不满足 \eqref{e:test}。命题~\ref{p:phase} 证明中的构造给出其余断言。}
\end{prf}

\begin{exmp}\label{x:double}
\Bi{Spacing matters. Set $\psi(x)=(1-|x-1|)_+$ and $W(x)=\psi(x)+\psi(x-2)$. For unit spacing the orbit $2^\Z$ fails. At $t=1/4$ the transform vanishes by the factor $1+e(2t)$. Along this orbit, at $t\le1/8$ the span is at most $3/8$, and for $t\ge1/2$ there are at most two distinct phases. Spacing four works by Theorem~\ref{t:four}.}%
{位置的间距很重要。取 $\psi(x)=(1-|x-1|)_+$，$W(x)=\psi(x)+\psi(x-2)$。四点等距为一时，轨道 $2^\Z$ 不满足判据。在 $t=1/4$ 处，因子 $1+e(2t)$ 使变换为零。沿此轨道，在 $t\le1/8$ 处，相位跨度至多为 $3/8$ 圈，而在 $t\ge1/2$ 处至多有两个不同相位。由定理~\ref{t:four}，间距改为四即可。}
\end{exmp}

\say{Sparse placement.}{稀疏放置。}%
\Bi{Given $f(X)\to\infty$, the number of distinct indices used in $[1,X]$ can be kept below $f(X)$ eventually. At scale $2^k$ bound the cumulative count by $\sum_{i=0}^k4(D2^i+1)$. Place the entire group beyond the preceding group and so far out that $f$ thereafter exceeds this bound. If the indices must lie in a set of positive integers containing arbitrarily long consecutive runs, place the full span of the four windows in such a run, allowing for both endpoints of the support. An arbitrarily long run remains available past any fixed cutoff.}%
{给定 $f(X)\to\infty$，可使 $[1,X]$ 中实际用到的不同下标数最终小于 $f(X)$。在尺度 $2^k$ 处，累计数的上界为 $\sum_{i=0}^k4(D2^i+1)$。依次把整组放到前一组之后，且足够远，使 $f$ 此后一直超过这个界。若还要求下标属于某个含有任意长连续整数段的正整数集，只需把四个窗口的总跨度放入这样的整数段，计入支集两端的位置。越过任何固定截点后仍能找到任意长的连续段。}

\Bi{One can also replace $m\alpha$ in the sine by $(dm+r)\alpha$ for fixed integers $d\ge1,r$. Use frequency $d\alpha$ and add $2\pi r\alpha$ to the phase, keeping the divisor weight on $m$. Indeed $\|dq\alpha\|\le d\|q\alpha\|$, with $\|\cdot\|$ distance to the nearest integer. In the other direction use denominator $dq$ for $\alpha$. The condition $\inf_{q\ge1}q\|q\alpha\|=0$ is equivalent to unbounded type by \eqref{e:cf} and Legendre's criterion.}%
{还可以把正弦中的 $m\alpha$ 换成 $(dm+r)\alpha$，其中 $d\ge1,r$ 是固定整数。取频率 $d\alpha$，把 $2\pi r\alpha$ 加到相位上，约数权仍取在 $m$ 处。事实上，若 $\|\cdot\|$ 表示到最近整数的距离，则 $\|dq\alpha\|\le d\|q\alpha\|$。反方向对 $\alpha$ 取分母 $dq$ 即可。由 \eqref{e:cf} 及 Legendre 判据，$\inf_{q\ge1}q\|q\alpha\|=0$ 等价于无界型。}

\section{\Bi{The gap criterion at a fixed origin}{固定原点的间距判据}}\label{s:grid}

\begin{prop}\label{p:grid}
\Bi{A grid $T$ detects precisely when, for each $u\in\{-1,1\}$,}%
{网格 $T$ 有检出性，当且仅当对每个 $u\in\{-1,1\}$ 都有}
\begin{equation}\label{e:liminf}
 \liminf_{X\to\infty}\sup_{N\in T}\big(u h(N/X)\big)_+>0 .
\end{equation}
\end{prop}

\begin{prf}
\Bi{For sufficiency set $X=1/d_j$ at successive records and use $u=s\epsilon_j$. A uniform positive lower bound confines $N/X$ to a compact interval by \eqref{e:dec}. Lemma~\ref{l:res} applies. Conversely suppose the limit inferior is zero for some $u$, and fix $s$. In Section~\ref{s:prescribe} choose each parity so that $s\epsilon_{j_l}=u$. With $\eta_l$ as in the proof of Proposition~\ref{p:phase}, there are arbitrarily large $X$ with supremum below $\eta_l$. The function $v\mapsto h(\ee^v)$ is uniformly continuous since it vanishes at both ends. Thus a sufficiently small tolerance for $\log(1/d_{j_l})-\log X$, chosen before selecting $X$, gives an upper bound $2\eta_l$ for $u h(Nd_{j_l})$ simultaneously at all $N\in T$. The designated terms on side $s$ are bounded above by a summable sequence, and the remaining sum is uniformly bounded.}%
{证明充分性时，在各纪录项处取 $X=1/d_j$，并取 $u=s\epsilon_j$。由 \eqref{e:dec}，一致正下界把 $N/X$ 限制在一个紧区间内，故可用引理~\ref{l:res}。反之，设某个 $u$ 对应的下极限为零，固定 $s$。在第~\ref{s:prescribe} 节的构造中逐次选择奇偶性，使 $s\epsilon_{j_l}=u$。沿用命题~\ref{p:phase} 证明中的 $\eta_l$，有任意大的 $X$ 使上确界小于 $\eta_l$。函数 $v\mapsto h(\ee^v)$ 在两端趋于零，故一致连续。因此可先选取 $\log(1/d_{j_l})-\log X$ 的允许误差，再取 $X$，使所有 $N\in T$ 同时满足 $u h(Nd_{j_l})\le2\eta_l$。特殊项在指定一侧的上界可和，余和又一致有界。}
\end{prf}

\begin{prf}[\Bi{Proof of Theorem~\ref{t:grid}}{定理~\ref{t:grid} 的证明}]
\Bi{The function $h$ is positive just to the right of zero. For a grid of gap bound $L$, every sufficiently large dilation of a closed interval $[a,b]\subset(0,\infty)$ with $b/a>L$ contains a sample. Indeed, use the first sample at or beyond the dilated left endpoint. Thus the positive test in \eqref{e:liminf} holds, and if $L<\La$ we can also choose such an interval of strict negativity. For the dyadic grid, strict negativity somewhere on every orbit gives a uniform margin by a finite open cover of $[1,2]$, exactly as in Proposition~\ref{p:phase}. A missed orbit at $x$ violates \eqref{e:liminf} along $X=2^k/x$.}%
{$h$ 在零的右邻域内为正。对间距比上极限不超过 $L$ 的网格，若 $[a,b]\subset(0,\infty)$ 且 $b/a>L$，那么将此区间放大任意充分大的倍数后，必有采样点落在其中。只需取不小于放大后左端点的第一个采样点。故 \eqref{e:liminf} 的正号条件成立。若 $L<\La$，还可在严格负值集中取到这样的闭区间。对二进网格，若每条轨道上都有严格负值，照命题~\ref{p:phase} 对 $[1,2]$ 取有限开覆盖，即得一致余量。若轨道 $x2^\Z$ 漏检，取 $X=2^k/x$ 即违反 \eqref{e:liminf}。}

\Bi{Now assume $\La\le L$. Choose integers $X_j$ divisible by $j$ and growing so rapidly that $[X_j/j,jX_j]$ are disjoint and ordered, with $j/X_j\to0$. Keep all positive integers outside these intervals. In the $j$th interval keep the endpoints and a nearest integer to $X_jt$ for every $1/j\le t\le j$ with $h(t)\ge0$. If consecutive retained integers $a,b$ in this interval satisfy $b-a>2$, the open interval $((a+1)/X_j,(b-1)/X_j)$ lies in a single component of strict negativity. Thus}%
{现设 $\La\le L$。取能被 $j$ 整除的整数 $X_j$，使之增长足够快，令各区间 $[X_j/j,jX_j]$ 依次互不相交，且 $j/X_j\to0$。保留区间外的所有正整数。在第 $j$ 个区间内保留两端点，并对每个满足 $h(t)\ge0$ 的 $1/j\le t\le j$，保留与 $X_jt$ 最近的一个整数。若在此区间中相邻的保留整数 $a,b$ 满足 $b-a>2$，则开区间 $((a+1)/X_j,(b-1)/X_j)$ 落在同一个严格负值分支内。因此}
\[
 b/a\le\La+(\La+1)/a.
\]
\Bi{The gap limit superior is at most $\La$. At $X=X_j$ the negative part on the retained grid tends uniformly to zero. For interior samples use uniform continuity of $h$ and rounding by at most $1/(2X_j)$, for the rest use \eqref{e:dec}. This covers equality and keeps isolated zeros.}%
{于是间距比的上极限至多为 $\La$。在 $X=X_j$ 处，保留网格上的负部一致趋于零。对内部点用 $h$ 的一致连续性和至多 $1/(2X_j)$ 的取整误差，对其余点用 \eqref{e:dec}。这一构造包括等号情形，并且保留了孤立零点的作用。}
\end{prf}

\section{\Bi{The first negative interval}{首个严格负区间}}\label{s:fold}

\Bi{Assume $0<a<c<b\le2a$ and that $W$ has support $[a,b]$, increases strictly to its maximum at $c$ and then decreases strictly. For $0<z<W(c)$ write $[l_z,r_z]=\{W\ge z\}$, with midpoint $m_z$ and width $w_z$. Extend these endpoints continuously to the two limiting heights, so $m_0=(a+b)/2$ and $m_{W(c)}=c$.}%
{设 $0<a<c<b\le2a$，$W$ 的支集为 $[a,b]$，先严格递增至 $c$ 处的最大值，再严格递减。对 $0<z<W(c)$，记 $[l_z,r_z]=\{W\ge z\}$，中点为 $m_z$，宽度为 $w_z$。将两个端点连续延拓至最高和最低两层，因而 $m_0=(a+b)/2$，$m_{W(c)}=c$。}

\begin{prop}\label{p:motion}
\Bi{If $m_z$ varies monotonically with $z$, allowing constant subintervals, the first component $(A,B)$ of $\{h<0\}$ has finite endpoints and}%
{若 $m_z$ 随 $z$ 单调变化，允许在子区间上保持不变，则 $\{h<0\}$ 的首个分支 $(A,B)$ 的两端点均有限，且}
\begin{equation}\label{e:motion}
 \sg(B/A-2)=\sg(m_0-c).
\end{equation}
\end{prop}

\begin{prf}
\Bi{Write $S(t)=t^{-3/2}h(t)$. Layer integration gives}%
{令 $S(t)=t^{-3/2}h(t)$。按层积分得}
\begin{equation}\label{e:layer}
 \pi tS(t)=\int_0^{W(c)}\sin\phi_z\sin\psi_z\dd z,\qquad
 \phi_z=2\pi t m_z,\quad\psi_z=\pi t w_z .
\end{equation}
\Bi{We will find a first zero $A$ with strict negativity immediately to its right. Such a negative component cannot be unbounded. Otherwise $t(A^2-t^2)S(t)$ is nonnegative on $(0,\infty)$ and strictly positive on an interval. Yet its integral against $\ee^{-\delta t}$ tends to zero as $\delta\downarrow0$. Indeed for $j=1,3$ the inner integral of $t^j\ee^{-\delta t}\sin(2\pi tx)$ equals $\im\{j!(\delta-2\pi\ii x)^{-j-1}\}$, tending to zero uniformly for $a\le x\le b$. This proves the required finiteness.}%
{下文将找到右邻域内严格为负的首个零点 $A$。从这个零点开始的负分支必有有限右端点。否则 $t(A^2-t^2)S(t)$ 在 $(0,\infty)$ 上非负，并在一个区间内严格为正。但它乘以 $\ee^{-\delta t}$ 后的积分在 $\delta\downarrow0$ 时趋于零。事实上，对 $j=1,3$，内层积分 $\int_0^\infty t^j\ee^{-\delta t}\sin(2\pi tx)\dd t$ 等于 $\im\{j!(\delta-2\pi\ii x)^{-j-1}\}$，在 $a\le x\le b$ 上一致趋于零。这就证明了所需的有限性。}

\say{Reflection of the levels.}{逐层反射。}%
\Bi{For a fixed $y$ put $D_y(v)=W(y+v)-W(y-v)$, $v>0$. If $m_{z_*}=y$ at an interior level, put $v_*=w_{z_*}/2$. For nonincreasing midpoints we have}%
{对固定的 $y$，记 $D_y(v)=W(y+v)-W(y-v)$，$v>0$。若某个内层满足 $m_{z_*}=y$，置 $v_*=w_{z_*}/2$。中点非增时有}
\begin{equation}\label{e:d}
 D_y(v)\le0\quad (0<v<v_*),\qquad
 D_y(v)\ge0\quad (v>v_*).
\end{equation}
\Bi{The lower levels contain $[y-v_*,y+v_*]$ and have centres at or to the right of $y$. They contribute only nonnegative differences outside that interval. Higher levels lie inside and give nonpositive differences. This proves \eqref{e:d} and reverses both signs for nondecreasing midpoints. If $D_y$ takes both signs, centres on both sides of $y$ must occur, giving such an interior level by continuity.}%
{较低的层包含 $[y-v_*,y+v_*]$，中点位于 $y$ 或其右侧，只有在该区间外才可能贡献非零差值，且差值非负。较高的层位于区间内，贡献非正差值。由此得到 \eqref{e:d}。中点非减时两号反转。若 $D_y$ 兼取正负值，必有中点分别位于 $y$ 两侧的层，连续性便保证了上述内层的存在。}

\Bi{For $y=1/(2t)$ with $2y\ge b$, reflection gives}%
{当 $y=1/(2t)$ 且 $2y\ge b$ 时，反射可得}
\begin{equation}\label{e:fold}
\begin{aligned}
 -S(t)&=\int_0^y D_y(v)\sin(\pi v/y)\dd v,\\
 S(2t)&=2\int_0^y D_y(v)\sin(\pi v/y)\cos(\pi v/y)\dd v.
\end{aligned}
\end{equation}
\Bi{When $v_*$ exists, subtracting a constant inside the second integral yields}%
{若 $v_*$ 存在，在第二个积分中扣去常数即得}
\begin{equation}\label{e:sub}
\begin{aligned}
 S(2t)={}&2\int_0^y D_y(v)\sin(\pi v/y)
 \big\{\cos(\pi v/y)-\cos(\pi v_*/y)\big\}\dd v\\
 &-2\cos(\pi v_*/y) S(t).
\end{aligned}
\end{equation}

\say{Midpoints moving left.}{中点左移。}%
\Bi{Suppose first that $m_z$ is nonincreasing and nonconstant. Formula \eqref{e:layer} gives $S>0$ for $0<t\le1/(a+b)$ since $\phi_z\le\pi$ with strict inequality on a positive measure set of levels. On $[1/(a+b),1/(2a)]$ we have $2\pi/3\le\phi_z\le3\pi/2$ and $0<\psi_z\le\pi/2$ at interior levels. Where $\phi_z<\pi$, the logarithmic derivative of the product in \eqref{e:layer}, multiplied by $t$, is}%
{先设 $m_z$ 非增且非常值。当 $0<t\le1/(a+b)$ 时，$\phi_z\le\pi$，且严格不等式在正测度的一族层上成立，故由 \eqref{e:layer} 得 $S>0$。在 $[1/(a+b),1/(2a)]$ 上，各内层满足 $2\pi/3\le\phi_z\le3\pi/2$ 及 $0<\psi_z\le\pi/2$。当 $\phi_z<\pi$ 时，\eqref{e:layer} 中乘积的对数导数乘以 $t$ 等于}
\[
 \phi_z\cot\phi_z+\psi_z\cot\psi_z
 \le -2\pi/(3\sqrt3)+1<0 .
\]
\Bi{For $\phi_z\ge\pi$ direct differentiation gives a strictly negative derivative at interior levels. Hence $tS(t)$ strictly decreases on this transition interval. The original integral gives $S<0$ on $[1/(2a),1/b]$, including the case $b=2a$ when this is a single point. Consequently $1/(a+b)<A<1/(2a)$.}%
{当 $\phi_z\ge\pi$ 时，直接微分可见各内层的乘积导数严格为负。因此 $tS(t)$ 在这个过渡区间严格递减。由原积分，在 $[1/(2a),1/b]$ 上有 $S<0$，其中包括 $b=2a$ 时区间退化成一点的情形。故 $1/(a+b)<A<1/(2a)$。}

\Bi{For $1/(2b)\le t\le A$ we have $a<y\le b$ and $S(t)\ge0$. If $y\ge m_0$, all levels give $D_y\le0$, with strict negativity on an interval since some centres are strictly to the left. The support in $v$ lies in $[0,y-a]\subset[0,y/2]$. Thus $S(2t)<0$ by \eqref{e:fold}. If $y<m_0$, we have $D_y>0$ for $y-a<v<b-y$. The first identity in \eqref{e:fold} forces some negative values, so \eqref{e:d} applies with $0<v_*<y-a\le y/2$. The integral in \eqref{e:sub} is strictly negative and the last term is nonpositive. This proves $S<0$ throughout $[1/b,2A]$, and hence $B>2A$.}%
{在 $1/(2b)\le t\le A$ 时有 $a<y\le b$ 且 $S(t)\ge0$。若 $y\ge m_0$，逐层比较得 $D_y\le0$，并因某些中点严格位于左侧而在一个区间上严格为负。关于 $v$ 的支集位于 $[0,y-a]\subset[0,y/2]$。由 \eqref{e:fold} 得 $S(2t)<0$。若 $y<m_0$，则在 $y-a<v<b-y$ 上 $D_y>0$。\eqref{e:fold} 的首式迫使 $D_y$ 还取到负值，故 \eqref{e:d} 适用，且 $0<v_*<y-a\le y/2$。此时 \eqref{e:sub} 的积分严格为负，末项非正。由此在整个 $[1/b,2A]$ 上有 $S<0$，故 $B>2A$。}

\say{Midpoints moving right.}{中点右移。}%
\Bi{Suppose $m_z$ is nondecreasing and nonconstant. Then $S>0$ on $(0,1/(2b)]$. On $[1/(2b),1/(a+b)]$, every $a<x<b$ gives $\pi/2<2\pi tx<4\pi/3$, hence $S'(t)<0$. On $[1/(a+b),1/b]$ equation \eqref{e:layer} gives strict negativity since $\pi\le\phi_z<2\pi$ with strict inequalities on a positive measure set, and $0<\psi_z\le\pi/2$ at interior levels. It follows that $1/(2b)<A<1/(a+b)$.}%
{设 $m_z$ 非减且非常值。在 $(0,1/(2b)]$ 上有 $S>0$。在 $[1/(2b),1/(a+b)]$ 上，对每个 $a<x<b$ 均有 $\pi/2<2\pi tx<4\pi/3$，故 $S'(t)<0$。在 $[1/(a+b),1/b]$ 上，内层满足 $\pi\le\phi_z<2\pi$ 和 $0<\psi_z\le\pi/2$，且正测度的一族层上有 $\phi_z>\pi$。由 \eqref{e:layer} 得严格负号。故 $1/(2b)<A<1/(a+b)$。}

\Bi{At $t=A$ we have $m_0<y<b$. On $b-y<v<y-a$ we have $D_y<0$, and $S(A)=0$ forces some positive values. With the reversed signs of \eqref{e:d} the integral in \eqref{e:sub} is now strictly positive and the last term vanishes. Hence $S(2A)>0$, so $B<2A$.}%
{当 $t=A$ 时有 $m_0<y<b$。在 $b-y<v<y-a$ 上有 $D_y<0$，而 $S(A)=0$ 迫使 $D_y$ 也取到正值。此时用 \eqref{e:d} 的反向不等式，\eqref{e:sub} 的积分严格为正，末项为零。因此 $S(2A)>0$，即 $B<2A$。}

\say{Constant midpoints.}{中点固定。}%
\Bi{If $c=m_0$, monotonicity makes all midpoints equal. For $0<t\le2/(a+b)$ the second sine factor in \eqref{e:layer} is positive at every interior level, so the sign is that of $\sin(2\pi m_0t)$. Thus $B=2A$.}%
{若 $c=m_0$，由单调性，各层中点相同。当 $0<t\le2/(a+b)$ 时，\eqref{e:layer} 中第二个正弦因子在所有内层为正，故符号与 $\sin(2\pi m_0t)$ 相同，因而 $B=2A$。}
\end{prf}

\Bi{In particular a symmetric weight here misses the orbit $2^\Z/m_0$. Its transform has zero imaginary part at $2^n/m_0$ for $n\ge-1$ by symmetry, and positive imaginary part for $n\le-2$.}%
{特别地，此处的对称权漏掉轨道 $2^\Z/m_0$。对称性保证在 $n\ge-1$ 时变换在 $2^n/m_0$ 的虚部为零，而在 $n\le-2$ 时虚部为正。}

\section{\Bi{The widest negative interval for a tent}{三角权端点比最大的负区间}}\label{s:tent}

\Bi{Under the hypotheses of Theorem~\ref{t:tent}, put $\ell=b-a$. The midpoint of the level at height $z$ is $(1-z)m_0+zc$. Two integrations by parts give}%
{在定理~\ref{t:tent} 的假设下，令 $\ell=b-a$。高度 $z$ 处的截面中点为 $(1-z)m_0+zc$。两次分部积分给出}
\begin{equation}\label{e:sines}
 S(t)=\frac{\ell}{(c-a)(b-c)(2\pi t)^2}
 \big\{\sin(2\pi ct)-(1-p)\sin(2\pi at)-p\sin(2\pi bt)\big\}.
\end{equation}

\begin{prf}[\Bi{Proof of Theorem~\ref{t:tent}}{定理~\ref{t:tent} 的证明}]
\Bi{Proposition~\ref{p:motion} gives the sign in \eqref{e:sharp}. We need a lower bound when $p\ge1/2$, and a comparison with later components for all $p$. Let $X$ have probability density $2W/\ell$, $m=\mathbb EX$ and $Y=(X-m)/\ell$. Integrating the two linear pieces, for integers $r\ge0$ we obtain}%
{命题~\ref{p:motion} 给出了 \eqref{e:sharp} 中的符号。还需要在 $p\ge1/2$ 时给出下界，并在所有峰位下比较后续分支。设 $X$ 的概率密度为 $2W/\ell$，$m=\mathbb EX$，$Y=(X-m)/\ell$。对两段直线分别积分，得到对整数 $r\ge0$ 有}
\[
 \mathbb E\left(\frac{X-a}{\ell}\right)^r
   =\frac{2(1+p+\cdots+p^r)}{(r+1)(r+2)}.
\]
\Bi{Hence}%
{于是}
\begin{equation}\label{e:moments}
 \begin{gathered}
 m=(a+b+c)/3,\qquad |Y|\le2/3,\qquad
 \mathbb E Y^2=(1-p+p^2)/18,\\
 \mathbb E Y^3=(1-2p)(1+p)(2-p)/270.
 \end{gathered}
\end{equation}

\say{A bound on the phase.}{相位上界。}%
\Bi{Suppose $p\ge1/2$. We have $m_0\le m\le c$, $\mathbb E Y^2\le1/18$ and $0\le-\mathbb E Y^3\le1/135$ by the monotonicity of the cubic on this half interval. Write $f$ for the density of $Y$. Applying the reversed \eqref{e:d} at $y=m$ and rescaling shows that $f(v)-f(-v)$ for $v>0$ is nonnegative up to a transition and nonpositive thereafter. For $p=1/2$ it vanishes identically. The signed density $v(f(v)-f(-v))$ has integral zero over $v>0$. It therefore integrates decreasing functions to nonnegative values, and increasing ones to nonpositive values, by subtracting the value at the transition.}%
{设 $p\ge1/2$。有 $m_0\le m\le c$，$\mathbb E Y^2\le1/18$，而三次式在这一半区间的单调性给出 $0\le-\mathbb E Y^3\le1/135$。记 $Y$ 的密度为 $f$。在 $y=m$ 处用 \eqref{e:d} 的反向不等式并缩放，得到 $v>0$ 时 $f(v)-f(-v)$ 在某分界点之前非负、之后非正。$p=1/2$ 时差值恒为零。带符号密度 $v(f(v)-f(-v))$ 在正半轴的积分为零。因此，对它积分时，递减函数给出非负值，递增函数给出非正值。只需先减去函数在分界点的值。}

\Bi{For $0\le w\le\pi$, the function $\operatorname{sinc}w=\int_0^1\cos(sw)\dd s$ decreases, and $\operatorname{sinc}w-1+w^2/6$ increases. The latter follows by differentiating and using $\sin(sw)\le sw$. Test the two functions at $w=uv$ with $0\le u\le13\pi/10$, so $u|Y|\le13\pi/15$. This gives}%
{对 $0\le w\le\pi$，函数 $\operatorname{sinc}w=\int_0^1\cos(sw)\dd s$ 递减，而 $\operatorname{sinc}w-1+w^2/6$ 递增。后一结论可由求导后使用 $\sin(sw)\le sw$ 得出。取 $0\le u\le13\pi/10$，有 $u|Y|\le13\pi/15$。把这两个函数在 $w=uv$ 处代入，得到}
\begin{align*}
 0\le\mathbb E\sin(uY)&\le-u^3\mathbb E Y^3/6\le u^3/810,\\
 \mathbb E\cos(uY)&\ge1-u^2/36>0 .
\end{align*}
\Bi{In the second line we used $\cos w\ge1-w^2/2$. Thus if $t\ell\le13/20$ and $u=2\pi t\ell$, using $3.141<\pi<22/7$ we have}%
{第二行用到了 $\cos w\ge1-w^2/2$。因此，当 $t\ell\le13/20$ 且 $u=2\pi t\ell$ 时，由 $3.141<\pi<22/7$ 得}
\begin{equation}\label{e:eta}
 0\le\eta(t):=\arg\mathbb E\ee^{\ii uY}
 \le\frac{(143/35)^3}{810(1-(143/35)^2/36)}
 <0.15701<\pi/20 .
\end{equation}
\Bi{Since $\ell A\le\ell/(a+b)\le1/3$, this holds through $39A/20$. At $A$, the phase $2\pi mA+\eta(A)$ is strictly between $0$ and $2\pi$ and its sine vanishes. Therefore $2\pi mA\le\pi$. We already have $S<0$ on $(A,1/b]$. For $1/b\le t\le39A/20$, if nonempty,}%
{因 $\ell A\le\ell/(a+b)\le1/3$，此估计一直适用至 $39A/20$。在 $A$ 处相位 $2\pi mA+\eta(A)$ 严格介于 $0$ 与 $2\pi$ 之间，且其正弦为零，故 $2\pi mA\le\pi$。已知 $S<0$ 在 $(A,1/b]$ 上成立。若 $1/b\le t\le39A/20$ 的区间非空，在其上有}
\[
 \pi<2\pi m/b\le2\pi mt+\eta(t)<39\pi/20+\pi/20=2\pi .
\]
\Bi{This proves $B>39A/20$.}%
{故 $B>39A/20$。}

\say{Comparison with later components.}{比较后续分支。}%
\Bi{By \eqref{e:sines}, $S(t)\ge0$ whenever $ct=j+1/4$, $j=1,2,\ldots$. Since $A<5/(4c)$, the first component ends no later than $5/(4c)$. For $p\ge1/2$ we have $B>1/b$, so each later component up to that checkpoint has endpoint ratio at most $5b/(4c)\le5/3$. For $p<1/2$ we have $B>2A>2/(a+b)$, giving the bound $5(a+b)/(8c)<15/8$ instead. From the checkpoint onwards, successive checkpoint ratios are at most $9/5$. This proves that the first ratio is the largest.}%
{由 \eqref{e:sines}，当 $ct=j+1/4$，$j=1,2,\ldots$ 时，有 $S(t)\ge0$。因为 $A<5/(4c)$，首个分支不晚于 $5/(4c)$ 结束。若 $p\ge1/2$，则 $B>1/b$，故其后直至该检查点的每个分支的端点比至多为 $5b/(4c)\le5/3$。若 $p<1/2$，则 $B>2A>2/(a+b)$，相应上界为 $5(a+b)/(8c)<15/8$。从该检查点开始，相邻检查点之比至多为 $9/5$。所以首个分支的端点比最大。}

\say{A numerical instance.}{一个数值例子。}%
\Bi{For $(a,c,b)=(1,5/4,2)$ define $I(n)=10^{-15}(n,n+1)$. The sign tests in Section~\ref{s:cert} give}%
{取 $(a,c,b)=(1,5/4,2)$，记 $I(n)=10^{-15}(n,n+1)$。第~\ref{s:cert} 节的符号检验给出}
\[
 A\in I(353816211844494),\qquad B\in I(714362037375882).
\]
\Bi{Indeed, the signs at the two pairs of endpoints are $+,-$ and $-,+$. The first bracket is inside $(1/3,1/2)$ where the first zero is unique. Also $B>2A>0.70$ and $2A$ is below the second bracket. On $[0.70,0.72]$ the expression in braces in \eqref{e:sines} is increasing because the three cosines in its derivative have signs $+,-,-$ in order. Thus no intervening zero was skipped. Dividing the brackets proves the stated bounds.}%
{具体来说，两对端点的符号分别为 $+,-$ 和 $-,+$。首个区间位于 $(1/3,1/2)$ 内，此处首根唯一。又有 $B>2A>0.70$，且 $2A$ 小于第二个区间的左端点。在 $[0.70,0.72]$ 上，\eqref{e:sines} 大括号内的表达式递增，因为其导数中三项余弦的符号依次是 $+,-,-$。故中间没有跳过零点。将两个区间相除即得所述界。}
\end{prf}

\begin{cor}\label{c:narrow}
\Bi{Fix $0<p<1$ and let $\ell/a\to0$. With $\kappa_3=\ell^3\mathbb E Y^3$ from \eqref{e:moments},}%
{固定 $0<p<1$，令 $\ell/a\to0$。以 \eqref{e:moments} 中的三阶矩记 $\kappa_3=\ell^3\mathbb E Y^3$，则}
\[
 \La=2+\pi^2\kappa_3/m^3+O((\ell/a)^5).
\]
\end{cor}

\begin{prf}
\Bi{The characteristic function of $X-m$ is uniformly close to one on bounded $mt$ intervals. The imaginary part of its logarithm is odd and has no linear term. With $z=2\pi mt$, the full phase is}%
{在 $mt$ 有界的区间内，$X-m$ 的特征函数一致接近一。其对数的虚部为奇函数，且无一次项。取 $z=2\pi mt$，总相位为}
\[
 z-\frac{\kappa_3 z^3}{6m^3}+O((\ell/a)^5).
\]
\Bi{The remainder has the same order after differentiation in $z$, by the analytic expansion of $\log\mathbb E\exp(\ii wY)$ about zero at $w=z\ell/m$, with $|Y|\le2/3$. The phase therefore increases through its first two positive multiples of $\pi$. For $j=1,2$, the corresponding root satisfies $z/(j\pi)=1+j^2\pi^2\kappa_3/(6m^3)+O((\ell/a)^5)$. Divide the two roots.}%
{由 $|Y|\le2/3$，在零点附近对 $\log\mathbb E\exp(\ii wY)$ 作解析展开并取 $w=z\ell/m$，可知对 $z$ 求导后的余项仍为同阶。因此相位递增通过最初两个正的 $\pi$ 倍数。对 $j=1,2$，相应根满足 $z/(j\pi)=1+j^2\pi^2\kappa_3/(6m^3)+O((\ell/a)^5)$。两根相除即得。}
\end{prf}

\section{\Bi{Success and failure to the right of symmetry}{对称峰右侧的成功与漏检}}\label{s:bands}

\Bi{Use $a=1$, $b=2$, $c=3/2+\lambda$ and $p=1/2+\lambda$ where $0\le\lambda<1/2$. All statements in this section concern the grid $2^k$ at the fixed origin. Write}%
{取 $a=1$，$b=2$，$c=3/2+\lambda$，$p=1/2+\lambda$，其中 $0\le\lambda<1/2$。本节均在固定原点处讨论网格 $2^k$。记}
\begin{equation}\label{e:survivor}
 \begin{aligned}
 G_p(x,y)&=\sin(2\pi y)-(1-p)\sin(2\pi x)-p\sin(4\pi x),\\
 E_\lambda&=\{x\in[1/4,1/2]:G_p(2^kx,2^kcx)\ge0\ \ (\forall k\ge0)\}.
 \end{aligned}
\end{equation}
\Bi{Every dyadic orbit has a representative in this interval. Earlier scales have $t\le1/4$ and $S(t)>0$. Thus by \eqref{e:sines} and Theorem~\ref{t:grid}, failure is equivalent to $E_\lambda\ne\varnothing$. The set of such parameters is relatively closed by compactness in $x$.}%
{每条二进轨道在此区间都有代表点。更早的尺度满足 $t\le1/4$，故 $S(t)>0$。于是由 \eqref{e:sines} 与定理~\ref{t:grid}，漏检等价于 $E_\lambda\ne\varnothing$。由 $x$ 所在区间的紧性，此类参数构成相对闭集。}

\begin{thm}\label{t:bands}
\Bi{For every even $n\ge16$, detection holds throughout the interval}%
{对每个偶数 $n\ge16$，下列整个区间均有检出性，}
\begin{equation}\label{e:yes}
 7/4\le 2^n\lambda\le89/20 .
\end{equation}
\Bi{The lower right density of the successful parameters at zero is at least $18/35$. For every even $m\ge18$ the interval}%
{成功参数集在零点的右下密度至少为 $18/35$。对每个偶数 $m\ge18$，区间}
\begin{equation}\label{e:no}
 76<2^m\lambda<77
\end{equation}
\Bi{contains a set of positive Lebesgue measure on which $\dH E_\lambda>3/20$.}%
{均含有一个正勒贝格测度的参数集，其上 $\dH E_\lambda>3/20$。}
\end{thm}

\begin{center}
\begingroup
\setlength{\unitlength}{1pt}
\definecolor{ochre}{rgb}{0.63,0.26,0.06}
\begin{picture}(418,62)
 \color{hair}\put(20,24){\rule{378pt}{1pt}}
 \color{greenblue}\put(20,22.5){\rule{194.4pt}{4pt}}
 \put(18,19.5){\rule{4pt}{10pt}}\put(212.4,19.5){\rule{4pt}{10pt}}
 \put(396,19.5){\rule{4pt}{10pt}}
 \put(117,39){\makebox(0,0){{\smallbold\Bi{Every parameter succeeds}{整个区间均检出}}}}
 \color{ochre}\put(236,19.5){\rule{4.5pt}{10pt}}
 \put(238,29.5){\rule{0.6pt}{22pt}}\put(238,51.5){\rule{6pt}{0.6pt}}
 \put(248,51.5){\makebox(0,0)[l]{{\smallbold\Bi{Positive measure of failures}{含正测度漏检集}}}}
 \put(248,36.5){\makebox(0,0)[l]{{\Aside $(76/16,77/16)$}}}
 \color{navy}
 \put(20,10){\makebox(0,0){{\Aside $7/4$}}}
 \put(214.4,10){\makebox(0,0){{\Aside $89/20$}}}
 \put(398,10){\makebox(0,0){{\Aside $7$}}}
\end{picture}\par
\endgroup
\parbox{0.94\textwidth}{\Aside\color{quiet}
\Bi{Guaranteed bands over one factor of four in $2^n\lambda$ for even $n\ge18$. Use $m=n+4$ in \eqref{e:no}. The narrow mark locates an interval containing failures. The theorem makes no assertion for every point of that interval. The right endpoint starts the next success interval.}%
{偶数 $n\ge18$ 时，横轴为 $2^n\lambda$，图中显示横坐标从左端扩大至四倍时的已知区间。在 \eqref{e:no} 中取 $m=n+4$。窄色块所标区间内存在正测度的漏检集，未断言其中每一点都漏检。最右端的点是下一段成功区间的起点。}}
\end{center}

\Bi{The dimension here concerns the missed scales $x$. The statement gives no dimension bound for the set of counterexample frequencies $\alpha$. We prove the two parts separately, using the finite checks justified in Section~\ref{s:cert}. All finite decimals denote exact rationals.}%
{这里的维数针对漏检尺度 $x$。本定理未给出反例频率 $\alpha$ 所成集合的维数界。下文分别证明两部分，所用的有限检验由第~\ref{s:cert} 节论证。所有有限小数都表示精确有理数。}

\subsection{\Bi{Three tests exclude every missed scale}{用三次检验排除全部漏检尺度}}

\begin{prf}[\Bi{Proof of the success statement}{成功区间的证明}]
\Bi{Fix an even $n\ge16$, let $H_0=2^n\lambda\in[7/4,89/20]$ and put $\delta=(89/20)2^{-16}$. If $x\in E_\lambda$, write}%
{固定偶数 $n\ge16$，设 $H_0=2^n\lambda\in[7/4,89/20]$，$\delta=(89/20)2^{-16}$。若 $x\in E_\lambda$，写成}
\[
 x=1/3-\lambda u,\qquad
 y=cx=1/2+\lambda(1/3-3u/2)-\lambda^2u.
\]
\Bi{At $t=x,2x$ the expression $G_p(t,ct)$ differs by at most $(2+2\pi t)\lambda$ from its symmetric value $\sin(3\pi t)(1-\cos(\pi t))$. If $x>1/3$, the symmetric value at $x$ is at most $-3(x-1/3)$, by the chord bound on $[0,\pi/2]$ and $1-\cos(\pi x)\ge1/2$. If $x<1/3$, its value at $2x$ is at most $-12(1/3-x)$, since $1-\cos(2\pi x)\ge1$. Thus $|u|\le2$.}%
{当 $t=x,2x$ 时，$G_p(t,ct)$ 与对称情形的值 $\sin(3\pi t)(1-\cos(\pi t))$ 相差至多 $(2+2\pi t)\lambda$。若 $x>1/3$，由 $[0,\pi/2]$ 上正弦的弦线下界及 $1-\cos(\pi x)\ge1/2$，对称情形在 $x$ 处的值至多为 $-3(x-1/3)$。若 $x<1/3$，则因 $1-\cos(2\pi x)\ge1$，在 $2x$ 处的值至多为 $-12(1/3-x)$。故 $|u|\le2$。}

\Bi{Denote the first two tests by $F_k=G_p(2^kx,2^ky)$, $k=0,1$. Expanding at $(x,y,p)=(1/3,1/2,1/2)$ gives linear coefficients}%
{记头两次检验为 $F_k=G_p(2^kx,2^ky)$，$k=0,1$。在 $(x,y,p)=(1/3,1/2,1/2)$ 处展开，一次项系数为}
\begin{equation}\label{e:linear}
 P_0(u)=\sqrt3-2\pi/3+3\pi u/2,\qquad
 P_1(u)=4\pi/3-\sqrt3-9\pi u .
\end{equation}
\Bi{Whenever $|u|\le U$, $|y-1/2|\le V\lambda$, set $Z=4\pi$. We have}%
{只要 $|u|\le U$，$|y-1/2|\le V\lambda$，记 $Z=4\pi$，则}
\begin{equation}\label{e:taylor}
 \left|F_k/\lambda-P_k(u)\right|\le\lambda C(U,V),\qquad
 C(U,V)=ZU+\tfrac12(ZV)^2+\tfrac54(ZU)^2+3ZU .
\end{equation}
\Bi{The first term covers the quadratic displacement of $y$. Taylor's inequality $|\sin(v+d)-\sin v-d\cos v|\le d^2/2$ gives the next two, using half weights and horizontal multipliers $1,2$. The last bounds the two horizontal displacements multiplied by the change of weight.}%
{首项控制 $y$ 的二次偏移。接下来两项来自泰勒不等式 $|\sin(v+d)-\sin v-d\cos v|\le d^2/2$，其中水平两项各带一半权重，相位倍数为 $1,2$。末项控制水平两项的位移乘以权重变化的部分。}

\Bi{First take $U=2$, $V=10/3+2\delta$, so $C<2000$. Then $P_0(0)+2000\delta<0$ and $P_1(1/10)+2000\delta<0$ force $0<u<1/10$. Now take $U=1/10$, $V=1/3$. We get $C<18$ and}%
{先取 $U=2$，$V=10/3+2\delta$，则 $C<2000$。由 $P_0(0)+2000\delta<0$ 和 $P_1(1/10)+2000\delta<0$ 可知 $0<u<1/10$。再取 $U=1/10$，$V=1/3$，得到 $C<18$，且}
\[
 P_0(0.076)+18\delta<0,\qquad P_1(0.088)+18\delta<0 .
\]
\Bi{Thus $0.076<u<0.088$. These rational comparisons use only $3.141<\pi<22/7$ and $1.732<\sqrt3<1.7321$. Since $2^n\equiv1\bmod3$, test $n$ is within $(2+2\pi H_0|u|)\lambda<0.01$ of}%
{所以 $0.076<u<0.088$。这些有理比较只用到 $3.141<\pi<22/7$ 和 $1.732<\sqrt3<1.7321$。因为 $2^n\equiv1\bmod3$，第 $n$ 次检验与下式相差至多 $(2+2\pi H_0|u|)\lambda<0.01$，}
\begin{equation}\label{e:box}
 Q(H_0,u)=G_{1/2}\left(1/3-H_0u,\,H_0(1/3-3u/2)\right).
\end{equation}
\Bi{On the entire closed rectangle the bound $Q<-0.01$ follows from the subdivision in Section~\ref{s:cert}. This contradicts the test at $n$. Finally, the intervals $[a',b']2^{-n}$, $a'=7/4,b'=89/20$, shrink by factors of four. The proportion covered in $(0,t)$ increases across each interval and decreases in the gaps as $t$ increases. At any left endpoint in this sequence the proportion is $(b'-a')/(3a')=18/35$ by summing a geometric series.}%
{在整个闭矩形上，第~\ref{s:cert} 节的细分检验给出 $Q<-0.01$，这与第 $n$ 次检验矛盾。最后，令 $a'=7/4,b'=89/20$，各区间 $[a',b']2^{-n}$ 逐次缩为四分之一。随 $t$ 增大，这族区间在 $(0,t)$ 内的占比在每个区间中递增，在空隙中递减。将几何级数求和，得到每个左端点处的占比均为 $(b'-a')/(3a')=18/35$。}
\end{prf}

\subsection{\Bi{A planar set built from return words}{用回返词构造平面集合}}\label{s:words}

\Bi{Subdivide the unit square into $512^2$ closed cells. Index them by their lower left corners $(i,j)/512$. Retain a cell when the following expression, using separate extrema over that cell, exceeds $1/1000$,}%
{把单位正方形分成 $512^2$ 个闭方格，以左下角 $(i,j)/512$ 的两个分子编号。在各方格上分别取极值，若下式超过 $1/1000$ 就保留该格，}
\begin{equation}\label{e:cells}
 \min\sin(2\pi y)-\tfrac12\max\sin(2\pi x)-\tfrac12\max\sin(4\pi x).
\end{equation}
\Bi{From a retained $(i,j)$ draw an edge to every retained}%
{从保留的 $(i,j)$ 向以下每个保留格连一条有向边，}
\[
 (2i+\epsilon,\,2j+\epsilon')\pmod {512},\qquad
 \epsilon,\epsilon'\in\{0,1\}.
\]
\Bi{Let $M$ count walks of exactly $800$ steps starting and ending at $(364,32)$, allowing repetitions. The integer certificate in Section~\ref{s:cert} gives $M>2^{920}$.}%
{令 $M$ 为从 $(364,32)$ 出发、恰好 $800$ 步回到该点的游走数，允许重复经过顶点。第~\ref{s:cert} 节的整数证书给出 $M>2^{920}$。}

\begin{lem}\label{l:words}
\Bi{There is a planar digit set $K$ with $M$ digits in base $2^{800}$, contained in $[364,365]/512\times[32,33]/512$, such that}%
{存在一个以 $2^{800}$ 为底、有 $M$ 个数位的平面数字集 $K$，它包含于 $[364,365]/512\times[32,33]/512$，且}
\begin{equation}\label{e:all}
 G_{1/2}(2^k U,2^k V)>1/1000
 \quad\big((U,V)\in K,\ k\ge0\big).
\end{equation}
\end{lem}

\begin{prf}
\Bi{Each vertex supplies the most significant bit of each of its two nine-bit coordinates. Read the first $800$ pairs including the start and excluding the final return. These form two integers, one planar digit. Nine successive bit pairs recover a vertex by the shift rule. Near the end complete the window with the leading bits of the fixed terminal vertex. The digit therefore determines the entire walk.}%
{每个顶点的两个坐标各有九个二进位，取各自最高位组成一对。读取前 $800$ 对，计入起点，略去末次返回的终点。由此得到两个整数，合为一个平面数位。由移位规则，连续九对二进位能恢复一个顶点。接近末尾时用固定终点的高位补足窗口。因此一个数位就确定整条游走。}

\Bi{Use all infinite concatenations of these digits in the two coordinates. Each block starts at the terminal vertex of its predecessor, so the nine-bit rule holds across boundaries. Deleting $k$ bit pairs from the expansion yields a point of the specified closed cell and differs from $(2^kU,2^kV)$ by an integer vector. This use of closed cells also handles binary endpoints with two expansions. Apply periodicity and \eqref{e:cells}.}%
{在两个坐标中取这些数位的任意无穷拼接。每块起点就是前一块的终点，因此九位规则跨边界仍成立。从展开中删去前 $k$ 对二进位得到的点落在指定闭格内，且与 $(2^kU,2^kV)$ 只差一个整数向量。使用闭格还涵盖了有两种展开的二进端点。由周期性和 \eqref{e:cells} 即得结论。}
\end{prf}

\subsection{\Bi{Attaching the common initial segment}{接入共同初段}}

\begin{lem}\label{l:attach}
\Bi{For each even $m\ge18$, let $\lambda=y/x-3/2$ for the similarity below. Every $(U,V)\in K$ yields $\lambda$ satisfying \eqref{e:no} and $x\in E_\lambda$.}%
{对每个偶数 $m\ge18$，下列相似映射把每个 $(U,V)\in K$ 映到点 $(x,y)$，使得 $\lambda=y/x-3/2$ 满足 \eqref{e:no}，且 $x\in E_\lambda$，}
\begin{equation}\label{e:attach}
\begin{aligned}
 u&=(U-1)2^{-10},&v&=V2^{-10},&e_0&=2^{-m},\\
 A_0&=19/3-u,& B_0&=16+v,&H_1&=3B_0+9A_0/2,\\
 x&=1/3-A_0e_0,& y&=1/2+B_0e_0.&&
\end{aligned}
\end{equation}
\end{lem}

\begin{prf}
\Bi{Here $u$ is a new variable. The starting cell gives}%
{此处 $u$ 为新变量。由起始方格有}
\[
 -2^{19}u\in[147,148],\qquad 2^{19}v\in[32,33],
 \qquad 76.50<H_1<76.51.
\]
\Bi{Thus $1/4<x<1/2$, $\lambda/e_0=H_1/(1-3A_0e_0)\in(76,77)$ and $2\lambda<0.001$. We check \eqref{e:survivor} in order, always using $p=1/2+\lambda$.}%
{所以 $1/4<x<1/2$，$\lambda/e_0=H_1/(1-3A_0e_0)\in(76,77)$，且 $2\lambda<0.001$。现依次检验 \eqref{e:survivor}，始终取 $p=1/2+\lambda$。}

\say{The first two steps.}{头两步。}%
\Bi{Divide the tests at $k=0,1$ by $e_0$. Their respective leading terms are}%
{将 $k=0,1$ 的检验式除以 $e_0$，主项分别为}
\[
 -2\pi B_0-3\pi A_0/2+\sqrt3 H_1>2,\qquad
 4\pi B_0-3\pi A_0-\sqrt3 H_1>8 .
\]
\Bi{The Taylor bound used in \eqref{e:taylor}, with $Z=4\pi$, bounds each error after division by}%
{如 \eqref{e:taylor} 中取 $Z=4\pi$，同样的泰勒界给出除法后的各项误差均不超过}
\[
 e_0\left(\tfrac12(ZB_0)^2+\tfrac54(ZA_0)^2+
  3\cdot77 ZA_0+3\sqrt3\cdot77 A_0\right)<1/4 .
\]
\Bi{The final term uses $\lambda/e_0-H_1=3A_0\lambda$.}%
{最后一项来自 $\lambda/e_0-H_1=3A_0\lambda$。}

\say{Intermediate steps.}{进入末七步之前。}%
\Bi{Let $k\ge2$, $r=m-k\ge8$. The vertical sine is $\sin(2\pi B_0 2^{-r})\ge6B_0 2^{-r}$ by $\sin z\ge z-z^3/6$ for $z\ge0$ in this range. The horizontal coordinate is within $A_0 2^{-r}$ of $1/3$ or $2/3$ modulo one. At those points the weighted sum of the two horizontal sines has absolute value $\sqrt3\lambda$. Using its derivative bound and $k\ge2$, this sum is at most}%
{设 $k\ge2$，$r=m-k\ge8$。在此范围内由 $\sin z\ge z-z^3/6$ 得纵向项 $\sin(2\pi B_0 2^{-r})\ge6B_0 2^{-r}$。横坐标模一后与 $1/3$ 或 $2/3$ 的距离不超过 $A_0 2^{-r}$。在这两点，两个水平正弦的加权和的绝对值为 $\sqrt3\lambda$。用导数界及 $k\ge2$，该和至多为}
\[
 2\pi(1+p)A_0 2^{-r}+\sqrt3\lambda
 \le(60+77\sqrt3/4)2^{-r}<96\cdot2^{-r}.
\]
\Bi{This is strictly below the vertical term.}%
{此界严格小于纵向项。}

\say{Seven transitions.}{七步过渡。}%
\Bi{For $r=7,6$, the vertical sines exceed $0.70,0.999$, respectively, whereas the horizontal bound is $60\cdot2^{-r}+77\sqrt3\,2^{-18}$. For the lower bounds on sine one can use the alternating polynomial through degree eleven at the lower endpoint of the radian interval and subtract the interval width. For $r=5,4,3,2$ first set $u=v=\lambda=0$ to obtain, in order, the following coordinates modulo one,}%
{当 $r=7,6$ 时，纵向正弦分别大于 $0.70,0.999$，横向上界则为 $60\cdot2^{-r}+77\sqrt3\,2^{-18}$。纵向下界可在弧度区间下端点用截至十一次的交错多项式计算，再减去区间宽度。当 $r=5,4,3,2$ 时，先取 $u=v=\lambda=0$，依次得到下列模一坐标，}
\[
 (15/32,1/2),\qquad(15/16,0),\qquad(7/8,0),\qquad(3/4,0).
\]
\Bi{At each point $G_{1/2}>0.09$ by the finite checks. The perturbation costs at most $(3\pi|u|+2\pi v)/4+2\lambda<0.002$. At $r=1$ the coordinates are $1/2+u/2,v/2$. The horizontal sum is negative, because $u<0$, $p\ge1/2$ and $\sin(2\pi|u|)>\sin(\pi|u|)$. The vertical term is positive.}%
{有限检验给出这四点均有 $G_{1/2}>0.09$。扰动的损失至多为 $(3\pi|u|+2\pi v)/4+2\lambda<0.002$。当 $r=1$ 时，坐标为 $1/2+u/2,v/2$。由于 $u<0$，$p\ge1/2$ 且 $\sin(2\pi|u|)>\sin(\pi|u|)$，水平加权和为负，而纵向项为正。}

\say{All later steps.}{全部后续步骤。}%
\Bi{For $k=m,\ldots,m+9$ the coordinates have representatives $2^{k-m}(u,v)$ in $(-1/4,0)\times(0,1/2)$, so both horizontal sines are negative. At $m+10$ the coordinates agree with $(U,V)$ modulo one. Equation \eqref{e:all} and the loss of at most $2\lambda<0.001$ from changing $p$ now finish the proof.}%
{当 $k=m,\ldots,m+9$ 时，坐标有代表元 $2^{k-m}(u,v)$ 位于 $(-1/4,0)\times(0,1/2)$，故两个水平正弦均为负。到 $m+10$ 时，坐标模一恰与 $(U,V)$ 相同。此后用 \eqref{e:all}，并计入改变 $p$ 所致至多 $2\lambda<0.001$ 的损失即可。}
\end{prf}

\subsection{\Bi{Finding many slopes}{正测度的斜率集}}

\begin{prf}[\Bi{Completion of Theorem~\ref{t:bands}}{定理~\ref{t:bands} 的余下证明}]
\Bi{Equip $K$ with the independent uniform digit measure. Its dimension is}%
{在 $K$ 上取独立等权数字测度。其维数为}
\begin{equation}\label{e:dim}
 s=\frac{\log_2 M}{800}>\frac{23}{20}.
\end{equation}
\Bi{Indeed each generation $j$ uses $M^j$ different squares of side $2^{-800j}$ with equal code probabilities. A ball of this radius meets a bounded number of such closed squares and a ball of twice this radius contains the square of a code of the centre, proving exact dimensionality at the grid scales and hence at all scales.}%
{事实上，第 $j$ 代有 $M^j$ 个边长为 $2^{-800j}$ 的不同方格，编码概率相等。以此边长为半径的球只与有界多个这样的闭格相交，而半径加倍后便包含球心的一个编码所在的整格。这先给出网格尺度上的恰维性，进而给出所有尺度上的恰维性。}

\Bi{Use the following special case of \cite[Theorem 1.1]{proj}. For a planar uniform base-$b$ digit measure of dimension $s>1$, radial projection from every fixed centre is absolutely continuous with respect to arc length, and for almost every direction in the projected law the intersection of the digit set with the corresponding ray has Hausdorff dimension $s-1$. Apply it with $b=2^{800}$ and centre the inverse image of the origin under \eqref{e:attach}. The similarity is a positive homothety followed by a translation. On its image the angular coordinate and $y/x-3/2$ are bi-Lipschitz equivalent because $x$ is bounded away from zero and the slopes stay bounded. Thus the law of $\lambda$ is absolutely continuous.}%
{用 \cite{proj} 定理 1.1 的以下特例。对维数 $s>1$ 的平面等权 $b$ 进数字测度，从任意固定中心作径向投影，所得测度关于弧长绝对连续，且对该投影分布几乎处处的方向，原数字集与相应射线交集的豪斯多夫维数为 $s-1$。取 $b=2^{800}$，中心为 \eqref{e:attach} 下原点的逆像。这个相似映射是正比例缩放后接平移。在其像上，因 $x$ 远离零且斜率有界，角度坐标与 $y/x-3/2$ 双 Lipschitz 等价。所以 $\lambda$ 的分布绝对连续。}

\Bi{Take a Borel set of full image probability where the slicing conclusion holds. It has positive length. On each such ray the first coordinate is bi-Lipschitz, and Lemma~\ref{l:attach} puts its entire intersection with the image of $K$ into $E_\lambda$ after taking this coordinate. Therefore $\dH E_\lambda\ge s-1>3/20$. An almost-every-centre projection theorem alone would leave this step open.}%
{取一个切片结论成立且像概率为一的博雷尔集，它具有正长度。在每条这样的射线上，第一坐标是双 Lipschitz 映射。由引理~\ref{l:attach}，射线与 $K$ 的相似像的整个交集取第一坐标后均落入 $E_\lambda$。所以 $\dH E_\lambda\ge s-1>3/20$。只对几乎处处中心成立的投影定理不足以完成这一步。}
\end{prf}

\section{\Bi{Exact finite checks}{严格有限检验}}\label{s:cert}

\Bi{The file \code{certificates/tents.json} records the two root brackets, a subdivision of the parameter rectangle and seven integer return counts. All inputs are given above. The following verification uses integer and rational arithmetic. The verifier reconstructs the graph without trusting any saved adjacency list.}%
{文件 \code{certificates/tents.json} 记录两个根区间、参数矩形的细分及七个整数回返数。全部输入已在上文给出。以下检验使用整数和有理数运算。验证程序重新构造图，无须信任预存的邻接表。}

\say{Sine enclosures.}{正弦包围区间。}%
\Bi{Let $S_0=10^{32}$. In \code{verification/tents.py} use the first $26$ terms of each alternating series in $\pi=16\arctan(1/5)-4\arctan(1/239)$. The first omitted term bounds each error by $1/(53d^{53})$ for $d=5,239$. Both endpoints give the same $P=\lfloor S_0\pi\rfloor$. Reduce the phase $v$ in turns to $[-1/2,1/2]$, then compute}%
{令 $S_0=10^{32}$。在 \code{verification/tents.py} 中，对 $\pi=16\arctan(1/5)-4\arctan(1/239)$ 中的每个交错级数各取前 $26$ 项。对 $d=5,239$，首个略去项给出各自的误差界 $1/(53d^{53})$。所得区间两端给出同一个 $P=\lfloor S_0\pi\rfloor$。把以圈为单位的相位 $v$ 约化到 $[-1/2,1/2]$，再计算}
\[
 X=\lfloor2Pv\rfloor,\qquad T_0=X,\qquad
 T_j=\left\lfloor\frac{-T_{j-1}X^2}{S_0^2(2j)(2j+1)}\right\rfloor
 \quad(1\le j\le24).
\]
\Bi{In units of $1/S_0$, the input error is less than two. Relative to the Taylor polynomial at $X/S_0$, the first recurrence step loses less than one unit, and at every further step the propagated error is multiplied by at most $(22/7)^2/20<1/2$ before flooring. Hence the total polynomial error is below $48$ units. The degree $49$ remainder is below one unit by $S_0(22/7)^{50}<50!$. Thus $(\sum_{j=0}^{24}T_j\pm52)/S_0$ encloses $\sin(2\pi v)$. The root signs and four transitional margins are verified by direct interval substitution.}%
{以 $1/S_0$ 为单位，输入误差小于二。与在 $X/S_0$ 处的泰勒多项式相比，递推第一步损失不到一个单位，此后各步在向下取整前，已有误差最多乘以 $(22/7)^2/20<1/2$。多项式总误差因此小于 $48$ 个单位。由 $S_0(22/7)^{50}<50!$，四十九次多项式的余项小于一个单位。故 $(\sum_{j=0}^{24}T_j\pm52)/S_0$ 包围 $\sin(2\pi v)$。根的符号和四个过渡点的余量都可直接代入区间检验。}

\say{The rectangle.}{参数矩形。}%
\Bi{In \eqref{e:box}, the absolute partial derivatives with respect to $H_0,u$ are at most $2\pi/3$ and $6\pi H_0<84$. For the first, sum $2\pi(1/3-3u/2)$ and $3\pi u$. Start with $[7/4,89/20]\times[0.076,0.088]$. At a rectangle with side lengths $s_H,s_u$, add}%
{在 \eqref{e:box} 中，对 $H_0,u$ 的偏导数绝对值分别至多为 $2\pi/3$ 和 $6\pi H_0<84$。前一个界由 $2\pi(1/3-3u/2)$ 与 $3\pi u$ 相加得到。从 $[7/4,89/20]\times[0.076,0.088]$ 开始，在每个边长为 $s_H,s_u$ 的矩形中，将下式}
\[
 (22/21)s_H+42s_u
\]
\Bi{to the interval upper bound for the centre value of $Q$. Accept if the result is below $-0.01$. Otherwise bisect in $H_0$ if $s_H>40s_u$, and in $u$ otherwise. This gives $62$ terminal rectangles with largest upper bound below $-0.0107195$. The verifier checks both children of every split, so the certificate does not need to specify the search rule.}%
{加到 $Q$ 在矩形中心的区间上界上。若结果小于 $-0.01$，则通过。否则当 $s_H>40s_u$ 时沿 $H_0$ 方向二等分，其余情形沿 $u$ 方向二等分。最后得到 $62$ 个末端矩形，最大的上界小于 $-0.0107195$。验证程序检验每次细分的两个子块，因此证书无须规定搜索规则。}

\say{Closed walks.}{闭路计数。}%
\Bi{For \eqref{e:cells} all possible interior extrema occur on the phase mesh of step $1/512$. In the twice-horizontal phase include the midpoint as well as the endpoints. Taking the extrema separately is a sufficient test for the whole cell. The width of the enclosure for twice \eqref{e:cells} is at most $416/S_0$. No interval for the cell test straddles the cutoff. The counts are}%
{在 \eqref{e:cells} 中，所有可能的内点极值都落在步长为 $1/512$ 的相位网格上。对水平双倍相位，除了两个端点还要计入中点。将各项分别取极值，为整个方格提供充分判据。\eqref{e:cells} 的两倍的包围区间宽度至多为 $416/S_0$。没有方格的检验区间跨过阈值。计数结果如下。}
\begin{center}
\begin{tabular}{@{}lr@{}}
\toprule
\Bi{Retained cells}{保留方格} & $129848$\\
\Bi{Vertices in the strongly connected component of $(364,32)$}{起点 $(364,32)$ 所在强连通分量的顶点} & $3430$\\
\Bi{Directed edges in this component}{分量内的有向边} & $7725$\\
\Bi{Bit length of the number of returns at step $800$}{第 $800$ 步回返数的二进制位数} & $923$\\
\bottomrule
\end{tabular}
\end{center}
\Bi{Intersect the vertices reachable from the start $o$ with those from which $o$ is reachable. Every return walk stays in this intersection. Set $v_0(a)=\mathbf1_{a=o}$ and compute}%
{把从起点 $o$ 可达的顶点集与能到达 $o$ 的顶点集相交。每条回返游走都留在这个交集内。置 $v_0(a)=\mathbf1_{a=o}$，递推}
\[
 v_{n+1}(a)=\sum_{a\to b}v_n(b).
\]
\Bi{Partitioning by the first step shows that $v_n(a)$ counts length-$n$ walks from $a$ to $o$. In particular the last table entry means $2^{922}\le v_{800}(o)<2^{923}$, more than required in \eqref{e:dim}. One may reconstruct the graph from predecessors by choosing each parent coordinate of a target $i$ from $\{\lfloor i/2\rfloor,\lfloor i/2\rfloor+256\}$.}%
{按第一步分类即知 $v_n(a)$ 是从 $a$ 到 $o$ 的 $n$ 步游走数。特别地，表中末行表示 $2^{922}\le v_{800}(o)<2^{923}$，强于 \eqref{e:dim} 所需的界。重建图时也可以从前驱入手，目标坐标 $i$ 的每个前驱坐标从 $\{\lfloor i/2\rfloor,\lfloor i/2\rfloor+256\}$ 中选取。}

\say{Independent regeneration.}{独立再生。}%
\Bi{The generator \code{scripts/generate_tents.py} rounds each turn to a nearest multiple of $2^{-64}$ and encloses the cosine of a dyadic angle by half-angle identities, using integer square roots with outward bounds on a scale of $2^{240}$. For an off-mesh turn it adds $4\cdot2^{-64}$ on either side, since $2\pi\cdot2^{-65}$ suffices. It enumerates successors and counts walks forward. The generated and verified counts agree at lengths $16,32,64,128,256,512,800$. Both programs use the Python standard library. Exact commands, input format and the scope of the tests are in \code{docs/tents.md}.}%
{生成程序 \code{scripts/generate_tents.py} 将每个相位舍入到最近的 $2^{-64}$ 圈的整数倍，通过半角恒等式，用 $2^{240}$ 为尺度、向外取界的整数平方根包围二进角的余弦。对原来不在网格上的相位，向两侧各加 $4\cdot2^{-64}$ 的余量，因为 $2\pi\cdot2^{-65}$ 已经足够。程序枚举后继，并正向计算游走数。在 $16,32,64,128,256,512,800$ 步，两套程序的计数吻合。两者均使用 Python 标准库。运行命令、输入格式和测试范围见 \code{docs/tents.md}。}

\section{\Bi{Formal verification and limits}{形式化范围与未决问题}}\label{s:limits}

\Bi{In the accompanying Lean project, \code{Phase} and \code{Weight} prove the geometric minimum of four for \eqref{e:test}, the integral lower bound and the signed leading-term estimates with a bounded additive error. Strict signs there require the gain to exceed the error. The module \code{TwoPeaks} proves the kernel obstruction in Example~\ref{x:double}. The modules \code{Walks}, \code{BinaryGrid} and \code{Concatenation} prove the counting recurrence, restriction to return paths, distinct labels, and transfer of local cell inequalities to arbitrary concatenations. The concrete trigonometric bounds, graph evaluation and integer total are computer-assisted checks outside Lean. The analytic reduction, scale prescription, tent classification, initial segment estimates and projection argument remain mathematical proofs.}%
{配套 Lean 工程的 \code{Phase} 与 \code{Weight} 证明了判据 \eqref{e:test} 下的几何最小数为四、积分下界和有界加性误差下的带符号主项估计。要得到严格的正负号，还须主项增益超过误差。\code{TwoPeaks} 证明了例~\ref{x:double} 中的核函数障碍。\code{Walks}、\code{BinaryGrid} 和 \code{Concatenation} 证明了计数递推、回返路径的限制、编码互异和从方格局部不等式到任意拼接的传递。具体三角界、图的实际求值及最终整数由 Lean 以外的计算机辅助检验给出。解析归约、尺度指定、三角权分类、初段估计及投影论证仍是书面数学证明。}

\Bi{The results leave open the optimal uniform lower bound for $\La$ over these tents and the full classification of individual dyadic grids as the peak moves right. We do not know whether the sufficient starting indices in Theorem~\ref{t:bands} are minimal or whether failures have a uniform positive relative measure in the indicated intervals.}%
{这些三角权的 $\La$ 的最优统一下界，以及峰位右移时单独对二进网格的完整分类，仍未确定。定理~\ref{t:bands} 中给出的充分起始指标是否最小、漏检集在相应区间中的相对测度是否有统一正下界，也都有待研究。}

\Disclosure
\begin{sources}
\bibitem{proj} {Arithmetic and Fractals}. Nonlinear images and slices of planar digit measures.
Preprint (2026). Version 0.1.0, Theorem 1.1. \url{https://github.com/gouhai65-dot/math-lean-proofs-1/releases/tag/v0.1.0}.
\bibitem{BJ} Dominique Barbolosi and Hendrik Jager. On a theorem of Legendre in the theory of continued fractions.
\emph{Journal de théorie des nombres de Bordeaux} \textbf{6} (1994), 81–94. \url{https://www.numdam.org/item/JTNB_1994__6_1_81_0/}.
\bibitem{CP} Yong-Kum Cho and Young Woong Park. The zeros of certain Fourier transforms: Improvements of Pólya's results.
Preprint (2021). \RefArxiv{2110.01885v1}.
\bibitem{DJ} Arnaud Durand and Stéphane Jaffard. Multivariate Davenport series.
Preprint (2012). \RefArxiv{1205.2343v1}.
\bibitem{GS} Paul Glendinning and Nikita Sidorov. The doubling map with asymmetrical holes.
\emph{Ergodic Theory and Dynamical Systems} \textbf{35} (2015), 1208–1228. \DOI{10.1017/etds.2013.98}. \RefArxiv{1302.2486v2}.
\bibitem{Pet1} Izabela Petrykiewicz. Hölder regularity of arithmetic Fourier series arising from modular forms.
Preprint (2014). \RefArxiv{1311.0655v3}.
\bibitem{Pet2} Izabela Petrykiewicz. Differentiability of arithmetic Fourier series arising from Eisenstein series.
\emph{The Ramanujan Journal} \textbf{42} (2017), 527–581. \DOI{10.1007/s11139-015-9748-y}. \RefArxiv{1411.5871v1}.
\end{sources}
\end{document}
