\def\VersionDate{2026-12-27}
\def\PaperName{\Bi{Radial returns and escape for a Lambert series}{一个 Lambert 级数的径向返回与逃逸}}
\ifzh\else\def\DisplayTitle{Radial returns and escape\\for a Lambert series}\fi
\def\ShortName{\PaperName}
\def\FieldName{\Bi{ANALYTIC NUMBER THEORY}{解析数论}}
\newcommand{\dP}{\dim_{\mathrm P}}
\newcommand{\Esc}{\mathcal E}
\newcommand{\sg}{\operatorname{sgn}}
\newcommand{\Lmb}{\mathcal L}
\newcommand{\eeq}{\mathop{\rm Im}\nolimits}
\newcommand{\rf}{\tfrac}
\begin{document}
\Front{\Bi{At an irrational angle we sample a normalized imaginary part of a fractional Euler derivative of a Lambert series. Which orders force a bounded subsequence for every angle? On any grid whose successive ratios stay in a compact subinterval of $(1,\infty)$ the answer, among orders above one half, is $1$ and all orders at least $11/7$. For unbounded partial quotients a return to zero is forced above the threshold and at order one. At the threshold a positive lower limit in modulus forces a sharp square-root bound on the logarithm of the next partial quotient. In the two escape ranges we determine the joint Hausdorff and packing spectra of the irrationality exponent and the lower power growth rate. The two dimensions are governed by different ways of distributing the large partial quotients.}%
{在无理角处，沿径向采样一个 Lambert 级数的分数阶 Euler 导数，取其归一化虚部。哪些阶数能保证每个无理角都有有界子列？设网格相邻比位于 $(1,\infty)$ 的一个紧子区间。在大于半阶的范围内，答案恰为一阶和不低于 $11/7$ 的各阶。对部分商无界的角，在一阶和高于临界阶时都必有趋零子列。在临界阶，绝对值的下极限若为正，下一部分商的对数就满足一个量级最优的平方根上界。在可以逃逸的两个阶数区间中，我们求出无理性指数和下增长率的联合 Hausdorff 维数与填充维数谱。两种维数分别由不同的大部分商分布决定。}}%
{\Bi{Lambert series, continued fractions, radial limits, irrationality exponent, packing dimension}%
{Lambert 级数，连分数，径向极限，无理性指数，填充维数}}

\section{\Bi{The sampling problem}{采样问题}}\label{r:intro}

\Bi{The coefficients of the Lambert series below lie between $1$ and $\zeta(2)$. Their oscillations near an irrational direction can nevertheless distinguish very different patterns in a continued fraction. Put}%
{下面这个 Lambert 级数的系数介于 $1$ 与 $\zeta(2)$ 之间。在无理方向上趋近单位圆时，振荡却能区分连分数中很不相同的数字分布。令}
\begin{equation}\label{r:L}
 L(z)=\sum_{u\ge1}\frac{z^u}{u^2(1-z^u)}
   =\sum_{m\ge1}\sigma_{-2}(m)z^m,\qquad
 \sigma_{-2}(m)=\sum_{u\mid m}u^{-2},\quad |z|<1 .
\end{equation}
\Bi{The operator $\mathcal D^r$ multiplies the coefficient of $z^m$ by $m^r$. We take $r>1/2$, $\alpha\in\R\setminus\Q$ and $N\ge1$ real, and study}%
{算子 $\mathcal D^r$ 将 $z^m$ 的系数乘以 $m^r$。设 $r>1/2$，$\alpha\in\R\setminus\Q$，$N\ge1$ 为实数。本文考察}
\begin{equation}\label{r:Y}
 \begin{split}
 Y_r(N)&=N^{1/2-r}\eeq\,\mathcal D^r L(\ee^{-1/N+2\pi\ii\alpha})\\
 &=\sqrt N\sum_{m\ge1}(m/N)^r\ee^{-m/N}\sigma_{-2}(m)\sin(2\pi m\alpha).
 \end{split}
\end{equation}
\Bi{A large continued-fraction digit gives a large signal on some scales. The harder question concerns the gaps between these scales. Does the signal come back to a bounded range, or can its absolute value stay large forever?}%
{大的连分数数字会在某些尺度上产生大值。难点在于两次大值之间的空档。函数值是否会回到有界区间，还是绝对值从此可以一直保持很大？}

\Bi{Our default grid $T=(N_k)_{k\ge1}$ is fixed before choosing the angle, starts at $N_1\ge1$ and satisfies}%
{除另有说明，网格 $T=(N_k)_{k\ge1}$ 先于角的选取而固定，$N_1\ge1$，并满足}
\begin{equation}\label{r:grid}
  1<\rho\le N_{k+1}/N_k\le R<\infty .
\end{equation}
\Bi{A return means the existence of a subsequence, with indices tending to infinity. Write $[a_0;a_1,\ldots]$ for the regular continued fraction, $p_j/q_j$ for its convergents, and $\mu(\alpha)$ for the supremum of the powers $w$ for which $|\alpha-p/q|<q^{-w}$ holds infinitely often with $(p,q)=1$, $q>0$. A prefix always means a finite admissible initial word.}%
{返回指存在下标趋于无穷的子列。以 $[a_0;a_1,\ldots]$ 表示正规连分数，$p_j/q_j$ 表示渐近分数。无理性指数 $\mu(\alpha)$ 是使 $|\alpha-p/q|<q^{-w}$ 有无穷多个既约解、$q>0$ 的幂次 $w$ 的上确界。前缀均指有限的合法初始字。}

\par\penalty-400\relax
\begin{thm}\label{r:threshold}
\Bi{The orders for which every irrational angle has a bounded return on $T$ form the set}%
{使每个无理角在 $T$ 上都有有界子列的阶数恰为}
\[
                  \{1\}\cup[11/7,\infty).
\]
\Bi{The orders for which every angle with unbounded partial quotients has a return to zero form the set}%
{使每个部分商无界的角在 $T$ 上都有趋零子列的阶数恰为}
\[
                  \{1\}\cup(11/7,\infty).
\]
\Bi{At $r=11/7$, if $\liminf_k |Y_r(N_k)|>0$, then $\log a_{j+1}=O(\sqrt{\log q_j})$ and $\mu(\alpha)=2$. For each $v>0$, within every prefix the set defined by}%
{当 $r=11/7$，若 $\liminf_k |Y_r(N_k)|>0$，则 $\log a_{j+1}=O(\sqrt{\log q_j})$ 且 $\mu(\alpha)=2$。对任意 $v>0$ 和任意前缀，满足下列三条件的角构成的集合，其 Hausdorff 维数和填充维数均为 $1/2$。}
\begin{equation}\label{r:sharp}
 \frac{\log a_{j+1}}{\sqrt{\log q_j}}\to v,\quad
 0<\liminf_k |Y_r(N_k)|<\infty,\quad
 \limsup_k |Y_r(N_k)|=\infty\Bi{}{.}
\end{equation}
\Bi{has Hausdorff and packing dimensions both equal to $1/2$.}%
{}
\end{thm}

\begin{thm}\label{r:signs}
\Bi{Let $T$ be any increasing unbounded grid with bounded successive ratios. Fix $s\in\{-1,1\}$ and put $\epsilon_j=\sg(\alpha-p_j/q_j)$. Then}%
{设 $T$ 为任一相邻比有上界的无界递增网格。预先指定 $s\in\{-1,1\}$，记 $\epsilon_j=\sg(\alpha-p_j/q_j)$。则}
\[
\begin{array}{rll}
 r>1/2 & \sup_k |Y_r(N_k)|=\infty
         &\Longleftrightarrow\ \sup_j a_{j+1}=\infty,\\
 r=1 & \sup_k sY_r(N_k)=\infty
         &\Longleftrightarrow\ \sup_{j: \epsilon_j=s} a_{j+1}=\infty,\\
 1<r\le3 & \sup_k sY_r(N_k)=\infty
         &\Longleftrightarrow\ \sup_j a_{j+1}=\infty.
\end{array}
\]
\Bi{The last equivalence holds also for $r>3$ on the dyadic grid. For $1/2<r<1$, within any prefix there are angles of irrationality exponent two with unbounded digits of both parities for which $sY_r(N)\to+\infty$ through all real $N$.}%
{在二进网格上，最后一个等价式还适用于 $r>3$。若 $1/2<r<1$，任意前缀内都有无理性指数为二、奇偶两列数字都无界的角，使 $sY_r(N)$ 在所有实尺度上趋于正无穷。}
\end{thm}

\Bi{For $1<r<11/7$ the last equivalence gives both signs unbounded on every grid \eqref{r:grid} whenever the modulus escapes. Continuity then forces zeros at intervening real radii. This explains why a grid is important in the next result.}%
{当 $1<r<11/7$ 时，最后一个等价式说明，在满足 \eqref{r:grid} 的网格上，一旦绝对值逃逸，正负两号都无界。连续性迫使函数在中间的实尺度上经过零点。由此可见下一个结论中网格的作用。}

\subsection{\Bi{Two dimensions of the escape set}{逃逸集的两种维数}}
\Bi{Assume \eqref{r:grid} and}%
{设 \eqref{r:grid} 成立，且}
\begin{equation}\label{r:par}
\begin{gathered}
 1/2<r<11/7,\quad r\ne1,\qquad
 \gamma=r-1/2,\quad a=3/2-\gamma,\quad h=a/(2\gamma),\\
 \delta=h-1/5>0,\qquad D=1-\frac{1}{2(1+\delta)}.
\end{gathered}
\end{equation}
\Bi{Define, on irrational angles,}%
{在无理角上定义}
\begin{equation}\label{r:esc}
 \Esc=\{\alpha:|Y_r(N_k)|\to\infty\},\quad
 \tau(\alpha)=\mu(\alpha)-2,\quad
 \kappa(\alpha)=\liminf_{k\to\infty}\frac{\log(1+|Y_r(N_k)|)}{\log N_k}.
\end{equation}
\Bi{Write $\Esc(\tau)$ for the slice at $\tau(\alpha)=\tau$. For $0<\tau\le5\delta$ put}%
{记 $\Esc(\tau)$ 为 $\tau(\alpha)=\tau$ 的截面。对 $0<\tau\le5\delta$，令}
\begin{equation}\label{r:lim}
 A_\tau=\frac{a\tau}{1+\tau},\qquad
 L_\tau=\frac{(5/2)A_\tau-\gamma\tau}{5+2\gamma+A_\tau+\tau}.
\end{equation}
\Bi{For $0\le\lambda\le L_\tau$ the constants needed below are}%
{对 $0\le\lambda\le L_\tau$，以下用到的常数为}
\begin{equation}\label{r:cb}
 \begin{gathered}
 c=\frac{\lambda(5/2+\gamma)}{\gamma(5/2-\lambda)},\qquad
 b=\frac{\gamma+\lambda}{2\gamma(5/2-\lambda)},\\
 P=1+h-b-c/\tau,\qquad M=\frac{1+c+b\tau}{P},\qquad
 t_0=\min\{t\ge0: ht/(1+t)=c+bt\}.
 \end{gathered}
\end{equation}

\begin{thm}\label{r:spectrum}
\Bi{All dimensions below hold in every prefix. The set $\Esc$ has Hausdorff and packing dimensions $D$, as does $\Esc(0)$, where $\kappa=0$. For $\tau>5\delta$, including infinity, $\Esc(\tau)$ is empty. For $0<\tau\le5\delta$ the largest value of $\kappa$ among all angles of exponent $2+\tau$ is $L_\tau$. Within $\Esc(\tau)$ impose either $\kappa=\lambda$ or $\kappa\ge\lambda$ with $0\le\lambda\le L_\tau$. Both resulting sets $F$ are nonempty and satisfy}%
{以下维数在每个给定前缀内均成立。$\Esc$ 的 Hausdorff 维数与填充维数均为 $D$，$\Esc(0)$ 亦然，且后者上 $\kappa=0$。若 $\tau>5\delta$，包括无穷大，则 $\Esc(\tau)$ 为空。若 $0<\tau\le5\delta$，所有无理性指数为 $2+\tau$ 的角中，$\kappa$ 的最大值为 $L_\tau$。在 $\Esc(\tau)$ 内，给定 $0\le\lambda\le L_\tau$，再分别要求 $\kappa=\lambda$ 或 $\kappa\ge\lambda$。所得两种集合 $F$ 均非空且满足}
\begin{equation}\label{r:two}
 \boxed{\displaystyle
  \dH F=\frac{2-M}{2+\tau},\qquad
  \dP F=1-\frac{1+c+b t_0}{2P}.}
\end{equation}
\Bi{For $1/2<r<1$ all claims hold as well if one fixes a sign $s$, requires $sY_r(N)\to+\infty$ through all real $N$, and takes the lower exponent through all real $N$ with $(sY_r(N))_+$ in place of the modulus.}%
{对 $1/2<r<1$，也可事先指定符号 $s$，要求 $sY_r(N)$ 沿全部实尺度趋于正无穷，同时把下增长率中的绝对值换成 $(sY_r(N))_+$，下极限取遍全部实尺度。所有结论仍成立。}
\end{thm}

\Bi{In particular at $\lambda=0$ one has $M=(1+\tau/5)/(1+\delta)$, $t_0=0$ and $\dP F=D$. This asserts actual escape even on the zero-growth slice. At the other endpoint $M=1$. At $\tau=5\delta$ the two endpoints coincide.}%
{特别地，$\lambda=0$ 时有 $M=(1+\tau/5)/(1+\delta)$，$t_0=0$，$\dP F=D$。这里即便下增长率为零，也要求绝对值实际趋于无穷。另一端有 $M=1$。当 $\tau=5\delta$ 时两端重合。}
\begin{exmp}\label{r:example}
\Bi{Take $r=5/4$ and $\mu=3$. Then $h=1/2$, $D=8/13$ and $L_1=1/42$. At zero lower growth the two dimensions are $14/39$ and $8/13$. At the fastest rate, $c=1/24$, $b=5/24$ and the two roots in \eqref{r:cb} are $1/5$ and $1$. The dimensions are $1/3$ and $17/30$. Choosing the larger root would miss the packing dimension.}%
{取 $r=5/4$，$\mu=3$。于是 $h=1/2$，$D=8/13$，$L_1=1/42$。下增长率为零时两维数分别为 $14/39$ 和 $8/13$。增长最快时，$c=1/24$，$b=5/24$，\eqref{r:cb} 中两根为 $1/5$ 与 $1$，两维数变为 $1/3$ 和 $17/30$。选较大根会算错填充维数。}
\end{exmp}

\subsection{\Bi{Related questions}{相关问题}}
\Bi{The generating function \eqref{r:L} belongs to the family considered by Dorigoni and Kleinschmidt \cite[(2.1)]{DK}. Their expansions approach rational roots of unity. Broadhurst and Dorigoni \cite{BD} also study Lambert series with character twists. Our angle stays irrational while the relevant rational approximation changes with $N$. In particular the imaginary part cancels the leading tail at order one.}%
{\eqref{r:L} 属于 Dorigoni 与 Kleinschmidt \cite[(2.1)]{DK} 研究的生成函数族。他们在单位根附近展开。Broadhurst 与 Dorigoni \cite{BD} 还讨论了带特征扭转的 Lambert 级数。这里固定无理角，与之相关的有理逼近随 $N$ 而变。在影响临界值的阶数中，一阶在取虚部后恰好消去了远端的首项。}

\Bi{Arithmetic Fourier series and their local regularity are studied, for example, by Petrykiewicz \cite{Pet2} and by Pastor \cite[Theorem 3]{Pa}. Our observable is a lower growth rate on a sequence of radii. A local exponent or a sequence of large values alone does not rule out arbitrarily late returns. We will use two consecutive large digits, separated by a controlled word, to cover the entire range of radii between their denominator scales.}%
{算术 Fourier 级数的局部正则性可参看 Petrykiewicz \cite{Pet2} 和 Pastor \cite[定理 3]{Pa}。这里考察的是沿一列半径的下增长率。局部指数或一列大值本身无法排除任意晚的返回。我们在相继的两个大数字之间插入长度受控的字，使这两个数字的贡献覆盖相应分母尺度之间的全部半径。}

\Bi{The sums of logarithms of partial quotients have their own fast Khintchine spectra \cite[Theorem 1.2]{LR}. Multiple large digits are studied in \cite{Xi}. We need the cost of the digits above a high cutoff relative to the actual denominator, with an additional constraint at every late position. There is a useful geometric comparison. Bugeaud, Kim, Lim and Rams \cite[Proposition 4.1]{BKL} characterize singularity on average by $q_j^{1/j}\to\infty$. Das, Fishman, Simmons and Urbański \cite[Theorem 3.11]{DFSU} compute dimensions for the lower proportion of time near infinity for a lattice flow. In the one-by-one case the formula has the form $1-p/2$. For related joint proportions in weighted simultaneous approximation in dimension at least two see Mirzadeh \cite{Mi}.}%
{部分商对数和本身有快速 Khintchine 谱，见 \cite[定理 1.2]{LR}。多重大数字问题见 \cite{Xi}。我们要估计高阈值以上数字的对数和相对于实际分母对数的比例，同时每个晚位置都另有约束。一个有关的几何比较是，Bugeaud、Kim、Lim 与 Rams \cite[命题 4.1]{BKL} 用 $q_j^{1/j}\to\infty$ 刻画平均奇异性。Das、Fishman、Simmons 与 Urbański \cite[定理 3.11]{DFSU} 求出了格流接近无穷远所占时间比例下极限的维数，一行一列情形具有 $1-p/2$ 的形式。加权同时逼近在至少二维时的相关联合比例可参看 Mirzadeh \cite{Mi}。}

\Bi{Here escape concerns \eqref{r:Y} itself. We prove the requisite dimension estimates directly. The term $1/5$ in \eqref{r:par} comes from the small-argument order of the sine kernel. The smaller root in \eqref{r:cb} enters because a packing bound must hold also between consecutive peaks of the approximation exponent.}%
{本文的逃逸针对 \eqref{r:Y} 本身。所需维数估计将在下文直接证明。\eqref{r:par} 中的 $1/5$ 来自正弦核的小参数阶。\eqref{r:cb} 中出现较小根，是因为填充维数上界在相邻的逼近指数峰值之间也要成立。}

\section{\Bi{A kernel on reduced fractions}{既约分数上的核}}\label{r:reduction}

\Bi{For a reduced fraction $p/q$ with positive denominator put $d=|\alpha-p/q|$, $B=1/(q^2d)$, $\epsilon=\sg(\alpha-p/q)$. Use subscripts for convergents and set $X_j=\log q_j$, $U_j=\log B_j$. We recall}%
{对分母为正的既约分数 $p/q$，记 $d=|\alpha-p/q|$，$B=1/(q^2d)$，$\epsilon=\sg(\alpha-p/q)$。对渐近分数加下标，并设 $X_j=\log q_j$，$U_j=\log B_j$。有}
\begin{equation}\label{r:cf}
 \begin{gathered}
 B_j=[a_{j+1};a_{j+2},\ldots]+q_{j-1}/q_j,\qquad
 \frac{q_{j+1}}{q_j}<B_j<2\frac{q_{j+1}}{q_j},\\
 a_{j+1}<B_j<a_{j+1}+2,\quad
 q_{j+2}\ge2q_j,\quad d_{j+2}<d_j/4,\quad
 \mu(\alpha)=2+\limsup_j U_j/X_j.
 \end{gathered}
\end{equation}
\Bi{Here $q_{-1}=0$, $q_0=1$, and the last limit uses $q_j>1$. The error identity follows by substituting the complete quotient in the convergent formula. The recurrence for $|q_j\alpha-p_j|$ gives a drop by a factor greater than two in two steps. Legendre's criterion \cite{BJ} gives $B\le2$ off the convergents, so only convergents matter for exponents above two.}%
{其中 $q_{-1}=0$，$q_0=1$，末式只看 $q_j>1$ 的尾部。代入完全商即得误差公式。由 $|q_j\alpha-p_j|$ 的递推可知，隔两步该误差降至一半以下。Legendre 判据 \cite{BJ} 给出非渐近分数的 $B\le2$，故超过二的逼近指数仅由渐近分数决定。}

\Bi{For the next sections allow all $r>1/2$, and extend the definitions of $\gamma,a$ by}%
{下面几节允许所有 $r>1/2$，把 $\gamma,a$ 的定义扩为}
\[
 \gamma=\begin{cases}3/2&r=1,\\\min(3/2,r-1/2)&r\ne1,\end{cases}
 \qquad a=3/2-\gamma.
\]
\begin{lem}\label{r:kernel}
\Bi{Put}{令}
\begin{equation}\label{r:kernelh}
 H_r(t)=\Gamma(1+r)t^{3/2}(1-2\pi\ii t)^{-1-r},\quad
 h_r(t)=\frac{\Gamma(1+r)t^{3/2}\sin((1+r)\arctan(2\pi t))}
                  {(1+4\pi^2t^2)^{(1+r)/2}} .
\end{equation}
\Bi{For every real $N\ge1$ there is an absolutely convergent expansion}%
{对每个实数 $N\ge1$，有绝对收敛展开}
\begin{equation}\label{r:decomp}
 \frac{Y_r(N)}{\zeta(3)}
 =\sum_{p/q}\epsilon B^{3/2}h_r(Nd)
 =\sum_{i\ge0}T_i(N)+E_N,\qquad
 T_i(N)=\epsilon_i B_i^{3/2}h_r(Nd_i).
\end{equation}
\Bi{The first sum runs over all reduced fractions. The remaining nonconvergents give $E_N=O_r(1)$. If $x=N/q_j^2\ge1$ and $Nd_j\le1$, then}%
{第一和遍历全部既约分数。非渐近分数部分 $E_N=O_r(1)$。若 $x=N/q_j^2\ge1$ 且 $Nd_j\le1$，则}
\begin{equation}\label{r:edecay}
                       E_N=O_r(x^{-\min(1/2,\gamma)}).
\end{equation}
\end{lem}

\begin{prf}
\Bi{Set $W(u)=u^r\ee^{-u}$ for $u>0$ and zero otherwise. Periodize $W(u/N)\ee^{2\pi\ii\alpha u}$ with period $l\in\N$, $l\ge1$. The periodization is continuous by locally uniform convergence. Its coefficient at $v\in\Z$ is}%
{取 $W(u)=u^r\ee^{-u}$ 于 $u>0$，其余为零。以正整数 $l$ 为周期，对 $W(u/N)\ee^{2\pi\ii\alpha u}$ 作周期化。局部一致收敛保证其连续。第 $v\in\Z$ 个系数为}
\[
 \frac Nl\Gamma(1+r)(1-2\pi\ii N(\alpha-v/l))^{-1-r}.
\]
\Bi{For fixed $l$ the Fourier series is absolutely convergent. Evaluate at zero, multiply by $\sqrt N/l^2$ and sum in $l$. Grouping multiples of $p/q=v/l$ gives the factor $\zeta(3)N^{3/2}/q^3$. Since $N^{3/2}/q^3=B^{3/2}(Nd)^{3/2}$, taking imaginary parts yields \eqref{r:decomp} once we justify the grouping.}%
{固定 $l$ 后 Fourier 级数绝对收敛。在零处取值，乘以 $\sqrt N/l^2$ 再对 $l$ 求和。按既约值 $p/q=v/l$ 合并倍数，得到因子 $\zeta(3)N^{3/2}/q^3$。由 $N^{3/2}/q^3=B^{3/2}(Nd)^{3/2}$，只要能正当重排，取虚部就得到 \eqref{r:decomp}。}

\Bi{Use the complex bound $|H_r(t)|\ll_r\min(t^{3/2},t^{1/2-r})$. The convergent terms cost $O_r(N^{3/2}\sum q_i^{-3})$. In a band $D'\le d<2D'$ the nonconvergents have $q\sqrt{D'}>1/2$. Group them by $2^{l-1}\le q\sqrt{D'}<2^l$, $l\ge0$. Spacing at least $D'4^{-l}$ on two intervals of length $D'$ gives $O(4^l)$ fractions per group, each with $B^{3/2}=O(2^{-3l})$. The sum of these weights is bounded per band. Summing the complex bound over $ND'=2^m$, $m\in\Z$, proves absolute convergence and the first estimate on $E_N$.}%
{用复值核的上界 $|H_r(t)|\ll_r\min(t^{3/2},t^{1/2-r})$。渐近部分绝对和为 $O_r(N^{3/2}\sum q_i^{-3})$。在带 $D'\le d<2D'$ 中，非渐近分数满足 $q\sqrt{D'}>1/2$。按 $2^{l-1}\le q\sqrt{D'}<2^l$ 分组，$l\ge0$。两个长度为 $D'$ 的区间中，相异分数的间隔至少为 $D'4^{-l}$，故每组至多有 $O(4^l)$ 个分数，每个的 $B^{3/2}=O(2^{-3l})$。每带的总权有界。对 $ND'=2^m$，$m\in\Z$，将复值核的上界求和，即得绝对收敛和 $E_N$ 的一致界。}

\Bi{For the imaginary part we have}%
{虚部满足}
\begin{equation}\label{r:hbound}
              |h_r(t)|\ll_r\min(t^{5/2},t^{-\gamma}).
\end{equation}
\Bi{At order one use $\sin(2\arctan u)=2u/(1+u^2)$. When $Nd_j\le1$, spacing from $p_j/q_j$ forces $(q q_j)^{-1}\le 2D'+1/N$. Thus for $u=ND'$ we have $q\sqrt{D'}\ge\sqrt{xu}/(2u+1)$. The geometric sum in $l$ now bounds the band weight by}%
{在一阶用 $\sin(2\arctan u)=2u/(1+u^2)$。若 $Nd_j\le1$，与 $p_j/q_j$ 的间距给出 $(q q_j)^{-1}\le 2D'+1/N$。写 $u=ND'$ 即有 $q\sqrt{D'}\ge\sqrt{xu}/(2u+1)$。对 $l$ 求几何和得到带内总权上界}
\[
             O\!\left(\min\left(1,\frac{2u+1}{\sqrt{xu}}\right)\right).
\]
\Bi{Multiply by \eqref{r:hbound} and sum over dyadic $u$ below one, from one to $x$, and above $x$. The outer sums are $O_r(x^{-1/2})$ and $O_r(x^{-\gamma})$. For the middle sum we use}%
{乘以 \eqref{r:hbound}，把二幂 $u$ 分成小于一、一到 $x$ 及大于 $x$ 三段求和。首尾两段分别为 $O_r(x^{-1/2})$ 与 $O_r(x^{-\gamma})$。对中段用}
\[
 x^{-1/2}\sum_{0\le m\le\log_2 x} 2^{m(1/2-\gamma)}
              \ll_r x^{-\min(1/2,\gamma)}.
\]
\Bi{This holds because $\gamma\ne1/2$, and proves \eqref{r:edecay}.}%
{此处用到了 $\gamma\ne1/2$。这就证明了 \eqref{r:edecay}。}
\end{prf}

\begin{lem}\label{r:tails}
\Bi{For $x=N/q_j^2$ we have, with constants depending only on $r$,}%
{对 $x=N/q_j^2$，有以下常数只依赖 $r$ 的估计}
\begin{equation}\label{r:three}
\begin{aligned}
 \sum_{i<j}|T_i|&\ll x^{-\gamma}
 \sum_{i<j}\exp\{aU_i-2\gamma(X_j-X_{i+1})\}
 \ll x^{-\gamma}\ee^{aM_j},\\
 |T_j|&\ll x^{5/2}\ee^{-U_j},\qquad
 \sum_{i>j}|T_i|\ll x^{3/2}\ee^{-3U_j},
 \qquad M_j=\max\big(\{\log2\}\cup\{U_i:i<j\}\big).
\end{aligned}
\end{equation}
\end{lem}
\begin{prf}
\Bi{For $i<j$ use $Nd_i\ge xB_i(q_j/q_{i+1})^2/4$ and the tail in \eqref{r:hbound}. For $i=j$ use the other bound at $x/B_j$. For $i>j$ sum $O_r(N^{3/2}/q_i^3)$. Both sums use $q_{i+2}\ge2q_i$. More generally any subcollection with bounded $B_i$ contributes a uniformly bounded absolute sum, by $d_{i+2}<d_i/4$ and the two ends of \eqref{r:hbound}.}%
{对 $i<j$ 用 $Nd_i\ge xB_i(q_j/q_{i+1})^2/4$ 及 \eqref{r:hbound} 的远端界。对 $i=j$ 在 $x/B_j$ 处用另一端界。对 $i>j$ 求和 $O_r(N^{3/2}/q_i^3)$。两侧都用 $q_{i+2}\ge2q_i$。更一般地，任意一批 $B_i$ 有界的项，其绝对值之和一致有界。这由 $d_{i+2}<d_i/4$ 及 \eqref{r:hbound} 的两端界得到。}
\end{prf}

\section{\Bi{Signs and returns}{符号与返回}}

\begin{prf}[\Bi{Proof of Theorem~\ref{r:signs}}{定理~\ref{r:signs} 的证明}]
\Bi{If the digits are bounded, Lemmas~\ref{r:kernel} and \ref{r:tails} give a uniform bound. Otherwise take strict records $U_j>M_j$ tending to infinity. Choose a closed interval $[u,v]\subset(0,\infty)$ on which $h_r$ does not vanish. If $v/u$ exceeds the upper ratio of the grid, some sample has $Nd_j\in[u,v]$ for all large $j$. At that sample $x\asymp B_j$ and}%
{数字有界时，由引理~\ref{r:kernel} 与 \ref{r:tails} 得一致界。否则取趋于无穷的严格纪录 $U_j>M_j$。在 $(0,\infty)$ 内选取闭区间 $[u,v]$，使 $h_r$ 在其中不为零。若 $v/u$ 超过网格相邻比的上界，则对所有充分大的 $j$，都有样本满足 $Nd_j\in[u,v]$。此时 $x\asymp B_j$，且}
\[
 |T_j|\asymp B_j^{3/2},\qquad
 \sum_{i<j}|T_i|\ll B_j^{3/2-2\gamma},\qquad
 \sum_{i>j}|T_i|\ll B_j^{-3/2}.
\]
\Bi{Near zero a positive interval can have arbitrarily large ratio. For $1<r\le3$ the same is true for a negative interval near infinity. For $r>3$ the first negative interval has endpoint ratio $\tan(2w)/\tan w>2$ with $w=\pi/(1+r)<\pi/4$. In each two-sign case use the interval giving $\epsilon_j h_r$ the desired sign. This proves the assertions about the modulus and about orders above one.}%
{零附近可以取端点比任意大的正号区间。当 $1<r\le3$ 时，无穷远附近同样有这样的负号区间。当 $r>3$ 时，记 $w=\pi/(1+r)<\pi/4$，首个负号区间的端点比为 $\tan(2w)/\tan w>2$。在有两种符号的情形，选择使 $\epsilon_j h_r$ 取指定符号的区间。绝对值和高于一阶的结论得证。}

\Bi{At $r=1$ we have $a=0$ and $h_1>0$. The estimate for the earlier terms applies with no record condition, so any unbounded subsequence on the specified side works. If the digits on that side are bounded, omit the terms of the opposite sign for an upper bound on $sY_1$ and apply Lemma~\ref{r:tails}.}%
{在 $r=1$ 时，$a=0$ 且 $h_1>0$。早项估计无需纪录条件，故指定侧的任一无界子列都足够。若该侧数字有界，求 $sY_1$ 上界时可丢弃异号项，再用引理~\ref{r:tails}。}

\Bi{For $1/2<r<1$ the kernel is positive and comparable to $\min(t^{5/2},t^{-\gamma})$. After extending the prefix by at most one digit, arrange the remaining terms in consecutive pairs $(i,i+1)$ with $\epsilon_i=s$. In pair $l$ take $a_{i+1}=\lceil l^p\rceil$, $a_{i+2}=l$. Since $d_i/d_{i+1}\asymp B_iB_{i+1}$ and $h_r(t)/h_r(At)\ll A^\gamma$ for $A\ge1$, uniformly in $N$ we have}%
{若 $1/2<r<1$，核为正，且与 $\min(t^{5/2},t^{-\gamma})$ 同阶。把前缀至多延长一位，将余下的项顺次配成 $(i,i+1)$ 对，使 $\epsilon_i=s$。第 $l$ 对取 $a_{i+1}=\lceil l^p\rceil$，$a_{i+2}=l$。由 $d_i/d_{i+1}\asymp B_i B_{i+1}$ 及 $A\ge1$ 时 $h_r(t)/h_r(At)\ll A^\gamma$，一致地有}
\[
 \frac{|T_{i+1}|}{|T_i|}\ll l^{3/2+\gamma-p(3/2-\gamma)}.
\]
\Bi{Moreover for $q_{i+1}^2\le N\le q_{i+3}^2$, we have $l^p\ll Nd_i\ll l^{3p+2}$ and $|T_i|\gg l^{p(3/2-3\gamma)-2\gamma}$. Choose $p$ large so that the ratio tends to zero and this lower bound tends to infinity. This is possible since $\gamma<1/2$. All late pairs contribute with the desired sign, one such pair covers the given scale, and the finite initial segment and $E_N$ are bounded. Logarithms of the digits grow only as $O(\log l)$, giving $\mu=2$ by \eqref{r:cf}.}%
{再对 $q_{i+1}^2\le N\le q_{i+3}^2$，有 $l^p\ll Nd_i\ll l^{3p+2}$ 和 $|T_i|\gg l^{p(3/2-3\gamma)-2\gamma}$。因 $\gamma<1/2$，可以选取足够大的 $p$，使前一比值趋于零而此下界趋于无穷。所有晚对都有指定符号，每个大尺度都由其中一对覆盖，有限初段与 $E_N$ 有界。数字的对数仅为 $O(\log l)$，故由 \eqref{r:cf} 得 $\mu=2$。}
\end{prf}

\subsection{\Bi{Sampling before the main peak}{在主峰之前采样}}
\Bi{A prescribed large $x$ can always be sampled to within a factor $R$ from above. At a strict record take $x\asymp B_j^{2/5}$. The three bounds in \eqref{r:three}, in order, are}%
{对给定的大 $x$，总能在其上方 $R$ 倍范围内采样。在严格纪录处取 $x\asymp B_j^{2/5}$。\eqref{r:three} 中三个上界依次为}
\[
             O_r(B_j^{3/2-7\gamma/5}),\qquad O_{r,R}(1),
             \qquad O_{r,R}(B_j^{-12/5}).
\]
\Bi{Thus $\gamma\ge15/14$ gives bounded returns, the bounded-digit case being immediate. For $\gamma>15/14$ replace $2/5$ by any number strictly between $a/\gamma$ and $2/5$. Now all three bounds tend to zero on unbounded records, as does \eqref{r:edecay} since $Nd_j=x/B_j\to0$. The exceptional order one belongs to this strict range.}%
{因此 $\gamma\ge15/14$ 时存在有界返回，数字有界的情形是直接的。若 $\gamma>15/14$，将 $2/5$ 换成严格介于 $a/\gamma$ 与 $2/5$ 之间的任一数。这时三个上界在无界纪录上都趋于零，而 $Nd_j=x/B_j\to0$，故 \eqref{r:edecay} 也趋于零。特殊的一阶属于这一严格范围。}

\Bi{At $r=11/7$ suppose $U_j-M_j$ is unbounded above. Along a subsequence on which it tends to infinity take $\log x=(U_j+M_j)/5+O_R(1)$. The first two bounds now have logarithms at most}%
{在 $r=11/7$，设 $U_j-M_j$ 无上界。沿它趋于无穷的子列取 $\log x=(U_j+M_j)/5+O_R(1)$。前两个上界的对数分别至多为}
\[
       -\tfrac{3}{14}(U_j-M_j)+O_R(1),\qquad
       -\tfrac12(U_j-M_j)+O_R(1).
\]
\Bi{The other terms tend to zero as well. Consequently a positive lower limit in modulus gives $U_j\le M_j+C$ for all $j$, for some $C\ge0$. A record raises $(M_j-\log2)^2$ by at most $2C(U_j-\log2)\le2C(X_{j+1}-X_j)$, and at all other steps the square is unchanged. Summing from $X_0=0$ gives}%
{其余项也趋于零。所以绝对值下极限为正时，存在 $C\ge0$，使所有 $j$ 都有 $U_j\le M_j+C$。一次纪录使 $(M_j-\log2)^2$ 增加至多 $2C(U_j-\log2)\le2C(X_{j+1}-X_j)$，其余步该平方不变。从 $X_0=0$ 求和得到}
\begin{equation}\label{r:square}
               U_j\le\log2+C+\sqrt{2CX_j}.
\end{equation}
\Bi{In particular the exponent is two. We next show that this scale is attained.}%
{特别地，无理性指数只能为二。下面说明这一量级可以达到。}

\subsection{\Bi{Avoiding the zero of the kernel}{避开核的零点}}
\begin{lem}\label{r:avoid}
\Bi{Suppose $1<r\le11/7$. There are constants $\xi>0$ and $A_0$ such that for every $A\ge A_0$ and every prefix ending at $q_j$, at least $A/2$ integers in $[A,2A]$ can be used as $a_{j+1}$ so that, for every continuation and every $k$,}%
{设 $1<r\le11/7$。存在常数 $\xi>0$ 与 $A_0$，使对任意 $A\ge A_0$ 及终止于 $q_j$ 的任一前缀，$[A,2A]$ 中至少有 $A/2$ 个整数可选作 $a_{j+1}$，使任意延续和所有 $k$ 均满足}
\begin{equation}\label{r:avoidance}
 \left|\log\frac{N_k d_j}{z_0}\right|\ge\xi,
 \qquad z_0=\frac{\tan(\pi/(1+r))}{2\pi}.
\end{equation}
\end{lem}
\begin{prf}
\Bi{The only positive zero is $z_0$. For small $\xi$ and large $A$, a violation requires $w=N_k/(z_0q_j^2)\in[A/2,4A]$ by \eqref{r:cf}. At most $1+\log8/\log\rho$ samples qualify. For each, exclude all integers in $(w\ee^{-\xi}-2,w\ee^\xi)$. The count excluded is $O_\rho(1+\xi A)$. First fix $\xi$ sufficiently small, then $A_0$ sufficiently large.}%
{唯一的正零点为 $z_0$。由 \eqref{r:cf}，当 $\xi$ 小且 $A$ 大时，违例必有 $w=N_k/(z_0q_j^2)\in[A/2,4A]$。至多 $1+\log8/\log\rho$ 个样本符合。对每个这样的样本，剔除 $(w\ee^{-\xi}-2,w\ee^\xi)$ 内的全部整数。总剔除数为 $O_\rho(1+\xi A)$。先固定充分小的 $\xi$，再取充分大的 $A_0$ 即可。}
\end{prf}

\Bi{Away from this interval in log scale, $|h_r(t)|\asymp_{r,\xi}\min(t^{5/2},t^{-\gamma})$. Its sign is positive on the left and negative on the right. This is the only place where the grid needs a lower ratio. A uniformly bounded number of samples in $[u,8u]$ for all large $u$ would suffice.}%
{避开这个对数区间后，$|h_r(t)|\asymp_{r,\xi}\min(t^{5/2},t^{-\gamma})$，左正右负。只有避根时需要网格的相邻比下界。若所有充分大的 $u$ 均有 $[u,8u]$ 内的样本数一致有界，也已足够。}

\subsection{\Bi{Sharpness at the threshold}{临界量级的最优性}}
\Bi{Fix $r=11/7$ and $v>0$. After any prescribed prefix and a finite extension, use Lemma~\ref{r:avoid} at every step with $A=A_j=\exp(v^2j/2)$. Then}%
{固定 $r=11/7$ 和 $v>0$。在给定前缀及有限延长之后，每步取 $A=A_j=\exp(v^2j/2)$，应用引理~\ref{r:avoid}。则}
\[
 U_j=v^2j/2+O(1),\qquad X_j=v^2j^2/4+O_v(j).
\]
\Bi{Take a grid point with $q_j^2\le N<q_{j+1}^2$. Here $1\le x\ll A_j^2$ and $Nd_{j-1}\asymp_v x A_j$. Since the previous digit and the current one have comparable sizes,}%
{取网格点 $q_j^2\le N<q_{j+1}^2$。此时 $1\le x\ll A_j^2$，$Nd_{j-1}\asymp_v x A_j$。前一数字与当前数字的大小可比，故}
\begin{equation}\label{r:near}
 \begin{gathered}
 |T_{j-1}|\asymp_v A_j^a x^{-\gamma},\qquad
 \sum_{i<j-1}|T_i|\ll_v A_j^{a-2\gamma}x^{-\gamma},\\
 \sum_{i>j}|T_i|\ll x^{3/2}A_j^{-3},\qquad
 a=3/7,\quad\gamma=15/14 .
 \end{gathered}
\end{equation}
\Bi{For the earlier sum apply \eqref{r:three} at $j-1$ with $N/q_{j-1}^2\asymp_v x A_j^2$. To the right of the excluded interval the current term has size comparable to $A_j^{3/2+\gamma}x^{-\gamma}\gg A_j^a$. It dominates the entire remainder. To the left, $T_j$ has magnitude comparable to $x^{5/2}/A_j$ and the same sign as $T_{j-1}$ by alternation of $\epsilon_j$. The larger of their sizes is bounded below by a positive constant, since the two expressions meet at $x=A_j^{2/5}$.}%
{早项和由 \eqref{r:three} 在 $j-1$ 处给出，其中 $N/q_{j-1}^2\asymp_v x A_j^2$。在禁区右侧，当前项大小与 $A_j^{3/2+\gamma}x^{-\gamma}\gg A_j^a$ 同阶，压过全部余项。禁区左侧，$T_j$ 的大小与 $x^{5/2}/A_j$ 同阶，且由 $\epsilon_j$ 交替知它与 $T_{j-1}$ 同号。两个量在 $x=A_j^{2/5}$ 相交，故其中较大的一个有正常数下界。}

\Bi{Suppose the sampled sum tends to zero along a subsequence. Then \eqref{r:near} and $E_N=O(1)$ force the left side and $x\asymp_v A_j^{2/5}$. On these scales the sums in \eqref{r:near} excluding the two leading terms tend to zero. So does $E_N$, by \eqref{r:edecay}. This contradicts the lower bound for the two terms of equal sign. A bounded return was already proved, and Theorem~\ref{r:signs} gives unbounded peaks. Hence \eqref{r:sharp} holds. For the two dimension bounds we will use Lemmas~\ref{r:count} and \ref{r:mass} below. The counterexamples to universal bounded return at the remaining orders follow from Theorem~\ref{r:spectrum}.}%
{假设采样和沿某子列趋于零，由 \eqref{r:near} 和 $E_N=O(1)$ 可知必须在左侧且 $x\asymp_v A_j^{2/5}$。在这些尺度上，\eqref{r:near} 中除两个主项以外的和都趋于零，\eqref{r:edecay} 给出 $E_N$ 也趋于零。这与两个同号主项的绝对值之和有正常数下界矛盾。前面已证有界返回，而定理~\ref{r:signs} 保证峰值无界。由此得到 \eqref{r:sharp}。两种维数的界将在下文用引理~\ref{r:count} 和 \ref{r:mass} 证明。其余阶数对普遍有界返回的反例将由定理~\ref{r:spectrum} 给出。}

\section{\Bi{Necessary costs of large digits}{大数字的必要代价}}\label{r:upper}

\Bi{From now on we assume \eqref{r:par}. The two exponents in \eqref{r:esc} call for two different estimates. First, a very large next digit makes the current contribution small on a long initial interval. An earlier digit has to compensate there. Second, a lower bound for the growth rate moves the sample further into that interval. For a fixed large cutoff $H$, put}%
{下文均设 \eqref{r:par} 成立。\eqref{r:esc} 中两个指数需要两种估计。首先，很大的下一数字使当前贡献在很长的初始区间内偏小，需要某个早期数字来补偿。其次，若再给定增长率下界，用来检验补偿的样本位置要向右移动。对固定的大阈值 $H$，记}
\[
                    S_j=\sum_{\substack{i<j\\ U_i>H}}U_i .
\]
\Bi{By \eqref{r:cf}, $S_j\le(1-\log(2)/H)^{-1} X_j$ for $H>\log 2$.}%
{由 \eqref{r:cf}，当 $H>\log 2$ 时 $S_j\le(1-\log(2)/H)^{-1} X_j$。}

\subsection{\Bi{Restrictions on the exponents}{指数的可行范围}}
\Bi{Suppose $\alpha\in\Esc$, and let $\beta>h$. For every sufficiently large $j$ there is an $i<j$ with}%
{若 $\alpha\in\Esc$，取 $\beta>h$。对每个充分大的 $j$，必有 $i<j$ 满足}
\begin{equation}\label{r:zerochain}
        U_i>H,\qquad X_{i+1}+\beta U_i>X_j+U_j/5.
\end{equation}
\Bi{Indeed sample at $\log x=2U_j/5+O_R(1)$. The current, future and nonconvergent contributions are bounded. In the first sum of \eqref{r:three}, digits with $U_i\le H$ give a bounded sum. If \eqref{r:zerochain} fails for all other digits, each of their terms is bounded by a constant times}%
{事实上，在 $\log x=2U_j/5+O_R(1)$ 处采样。当前项、未来项和非渐近部分有界。\eqref{r:three} 的首个和中，$U_i\le H$ 的各项总和有界。若其余数字均不满足 \eqref{r:zerochain}，则其每项至多为常数乘以}
\[
       \exp\big\{-(2\gamma-a/\beta)(X_j-X_{i+1}+U_j/5)\big\}.
\]
\Bi{These also have bounded sum by \eqref{r:cf}, contradicting escape. Iterating \eqref{r:zerochain} towards smaller indices and charging each chosen digit once gives}%
{由 \eqref{r:cf} 知这部分总和也有界，与逃逸矛盾。沿 \eqref{r:zerochain} 向小下标迭代，每个被选数字只计一次，得到}
\begin{equation}\label{r:zerocost}
              X_j+U_j/5\le (1+\beta-1/5)S_j+C.
\end{equation}
\Bi{In detail, the step uses $X_{i+1}\le X_i+U_i$ and $S_j\ge S_i+U_i$, with $C$ chosen for the finite initial range. Divide by $X_j$ and let $j\to\infty$, $H\to\infty$, $\beta\downarrow h$ in this order. Thus $\tau\le5\delta$.}%
{具体地，每一步用 $X_{i+1}\le X_i+U_i$ 及 $S_j\ge S_i+U_i$，常数 $C$ 取到能覆盖有限初段即可。除以 $X_j$，依次令 $j\to\infty$，$H\to\infty$，$\beta\downarrow h$，得到 $\tau\le5\delta$。}

\Bi{For any angle with finite $\tau$, and for every $\eta>0$, all $i<j$ satisfy}%
{对任意 $\tau$ 有限的角，每给 $\eta>0$，所有 $i<j$ 都满足}
\[
 U_i\le\min\big((\tau+\eta)X_i+C_\eta,\ X_j-X_i+\log 2\big).
\]
\Bi{Consequently $M_j\le(\tau/(1+\tau)+o(1))X_j$. At $\tau=0$ sampling with $x\asymp1$ gives $\kappa=0$. For $0<\tau\le5\delta$, take a subsequence with $U_j/X_j\to\tau$ and sample at}%
{故 $M_j\le(\tau/(1+\tau)+o(1))X_j$。当 $\tau=0$ 时，在 $x\asymp1$ 处采样得到 $\kappa=0$。若 $0<\tau\le5\delta$，取 $U_j/X_j\to\tau$ 的子列，采样于}
\begin{equation}\label{r:z}
      \log x=z_\tau X_j+O_R(1),\qquad
      z_t=\frac{at/(1+t)+t}{5/2+\gamma}\quad(t>0).
\end{equation}
\Bi{Here $0<z_\tau<\tau$. The earlier and current terms in \eqref{r:three} have upper exponential rates per $X_j$ at most $A_\tau-\gamma z_\tau=(5/2)z_\tau-\tau\ge0$, and the following terms are bounded. Dividing by $2+z_\tau$ gives $\kappa\le L_\tau$ without having assumed escape in this estimate.}%
{这里 $0<z_\tau<\tau$。\eqref{r:three} 中过去项和当前项相对于 $X_j$ 的对数增长率上界均为 $A_\tau-\gamma z_\tau=(5/2)z_\tau-\tau\ge0$，后续项有界。再除以 $2+z_\tau$ 得 $\kappa\le L_\tau$，这一步不要求逃逸。}

\Bi{We record some algebra. Since $z_\tau>0$ and $A_\tau<3/2$, we have $L_\tau<3/4$. Substitution gives}%
{先记录几条代数关系。由 $z_\tau>0$ 和 $A_\tau<3/2$ 知 $L_\tau<3/4$。代入得}
\begin{equation}\label{r:rootineq}
 \lambda\le L_\tau \quad\Longleftrightarrow\quad
 c+b\tau\le\frac{h\tau}{1+\tau}
 \quad\Longleftrightarrow\quad P\ge 1+c+b\tau
 \qquad(0\le\lambda<3/4).
\end{equation}
\Bi{Thus $0<M\le1$, and $ht/(1+t)\ge c+bt$ throughout $[t_0,\tau]$ by concavity. The smaller root $t_0$ varies continuously even up to a double root, by the quadratic formula.}%
{因此 $0<M\le1$。由凹性，$[t_0,\tau]$ 上均有 $ht/(1+t)\ge c+bt$。由二次方程求根公式，较小根 $t_0$ 直到重根处都连续。}

\subsection{\Bi{A predecessor before any given position}{给定位置之前的前驱}}\label{r:pred}
\Bi{Now suppose $0<\tau\le5\delta$ and $\kappa\ge\lambda>0$. Take $0<\lambda'<\lambda$ and $\tau'>\tau$ sufficiently close, and let $c',b',P',t'_0$ be the corresponding constants. Only $P'$ here uses $\tau'$ directly. Take the sample with}%
{现在设 $0<\tau\le5\delta$，$\kappa\ge\lambda>0$。取充分接近的 $0<\lambda'<\lambda$ 和 $\tau'>\tau$，相应常数记为 $c',b',P',t'_0$。在这里仅 $P'$ 的表达式直接用到 $\tau'$。取样本满足}
\begin{equation}\label{r:growtest}
 \log x=Z+O_R(1),\qquad Z=\frac{U_j+2\lambda' X_j}{5/2-\lambda'}.
\end{equation}
\Bi{The logarithmic bound for $|T_j|$ is $(5/2)Z-U_j+O(1)=\lambda'(2X_j+Z)+O(1)$. For the following terms subtract $Z+2U_j$ from this bound, allowing a bounded change. There are $O(1+X_j)$ earlier terms. If none contributed more than a constant times $\exp(\lambda'(2X_j+Z))$, this would contradict the eventual lower bound for any intermediate exponent between $\lambda'$ and $\lambda$. Inserting the individual upper bounds from \eqref{r:three} gives, for each sufficiently late $j$, an $i<j$ with}%
{当前项的对数上界为 $(5/2)Z-U_j+O(1)=\lambda'(2X_j+Z)+O(1)$。未来项之和的上界在此基础上再减 $Z+2U_j$，允许有界误差。早项共有 $O(1+X_j)$ 个。若每项都不超过常数乘以 $\exp(\lambda'(2X_j+Z))$，就与介于 $\lambda'$ 和 $\lambda$ 间任一指数给出的最终下界矛盾。代入 \eqref{r:three} 中的逐项上界可知，每个充分晚的 $j$ 都有 $i<j$ 使}
\begin{equation}\label{r:predineq}
             X_{i+1}+hU_i>(1+c')X_j+b'U_j .
\end{equation}
\Bi{In particular $hU_i>c'X_j$, so these predecessors tend to infinity and we can require $U_i>H$ and $U_i\le\tau' X_i$. With $C$ covering the finite initial range, strong induction gives}%
{特别地，$hU_i>c'X_j$，故这些前驱的下标趋于无穷，可要求 $U_i>H$ 且 $U_i\le\tau' X_i$。取 $C$ 覆盖有限初段，强归纳给出}
\begin{equation}\label{r:cost}
 \begin{aligned}
 P'S_j+C&\ge(1+c')X_i+(b'+P')U_i\\
         &\ge X_i+(1+h)U_i\ge X_{i+1}+hU_i
            >(1+c')X_j+b'U_j .
 \end{aligned}
\end{equation}
\Bi{The second step uses $c'X_i\ge(c'/\tau')U_i$. In particular, along any sequence with $U_j/X_j\to\tau$ we have $\liminf S_j/X_j\ge M$ by passage to the limit in the parameters.}%
{第二步用到 $c'X_i\ge(c'/\tau')U_i$。特别地，沿 $U_j/X_j\to\tau$ 的任意一列下标，对参数取极限得 $\liminf S_j/X_j\ge M$。}

\Bi{For packing dimension we need a uniform conclusion over all late positions. Choose $0<\theta<t'_0$ and let $k\ge j$ be the first index with $U_k\ge\theta X_k$. It exists because $t'_0\le\tau$, by \eqref{r:rootineq} at $(\lambda',\tau)$. For a predecessor $i$ of $k$,}%
{填充维数需要对所有晚位置都有效的结论。取 $0<\theta<t'_0$，令 $k\ge j$ 为第一个满足 $U_k\ge\theta X_k$ 的下标。它存在，因为在 $(\lambda',\tau)$ 用 \eqref{r:rootineq} 得 $t'_0\le\tau$。对 $k$ 的一个前驱 $i$，有}
\[
                  hU_i>(c'+b'\theta)X_k.
\]
\Bi{If $U_i<\theta X_i$, then $(1+\theta)U_i<\theta(X_i+U_i)\le\theta(X_k+\log2)$. This contradicts $h\theta<(c'+b'\theta)(1+\theta)$ for large $j$. Hence $U_i\ge\theta X_i$, so minimality of $k$ forces $i<j$. We can therefore charge this digit to $S_j$ itself. The first two steps of \eqref{r:cost} give}%
{若 $U_i<\theta X_i$，则 $(1+\theta)U_i<\theta(X_i+U_i)\le\theta(X_k+\log2)$。当 $j$ 足够大时，这与 $h\theta<(c'+b'\theta)(1+\theta)$ 矛盾。因此 $U_i\ge\theta X_i$，由 $k$ 的最小性必有 $i<j$。所以这个数字已经可以计入 $S_j$。按 \eqref{r:cost} 的前两步得}
\[
 P'S_j+C\ge X_{i+1}+hU_i>(1+c'+b'\theta)X_k
                           \ge(1+c'+b'\theta)X_j .
\]
\Bi{Let $\theta\uparrow t'_0$, then $\lambda'\uparrow\lambda$ and $\tau'\downarrow\tau$. We obtain}%
{依次令 $\theta\uparrow t'_0$，再令 $\lambda'\uparrow\lambda$ 与 $\tau'\downarrow\tau$，得到}
\begin{equation}\label{r:all}
           \liminf_{j\to\infty} S_j/X_j\ \ge\ (1+c+b t_0)/P .
\end{equation}
\Bi{For $\lambda=0$ and actual escape, both cost bounds follow directly from \eqref{r:zerocost} by letting $\beta\downarrow h$. In particular \emph{every} escaping angle satisfies $\liminf S_j/X_j\ge1/(1+\delta)$, including $\tau=0$.}%
{若 $\lambda=0$ 且确实逃逸，直接在 \eqref{r:zerocost} 中令 $\beta\downarrow h$ 就得到两个代价界。特别地，所有逃逸角都满足 $\liminf S_j/X_j\ge1/(1+\delta)$，也包括 $\tau=0$。}

\subsection{\Bi{Counting at the actual denominator}{按实际分母计数}}
\Bi{Fix the integer part. Cylinder length gives a probability on digit words. For an integer cutoff $K\ge1$ define}%
{固定整数部分，柱长给出数字字上的概率。对整数阈值 $K\ge1$ 定义}
\[
                    W_j(K)=\sum_{\substack{1\le n\le j\\a_n>K}}\log a_n .
\]
\begin{lem}\label{r:count}
\Bi{For $Q\ge2$, $0<d\le1$, $0<w<1$, the number of prefixes, over all lengths $j$, with $Q\le q_j<2Q$ and $W_j(K)\ge d\log q_j$ is at most}%
{给定 $Q\ge2$，$0<d\le1$，$0<w<1$。遍历全部长度 $j$，满足 $Q\le q_j<2Q$ 及 $W_j(K)\ge d\log q_j$ 的前缀数至多为}
\begin{equation}\label{r:number}
          C_w(1+\log Q)\,Q^{2-wd+\eta_K},\qquad
                  \eta_K=C_w K^{w-1}.
\end{equation}
\Bi{On any set on which this cost condition holds eventually, the packing dimension is at most $1-wd/2+\eta_K/2$. In particular $\{a_n\to\infty\}$ has packing dimension at most $1/2$.}%
{在任意最终满足这个代价条件的集合上，填充维数不超过 $1-wd/2+\eta_K/2$。特别地，$\{a_n\to\infty\}$ 的填充维数至多为 $1/2$。}
\end{lem}
\begin{prf}
\Bi{A cylinder has length $1/(q_j(q_j+q_{j-1}))$. With $s'=q_{j-1}/q_j$, the conditional probability of the next digit being $u$ equals}%
{一个柱的长度为 $1/(q_j(q_j+q_{j-1}))$。写 $s'=q_{j-1}/q_j$，则下一数字为 $u$ 的条件概率等于}
\[
                    \frac{1+s'}{(u+s')(u+1+s')}\le\frac{2}{u(u+1)}.
\]
\Bi{Iterating the conditional expectation and using the integral bound for $\sum_{u>K}u^{w-2}$ yields $\mathbb E\exp(w W_j(K))\le (1+C_w K^{w-1})^j$. For the indicated denominators $j\ll1+\log Q$ and the cylinder lengths are at least $1/(8Q^2)$. Apply Markov's inequality at each length and sum over the lengths, increasing $C_w$ as needed.}%
{迭代条件期望，用积分估计 $\sum_{u>K}u^{w-2}$，得到 $\mathbb E\exp(w W_j(K))\le(1+C_w K^{w-1})^j$。在给定分母区间中，$j\ll1+\log Q$ 且柱长至少为 $1/(8Q^2)$。对每个长度用 Markov 不等式再对长度求和，必要时增大 $C_w$。}

\Bi{For the second assertion divide the set into countably many classes by a starting index $j_0$ for the condition and an integer upper bound on $q_{j_0}$. In each class take $Q$ larger than this bound. For each angle let $q_j\le Q<q_{j+1}$ and $V\le q_j<2V$ with $V$ dyadic. The angle lies within $1/(VQ)$ of $p_j/q_j$. Thus $O(Q/V)$ intervals of length $Q^{-2}$ suffice per prefix. Summing \eqref{r:number} with $Q$ there replaced by $V$, allowing also $V=1$, gives at most}%
{对第二个结论，按该条件开始成立的下标 $j_0$ 及 $q_{j_0}$ 的一个整数上界作可数分组。每组取大于此界的 $Q$。对每个角，取 $q_j\le Q<q_{j+1}$，并取二幂 $V$ 使 $V\le q_j<2V$。此角离 $p_j/q_j$ 不超过 $1/(VQ)$，故每前缀用 $O(Q/V)$ 个长 $Q^{-2}$ 的区间即足。以 $V$ 代替 \eqref{r:number} 中的 $Q$ 求和，计入 $V=1$，得到区间数上界}
\[
           O_w\big((1+\log Q)^2 Q^{2-wd+\eta_K}\big),
\]
\Bi{since $wd<1$. This bounds the upper box dimension in each class and hence the packing dimension of the union. We use the characterization of packing dimension by countable covers and upper box dimension. Finally if $a_n\to\infty$, then $W_j(K)=X_j+o(X_j)$ for each fixed $K$, since $\log(q_n/q_{n-1})-\log a_n=O(1/a_n)$. Let $d\uparrow1$, $K\to\infty$ and then $w\uparrow1$.}%
{这里用了 $wd<1$。这给出每组的上盒维数上界，从而控制并集的填充维数。这里用填充维数的可数覆盖与上盒维数刻画。最后，若 $a_n\to\infty$，则对每个固定 $K$，由 $\log(q_n/q_{n-1})-\log a_n=O(1/a_n)$ 得 $W_j(K)=X_j+o(X_j)$。令 $d\uparrow1$，$K\to\infty$，再令 $w\uparrow1$ 即得。}
\end{prf}

\say{Applying the count.}{计数的应用。}
\Bi{Set $H=\log(K+2)$. Each term counted in $S_j$ has $a_{i+1}>K$, with $\log a_{i+1}\ge(1-o_K(1))U_i$ uniformly. Thus $W_j(K)\ge(1-o_K(1))S_j$. On a slice with $\tau>0$, choose $0<d<M$ and $0<\tau''<\tau$. For sufficiently large fixed $K$, infinitely many prefixes on each path satisfy both the cost condition of Lemma~\ref{r:count} and $U_j\ge\tau'' X_j$. Each such prefix covers the eligible angles by a single interval of radius $Q^{-2-\tau''}$ when $Q\le q_j<2Q$. Summing the $s$-powers of the diameters over dyadic $Q$ converges for}%
{取 $H=\log(K+2)$。计入 $S_j$ 的每项均满足 $a_{i+1}>K$，且一致地有 $\log a_{i+1}\ge(1-o_K(1))U_i$。故 $W_j(K)\ge(1-o_K(1))S_j$。在 $\tau>0$ 的截面上，取 $0<d<M$ 与 $0<\tau''<\tau$。对固定而充分大的 $K$，每条路径都有无穷多个前缀同时满足引理~\ref{r:count} 的代价条件及 $U_j\ge\tau''X_j$。当 $Q\le q_j<2Q$ 时，每个这样的前缀只需一个半径 $Q^{-2-\tau''}$ 的区间就能覆盖合格的角。对二幂 $Q$ 求直径的 $s$ 次幂之和，当}
\[
                        (2+\tau'')s>2-wd+\eta_K
\]
\Bi{by \eqref{r:number}. Let $K\to\infty$, $w\uparrow1$, $d\uparrow M$ and $\tau''\uparrow\tau$ to obtain the Hausdorff upper bound in \eqref{r:two}. For the packing bound use \eqref{r:all} and the second assertion of Lemma~\ref{r:count} with $d<(1+c+b t_0)/P$. On the whole of $\Esc$ use $d<1/(1+\delta)$, obtaining $\dH\Esc\le\dP\Esc\le D$. The same upper estimates apply to the real-scale signed sets since restriction to the grid preserves escape and cannot lower the lower growth exponent.}%
{时由 \eqref{r:number} 知该和收敛。令 $K\to\infty$，$w\uparrow1$，$d\uparrow M$，$\tau''\uparrow\tau$，即得 \eqref{r:two} 中的 Hausdorff 上界。对填充维数，用 \eqref{r:all} 及引理~\ref{r:count} 的第二个结论，取 $d<(1+c+b t_0)/P$。对整个 $\Esc$ 取 $d<1/(1+\delta)$，得 $\dH\Esc\le\dP\Esc\le D$。实尺度的指定符号集也适用这些上界，因为限制到网格后仍然逃逸，且下增长率不会变小。}

\section{\Bi{Continued fractions with prescribed large digits}{指定大数字的连分数构造}}

\Bi{We give the construction and its dimension estimates separately from the choices of parameters. Start in any prefix, extended if necessary to prescribe the first error sign. Use ideal logarithmic scales $x_l$ and lengths $u_l,v_l$ satisfying}%
{先把构造及其维数估计与具体参数的选择分开。可从任一前缀开始，必要时延长前缀以指定首个误差符号。使用理想对数尺度 $x_l$ 和长度 $u_l,v_l$，满足}
\begin{equation}\label{r:scales}
 \begin{gathered}
 x_1>0,\quad u_l>0,\quad v_l\ge0,\qquad x_{l+1}=x_l+u_l+v_l,\\
 u_l\longrightarrow\infty,\qquad u_l+v_l=O(x_l).
 \end{gathered}
\end{equation}
\Bi{In particular $l=o(x_l)$. At the start of generation $l$, let $j_l$ be the current digit position, so the denominator is $q_{j_l}$. Use the following rule.}%
{特别地，$l=o(x_l)$。第 $l$ 代开始时，记当前位号为 $j_l$，分母为 $q_{j_l}$。按下列方式选取后续数字。}

\say{Large digit.}{大数字。}
\Bi{For $a_{j_l+1}$ use integers in $[\ee^{u_l},2\ee^{u_l}]$, applying Lemma~\ref{r:avoid} if $r>1$. There are at least $\ee^{u_l}/2$ choices, discarding finitely many starting generations if necessary. All later estimates for a single step are uniform in the extension.}%
{从 $[\ee^{u_l},2\ee^{u_l}]$ 中选整数作 $a_{j_l+1}$。当 $r>1$ 时，另用引理~\ref{r:avoid}。必要时略去有限个初始代，每次都有至少 $\ee^{u_l}/2$ 种选择。下面关于单步的估计对任意延续一致。}

\say{Bounded word.}{有界字块。}
\Bi{Fix $0<\eps<1$ and then a sufficiently large integer $K$. Using digits $1,\ldots,K$, stop when the denominator of the word by itself first reaches $\ee^{v_l}$. For $v_l=0$ use the empty word. Append a single $1$ if necessary so that the signs $\epsilon_{j_l}$ and $\epsilon_{j_{l+1}}$ agree when $r<1$, and are opposite when $r>1$. The stopping words are prefix-free, so appending this digit keeps the words distinct and prefix-free.}%
{固定 $0<\eps<1$，再取充分大的整数 $K$。用 $1,\ldots,K$ 中的数字延长字块，在该字块单独的分母首次达到 $\ee^{v_l}$ 时停止。若 $v_l=0$ 则取空字。必要时再补一个 $1$，使 $\epsilon_{j_l}$ 与 $\epsilon_{j_{l+1}}$ 在 $r<1$ 时同号，在 $r>1$ 时异号。首达字之间互不为前缀，补位后仍然互异且互不为前缀。}

\Bi{Each resulting word has denominator between $\ee^{v_l}$ and $2(K+1)\ee^{v_l}$. There are at least $\exp((2-\eps)v_l-O(1))$ words. Indeed the target is reached by length $m=2\lceil v_l/\log2\rceil+2$. By the conditional bound in Lemma~\ref{r:count}, the probability of using only digits at most $K$ for $m$ steps is at least $(1-2/(K+1))^m$. Each stopping cylinder has length at most $\ee^{-2v_l}$. The count follows by choosing $K$ large enough.}%
{补位后字块的分母介于 $\ee^{v_l}$ 与 $2(K+1)\ee^{v_l}$ 之间，个数至少为 $\exp((2-\eps)v_l-O(1))$。事实上，到长度 $m=2\lceil v_l/\log2\rceil+2$ 时必已到达目标。由引理~\ref{r:count} 证明中的条件概率界，前 $m$ 步全取不超过 $K$ 的数字的概率至少为 $(1-2/(K+1))^m$。每个首达柱的长度至多为 $\ee^{-2v_l}$。取充分大的 $K$ 即得所需个数。}

\Bi{The denominator of a concatenation lies between the product of the two denominators and twice that product, by the continuant identity. Thus}%
{由连分数分母的拼接恒等式，拼接字的分母介于两分母的乘积及该乘积的两倍之间。于是}
\begin{equation}\label{r:realideal}
 \begin{gathered}
 X_{j_{l+1}}-X_{j_l}=u_l+v_l+O_K(1),\quad
 X_{j_l}=x_l+O_K(l),\quad U_{j_l}=u_l+O(1),\\
                     \mu=2+\limsup_l u_l/x_l .
 \end{gathered}
\end{equation}
\Bi{The first formula controls individual steps even when the cumulative error exceeds the slack in a single step. Constants may depend on the starting prefix.}%
{即使累积误差超过了某一步的余量，首式仍能控制该单步。常数允许依赖初始前缀。}

\subsection{\Bi{Mass between consecutive generations}{相邻代之间的质量}}
\Bi{Separate the accumulated cost of the large digits from the negative logarithm of mass. Put}%
{大数字的累计代价要和质量的负对数分开。记}
\begin{equation}\label{r:TZ}
 C_l=\sum_{g<l}u_g,\qquad
 Z_l=\sum_{g<l}\big(u_g+(2-\eps)v_g\big)
       =2(x_l-x_1)-C_l-\eps\sum_{g<l}v_g .
\end{equation}

\begin{lem}\label{r:mass}
\Bi{Let $F_*$ be the set of all infinite continuations in this construction. Then}%
{设 $F_*$ 为按上述构造得到的全体无限延续。则}
\begin{equation}\label{r:lowerMass}
 \dH F_*\ge\liminf_l\frac{Z_l}{2x_l+u_l}-O(\eps),\qquad
 \dP F_*\ge\limsup_l\frac{Z_l}{2x_l}.
\end{equation}
\Bi{The constant in $O(\eps)$ depends only on the bound for $v_l/x_l$.}%
{$O(\eps)$ 中的常数只依赖 $v_l/x_l$ 的上界。}
\end{lem}
\begin{prf}
\Bi{At each step distribute mass equally over the allowed large digits and then equally over the allowed words. Push this probability to the nested intersection. At the start, just after the large digit, and at the end of generation $l$, the negative logarithms of lengths and lower bounds for the negative logarithms of masses are as follows, up to $O_K(l)$.}%
{每步先在可选大数字之间均分质量，再在可选字块之间均分。把这个概率推到嵌套交集。第 $l$ 代开始、大数字之后以及本代结束时，柱长的负对数与质量负对数的下界如下，都允许 $O_K(l)$ 误差。}
\[
 \begin{array}{c|ccc}
    & j_l& j_l+1& j_{l+1}\\ \hline
   -\log |I|& 2x_l & 2(x_l+u_l)&2x_{l+1}\\
   -\log \nu(I)\ \ge& Z_l & Z_l+u_l & Z_{l+1}
 \end{array}
\]
\Bi{Within each column the cylinders have disjoint interiors. An interval of length $\ee^{-w}$ intersects at most two plus $\ee^{-w}$ divided by the shortest cylinder length, ignoring rational endpoints of zero mass. Using each column in turn, the negative log mass of that interval is at least}%
{每一列中的柱内部两两不交。忽略质量为零的有理端点后，长 $\ee^{-w}$ 的区间与这些柱的交数至多为二加上 $\ee^{-w}$ 除以最短柱长。依次使用各列可得，该区间的质量负对数至少为}
\begin{equation}\label{r:threeMass}
 \begin{cases}
 Z_l,&2x_l\le w\le 2x_l+u_l,\\
 Z_l+w-2x_l-u_l,&2x_l+u_l\le w\le2(x_l+u_l),\\
 Z_l+u_l+w-2(x_l+u_l)-\eps v_l,&2(x_l+u_l)\le w\le2x_{l+1},
 \end{cases}
\end{equation}
\Bi{less $O_K(l)$. Divide by $w$. The first ratio decreases to $Z_l/(2x_l+u_l)$, and the other two increase if the loss $\eps v_l$ is set aside, since $Z_l\le2x_l$. This proves the Hausdorff bound by mass distribution, using $l=o(x_l)$.}%
{再减 $O_K(l)$。除以 $w$，第一段的比值递减至 $Z_l/(2x_l+u_l)$。暂时扣除损失 $\eps v_l$ 的影响，后两段的比值由 $Z_l\le2x_l$ 知递增。用 $l=o(x_l)$ 及质量分布原理即得 Hausdorff 下界。}

\Bi{Every set of positive outer mass intersects at least $\exp(Z_l-O_K(l))$ cylinders at the start of generation $l$, allowing dependence on the set. Select a point from every second one in their order on the line. The separation is at least $\exp(-2x_l-O_K(l))$. This gives the stated lower bound for the upper box dimension of every such set. Every countable cover has a member of positive outer mass, proving the packing assertion.}%
{任意正外质量集合在第 $l$ 代开始时至少与 $\exp(Z_l-O_K(l))$ 个柱相交，允许常数依赖该集合。按直线上的顺序，每隔一个这样的柱选一个点，间距至少为 $\exp(-2x_l-O_K(l))$。这就给出了每个正外质量集合的上盒维数下界。任意可数覆盖都有一个正外质量成员，故填充维数下界成立。}
\end{prf}

\say{Conclusion for the critical examples.}{临界例的维数。}
\Bi{For \eqref{r:sharp}, use the same construction with $u_l=v^2j_l/2$ and $v_l=0$ at $r=11/7$. No parity correction is needed since $j_{l+1}=j_l+1$. We have $u_l=o(x_l)$ and $Z_l=x_l-x_1$, with no $\eps$ loss. Thus the Hausdorff dimension is at least $1/2$. The packing upper bound for all angles in \eqref{r:sharp} follows from $a_n\to\infty$ and Lemma~\ref{r:count}, whose proof uses no restriction on $r$.}%
{对 \eqref{r:sharp}，在 $r=11/7$ 取 $u_l=v^2j_l/2$ 及 $v_l=0$ 作同样构造。此时 $j_{l+1}=j_l+1$，不必调整奇偶性。有 $u_l=o(x_l)$，$Z_l=x_l-x_1$，没有 $\eps$ 损失。故 Hausdorff 维数至少为 $1/2$。\eqref{r:sharp} 中所有角的填充维数上界由 $a_n\to\infty$ 和引理~\ref{r:count} 得出，该引理的证明没有用到 $r$ 的限制。}

\section{\Bi{Covering every late scale}{覆盖每一个晚尺度}}\label{r:local}
\Bi{We return to \eqref{r:par}. In the case $r<1$, choose the initial parity for the prescribed sign $s$ and use all real $N$. For $r>1$ use only the specified grid. In both cases define}%
{现在回到 \eqref{r:par}。若 $r<1$，按预先指定的符号 $s$ 选取初始奇偶性，使用所有实尺度 $N$。若 $r>1$，只用指定网格。两种情形都记}
\[
                         F_l=hu_l-v_l.
\]
\begin{lem}\label{r:localesc}
\Bi{The constructed angles escape if, for some fixed $\eta>0$ and all sufficiently large $l$,}%
{若对某个固定的 $\eta>0$，当 $l$ 充分大时满足下列条件，则所构造的角都逃逸。}
\begin{equation}\label{r:suff}
 F_l-u_{l+1}/5\longrightarrow+\infty,\qquad
 2\gamma F_l-(3/2+\gamma)u_{l+1}\le-\eta u_{l+1}.
\end{equation}
\Bi{For $r<1$ this means $sY_r(N)\to+\infty$.}%
{当 $r<1$ 时，逃逸指 $sY_r(N)\to+\infty$。}
\end{lem}
\begin{prf}
\Bi{For $q_{j_l}^2\le N<q_{j_{l+1}}^2$ write $y=\log(N/q_{j_l}^2)$, so $0\le y\le2(u_l+v_l)+O_K(1)$. The sum of the absolute values of the unselected convergent terms plus $|E_N|$ is bounded by Lemmas~\ref{r:kernel} and \ref{r:tails}. All future selected terms combined are $O_r(N^{3/2}\sum_{i\ge j_{l+1}}q_i^{-3})=O_r(1)$.}%
{对 $q_{j_l}^2\le N<q_{j_{l+1}}^2$，写 $y=\log(N/q_{j_l}^2)$，则 $0\le y\le2(u_l+v_l)+O_K(1)$。由引理~\ref{r:kernel} 与 \ref{r:tails}，未入选的渐近分数项的绝对值之和加 $|E_N|$ 有界。全部未来入选项合计为 $O_r(N^{3/2}\sum_{i\ge j_{l+1}}q_i^{-3})=O_r(1)$。}

\Bi{The preceding selected term has $\log(Nd_{j_{l-1}})=u_{l-1}+2v_{l-1}+y+O_K(1)$. Hence}%
{上一入选项满足 $\log(Nd_{j_{l-1}})=u_{l-1}+2v_{l-1}+y+O_K(1)$。故}
\begin{equation}\label{r:old}
             \log|T_{j_{l-1}}|=2\gamma F_{l-1}-\gamma y+O_K(1).
\end{equation}
\Bi{For consecutive selected terms already in the large-argument range, \eqref{r:realideal} gives}%
{相邻两入选项均已进入大参数段时，由 \eqref{r:realideal} 得}
\begin{equation}\label{r:ratio}
 \log\frac{|T_{j_g}|}{|T_{j_{g+1}}|}
       =2\gamma F_g-(3/2+\gamma)u_{g+1}+O_K(1).
\end{equation}
\Bi{Indeed in this range $\log|T_{j_g}|=(3/2+\gamma)u_g-\gamma\log(N/q_{j_g}^2)+O_K(1)$. The constant in the error is independent of the generation. By \eqref{r:suff} the ratios for late $g$ are at most $1/2$ and tend to zero. A geometric sum, keeping its last ratio, bounds the earlier selected terms by $o(|T_{j_{l-1}}|)+O(1)$. No monotonicity of $u_l$ is needed.}%
{事实上在此范围内，$\log|T_{j_g}|=(3/2+\gamma)u_g-\gamma\log(N/q_{j_g}^2)+O_K(1)$。误差常数不依赖代的编号。由 \eqref{r:suff}，充分晚的 $g$ 所对应比值均不超过 $1/2$ 且趋于零。保留最后一个比值，再求几何和，可将更早入选项控制为 $o(|T_{j_{l-1}}|)+O(1)$。这里无需 $u_l$ 单调。}

\Bi{First suppose $Nd_{j_l}\le1$ for $r<1$ or $Nd_{j_l}\le z_0\ee^{-\xi}$ for $r>1$. By the parity rule the current and preceding terms have the same sign, and}%
{先看 $r<1$ 时 $Nd_{j_l}\le1$，或 $r>1$ 时 $Nd_{j_l}\le z_0\ee^{-\xi}$ 的情形。由奇偶规则，当前项与上一项同号，且}
\begin{equation}\label{r:small}
                     \log|T_{j_l}|=(5/2)y-u_l+O_K(1).
\end{equation}
\Bi{The maximum of the two affine expressions in \eqref{r:old} and \eqref{r:small} is bounded below by their value at the crossing, namely}%
{\eqref{r:old} 和 \eqref{r:small} 中两个仿射式的最大值至少为它们在交点处的值，即}
\[
              \frac{5\gamma}{5/2+\gamma}\big(F_{l-1}-u_l/5\big).
\]
\Bi{This tends to infinity. On all remaining permitted scales \eqref{r:avoidance} when needed gives}%
{该值趋于无穷。对其余许可尺度，必要时用 \eqref{r:avoidance}，得到}
\begin{equation}\label{r:large}
 \log|T_{j_l}|=(3/2+\gamma)u_l-\gamma y+O_K(1)
                       \ge 2\gamma F_l-O_K(1).
\end{equation}
\Bi{This also tends to infinity, and \eqref{r:ratio} now makes all earlier terms negligible in comparison. When $r<1$ the current term retains the desired sign.}%
{该下界也趋于无穷。这时用 \eqref{r:ratio} 可知早项相对当前项均可忽略。若 $r<1$，当前项仍有指定符号。}
\end{prf}

\begin{lem}\label{r:exactgrowth}
\Bi{Let $0<\lambda\le L_\tau$. Suppose eventually $t_l=u_l/x_l\in[t_0,\tau]$, the second inequality of \eqref{r:suff} holds, and}%
{设 $0<\lambda\le L_\tau$。假设最终有 $t_l=u_l/x_l\in[t_0,\tau]$，且 \eqref{r:suff} 的第二个不等式成立。又设}
\begin{equation}\label{r:matching}
                  F_l\ge c x_{l+1}+b u_{l+1}-o(x_{l+1}).
\end{equation}
\Bi{Then $\kappa\ge\lambda$. If equality holds up to $o(x_{l+1})$ on a subsequence in \eqref{r:matching}, then $\kappa=\lambda$.}%
{则 $\kappa\ge\lambda$。若 \eqref{r:matching} 在一子列上精确到 $o(x_{l+1})$ 取等，则 $\kappa=\lambda$。}
\end{lem}
\begin{prf}
\Bi{Since $c>0$ and $b>1/5$, the first condition of \eqref{r:suff} follows. Put}%
{由 $c>0$ 和 $b>1/5$ 得 \eqref{r:suff} 的第一个条件。令}
\[
 y_l^*=\frac{u_l+2\lambda x_l}{5/2-\lambda},\qquad
 2\gamma(c x_l+b u_l)-\gamma y_l^*
       =\lambda(2x_l+y_l^*)=(5/2)y_l^*-u_l .
\]
\Bi{The identities follow from \eqref{r:cb}. In the first range, for $y\le y_l^*$ use \eqref{r:old} and \eqref{r:matching}, and for $y\ge y_l^*$ use \eqref{r:small}. The larger term has logarithm at least $\lambda(2x_l+y)-o(x_l)$, and the signs agree. In the second range use \eqref{r:large}, since $2\gamma F_l\ge 2\gamma c x_{l+1}-o(x_{l+1})$, $\gamma c>\lambda$, and $\log N\le2x_{l+1}+O_K(l)$. In both cases the negligible tails in Lemma~\ref{r:localesc} preserve the lower rate.}%
{两个恒等式由 \eqref{r:cb} 得出。在第一段，$y\le y_l^*$ 时用 \eqref{r:old} 和 \eqref{r:matching}，$y\ge y_l^*$ 时用 \eqref{r:small}。两项同号，较大一项的对数至少为 $\lambda(2x_l+y)-o(x_l)$。第二段用 \eqref{r:large}，因为 $2\gamma F_l\ge 2\gamma c x_{l+1}-o(x_{l+1})$，$\gamma c>\lambda$ 且 $\log N\le2x_{l+1}+O_K(l)$。两段中引理~\ref{r:localesc} 控制的尾项都不改变下增长率。}

\Bi{For equality, the test must lie strictly inside the first range. For $t\in[t_0,\tau]$ we have $\lambda\le L_t$ by \eqref{r:rootineq}, so}%
{要证明取等，检验点须在第一段内部。对 $t\in[t_0,\tau]$，由 \eqref{r:rootineq} 得 $\lambda\le L_t$，故}
\[
             0<\frac{t+2\lambda}{5/2-\lambda}\le z_t<t.
\]
\Bi{Indeed substitution of $L_t$ for $\lambda$ gives $z_t$, and the fraction increases with $\lambda$. Both strict gaps are uniform by compactness. When \eqref{r:matching} is sharp at $l-1$, take a sample at $y=y_l^*+O_R(1)$. The two logarithms are both $\lambda\log N+o(\log N)$ there, proving equality. For real radii the same sample is available.}%
{事实上，把 $\lambda$ 换成 $L_t$ 得到 $z_t$，且该分式关于 $\lambda$ 递增。由紧性，两侧严格间隙一致。当 \eqref{r:matching} 在 $l-1$ 处达到所述精度时，取 $y=y_l^*+O_R(1)$ 处的样本。两个对数在此都等于 $\lambda\log N+o(\log N)$，从而取等。实尺度也可以取相同样本。}
\end{prf}

\Bi{For later use at $\lambda=0$, if \eqref{r:suff} holds and $F_{l-1}=u_l/5+o(x_l)$ on a subsequence, take $y=2u_l/5+O_R(1)$ on that subsequence. This lies in the first range since $u_l\to\infty$. Equations \eqref{r:old} and \eqref{r:small} give $\kappa=0$ while the modulus still escapes.}%
{另记下 $\lambda=0$ 时所需的事实。若 \eqref{r:suff} 成立且在一子列上有 $F_{l-1}=u_l/5+o(x_l)$，则沿该子列取 $y=2u_l/5+O_R(1)$。因 $u_l\to\infty$，此点落在第一段。\eqref{r:old} 和 \eqref{r:small} 给出 $\kappa=0$，而绝对值仍然逃逸。}

\begin{center}
\begin{minipage}{.97\linewidth}
\centering
\setlength{\unitlength}{1pt}
\begin{picture}(356,150)%
{\color{hair}%
\put(38,13){\rule{.5pt}{128pt}}%
\put(38,64){\rule{270pt}{.5pt}}%
\qbezier[48](173,13)(173,77)(173,141)%
\qbezier[20](95,13)(95,41)(95,66)}%
\put(30,62){\makebox(0,0)[r]{$0$}}%
\put(27,109){\makebox(0,0)[r]{$1$}}%
\put(27,19){\makebox(0,0)[r]{$-1$}}%
\put(38,4){\makebox(0,0){$0$}}%
\put(95,4){\makebox(0,0){$11/26$}}%
\put(173,4){\makebox(0,0){$1$}}%
\put(308,4){\makebox(0,0){$2$}}%
\put(325,4){\makebox(0,0)[l]{$y/u_l$}}%
{\color{quiet}\linethickness{.95pt}%
\qbezier(38,80.875)(173,47.125)(308,13.375)%
\put(161,25){\makebox(0,0)[r]{$3/8-3z/4$}}}%
{\color{greenblue}\linethickness{1.45pt}%
\qbezier(38,19)(105.5,75.25)(173,131.5)%
\qbezier(173,131.5)(240.5,114.625)(308,97.75)%
\put(113,115){\makebox(0,0)[r]{$5z/2-1$}}%
\put(248,131){\makebox(0,0)[l]{$9/4-3z/4$}}}%
{\color{navy}\put(93.1,64.6){\rule{4pt}{4pt}}}%
\end{picture}
\par\raggedright\Aside
\Bi{In Example~\ref{r:example} at maximal growth, take $u_l=x_l$, $v_l=0$. With $z=y/u_l$, the graph shows logarithmic sizes divided by $u_l$ for the preceding and current terms, ignoring bounded errors before division. At the marked crossing the common height is $3/52$. Dividing by $2+11/26$ gives $1/42$. The dotted line at $z=1$ indicates the transition region where the zero must be avoided.}%
{例~\ref{r:example} 在最大增长率处可取 $u_l=x_l$、$v_l=0$。写 $z=y/u_l$，图中为上一项和当前项的绝对值对数除以 $u_l$，略去相除前的有界误差。所标交点的共同高度为 $3/52$，再除以 $2+11/26$ 得 $1/42$。点线 $z=1$ 表示需要避开零点的过渡区域。}
\end{minipage}
\end{center}

\section{\Bi{Attaining the dimensions}{达到两种维数}}\label{r:attain}
\subsection{\Bi{Hausdorff dimension and the two endpoints}{Hausdorff 维数与两个端点}}
\Bi{In the constructions below the estimates are uniform over digit choices. We may start sufficiently far along the indicated sequences, relabelling the first retained generation. The dimension bound for each fixed $\eps$ is for a subset of the target set. We then let $\eps$ tend to zero.}%
{下列构造中的估计对数字的选择一致。可以从所给序列的充分晚处开始，重新编号保留下来的各代。对每个固定的 $\eps$，先在目标集的一个子集上给出维数下界，再令 $\eps$ 趋于零。}

\say{Exponent two.}{无理性指数二。}
\Bi{Take $u_l=l$, $v_l=f u_l$ with $0<f<\delta$. Then $F_l-u_{l+1}/5=(\delta-f)l-1/5\to\infty$. The second condition of \eqref{r:suff} holds with $\eta=2\gamma$ because $u_{l+1}\ge u_l$ and $2\gamma F_l\le a u_l$. Thus every angle escapes. We have $u_l/x_l\to0$, hence $\tau=\kappa=0$, and $C_l/x_l\to1/(1+f)$. By \eqref{r:TZ} and \eqref{r:lowerMass} the Hausdorff dimension of the slice is at least $1-1/(2(1+f))$. Let $f\uparrow\delta$ to get $D$. As a consequence both dimensions of the whole escape set are $D$. This construction also gives all the remaining counterexamples in Theorem~\ref{r:threshold}.}%
{取 $u_l=l$，$v_l=f u_l$，其中 $0<f<\delta$。则 $F_l-u_{l+1}/5=(\delta-f)l-1/5\to\infty$。因 $u_{l+1}\ge u_l$ 且 $2\gamma F_l\le a u_l$，\eqref{r:suff} 的第二个条件可取 $\eta=2\gamma$。因此每个角均逃逸。此时 $u_l/x_l\to0$，故 $\tau=\kappa=0$，且 $C_l/x_l\to1/(1+f)$。由 \eqref{r:TZ}、\eqref{r:lowerMass}，该截面的 Hausdorff 维数至少为 $1-1/(2(1+f))$。令 $f\uparrow\delta$ 得到 $D$。于是整个逃逸集的两种维数也均为 $D$。这个构造同时给出定理~\ref{r:threshold} 中所余的全部反例。}

\say{Positive excess exponent.}{无理性指数超过二。}
\Bi{Now let $0<\tau\le5\delta$ and $0\le\lambda\le L_\tau$. The constants}%
{现在取 $0<\tau\le5\delta$ 与 $0\le\lambda\le L_\tau$。下列常数}
\begin{equation}\label{r:f}
             f=M^{-1}-1\ge0,\qquad G=1+\tau(1+f)
\end{equation}
\Bi{satisfy $(h-f)\tau/G=c+b\tau$, by \eqref{r:cb}. When $\lambda>0$ set $u_l=\tau x_l$ and $v_l=f u_l$. Then $x_{l+1}=Gx_l$ and \eqref{r:matching} holds with equality. Again $u_l$ increases, giving the second condition in \eqref{r:suff}. Lemma~\ref{r:exactgrowth} proves $\kappa=\lambda$, including $\lambda=L_\tau$ when $f=0$. We have $C_l/x_l\to M$, so Lemma~\ref{r:mass} gives the lower bound $(2-M)/(2+\tau)$ after passage to the limit in $\eps$.}%
{由 \eqref{r:cb} 满足 $(h-f)\tau/G=c+b\tau$。若 $\lambda>0$，取 $u_l=\tau x_l$ 及 $v_l=f u_l$。则 $x_{l+1}=Gx_l$，\eqref{r:matching} 恰好取等。又因 $u_l$ 递增，\eqref{r:suff} 的第二个条件成立。引理~\ref{r:exactgrowth} 给出 $\kappa=\lambda$，包括 $\lambda=L_\tau$ 时的 $f=0$ 情形。由 $C_l/x_l\to M$ 及引理~\ref{r:mass}，对 $\eps$ 取极限后得到下界 $(2-M)/(2+\tau)$。}

\say{Escape with zero lower rate.}{下增长率为零的逃逸。}
\Bi{At $\lambda=0$ a bounded loss at each step could destroy escape. If $0<\tau<5\delta$, we have $f>0$. Use $u_l=\tau x_l$, $v_l=(f-1/l)u_l$ starting where $1/l<f$. If $\tau=5\delta$, then $5h=1+\tau$ and $f=0$. Use $v_l=0$ and $u_{l+1}/u_l=5h\,l/(l+1)$, starting where this exceeds one. In the two cases respectively}%
{当 $\lambda=0$ 时，每一步的有界损失都可能破坏逃逸。若 $0<\tau<5\delta$，则 $f>0$。从 $1/l<f$ 开始取 $u_l=\tau x_l$ 和 $v_l=(f-1/l)u_l$。若 $\tau=5\delta$，则 $5h=1+\tau$ 且 $f=0$。取 $v_l=0$，令 $u_{l+1}/u_l=5h\,l/(l+1)$，并从这个比值超过一处开始。两种情形分别有}
\begin{equation}\label{r:margin}
   F_l-u_{l+1}/5=(1+\tau/5)u_l/l
   \qquad\Bi{\text{or}}{\hbox{\zhbody 或}}\qquad
   F_l-u_{l+1}/5=h u_l/(l+1).
\end{equation}
\Bi{Both tend to infinity and are $o(x_{l+1})$. In the endpoint construction $u_l/x_l\to\tau$ by summing the preceding $u_g$, whose consecutive ratios tend to $1+\tau>1$. In both cases $u_l$ increases and $C_l/x_l\to 1/(1+f)=M$ by \eqref{r:scales}. Lemma~\ref{r:localesc} and the zero-rate test after Lemma~\ref{r:exactgrowth} prove actual escape with $\kappa=0$. The Hausdorff bound follows as before. These examples and the positive-rate examples attain $L_\tau$ whenever the corresponding rate is maximal.}%
{二者均趋于无穷且为 $o(x_{l+1})$。在端点构造中，由前面各 $u_g$ 的相邻比趋于 $1+\tau>1$，求和即得 $u_l/x_l\to\tau$。两种情形均有 $u_l$ 递增，由 \eqref{r:scales} 得 $C_l/x_l\to 1/(1+f)=M$。引理~\ref{r:localesc} 及引理~\ref{r:exactgrowth} 后的零增长检验给出实际逃逸且 $\kappa=0$。Hausdorff 下界同前。取相应的最大增长率时，这些例子和正增长例子一并说明 $L_\tau$ 可达。}

\subsection{\Bi{Packing dimension at zero lower rate}{下增长率为零时的填充维数}}
\Bi{We need only the case $\tau>0$. Long runs of two different rules will enforce the exponent and the packing dimension at different generations. In each step the rule at the departing generation $l$ specifies $v_l$ and $u_{l+1}$ from $u_l$. There is no reset at a change of rule. Alternate high and low runs with both lengths tending to infinity.}%
{只需处理 $\tau>0$。两种规则分别连续使用很长一段，使无理性指数与填充维数在不同的代上达到要求。每步由出发代 $l$ 的规则从 $u_l$ 给出 $v_l$ 和 $u_{l+1}$，切换规则时不重设参数。交替使用高段与低段，两种段长均趋于无穷。}

\Bi{On high runs, if $\tau<5\delta$ set $v_l/u_l=f-1/l$ and $u_{l+1}/u_l=1+\tau(1+v_l/u_l)$. If $\tau=5\delta$ set $v_l=0$ and $u_{l+1}/u_l=5h\,l/(l+1)$. These choices preserve \eqref{r:margin} even if $u_l/x_l$ has not yet reached $\tau$. On low runs take}%
{在高段，若 $\tau<5\delta$，取 $v_l/u_l=f-1/l$ 以及 $u_{l+1}/u_l=1+\tau(1+v_l/u_l)$。若 $\tau=5\delta$，取 $v_l=0$ 以及 $u_{l+1}/u_l=5h\,l/(l+1)$。即使 $u_l/x_l$ 尚未达到 $\tau$，\eqref{r:margin} 仍然成立。在低段取}
\[
 v_l=f_bu_l,\qquad u_{l+1}=G_bu_l,\qquad
 0<f_b<\delta,\quad G_b>1,\quad
 f_b+G_b/5<h,\quad \frac{G_b-1}{1+f_b}<\tau .
\]
\Bi{Such $G_b$ exists near one. Thus $u_l$ grows at least geometrically and \eqref{r:suff} holds through every change. For $z_l=x_l/u_l$ we have}%
{在一的右邻域可以选到这样的 $G_b$。于是 $u_l$ 至少按几何速度增长，并且 \eqref{r:suff} 在每次切换时也成立。写 $z_l=x_l/u_l$，则}
\[
                  z_{l+1}=\frac{z_l+1+v_l/u_l}{u_{l+1}/u_l}.
\]
\Bi{These affine maps are uniformly contracting, with bounded fixed points at least $1/\tau$, tending on high runs to $1/\tau$. Thus $z_l$ is bounded above and $\liminf z_l\ge1/\tau$. At the ends of high runs $z_l\to1/\tau$, since the initial discrepancy is multiplied by a product tending to zero and the fixed points throughout late high runs are uniformly close to the limit. This proves the exponent claim and \eqref{r:scales}. Testing just after high steps gives $\kappa=0$ by \eqref{r:margin}.}%
{这些仿射映射一致收缩，固定点有界且至少为 $1/\tau$，在高段趋于 $1/\tau$。于是 $z_l$ 有上界，且 $\liminf z_l\ge1/\tau$。在高段末 $z_l\to1/\tau$，因为初始偏差乘上一个趋零的乘积，而晚期高段中的固定点一致接近该极限。这证明了指数要求和 \eqref{r:scales}。只在上一步为高段规则的代内取样，由 \eqref{r:margin} 得 $\kappa=0$。}

\Bi{At the ends of low runs $C_l/x_l\to 1/(1+f_b)$. Indeed the contribution from before each run becomes negligible by geometric growth, and each step in the run adds $u_g$ to $C$ and $(1+f_b)u_g$ to $x$. Apply the packing bound in Lemma~\ref{r:mass}, let $\eps\downarrow0$ and then $f_b\uparrow\delta$. This gives $D$ on the exact zero-rate slice.}%
{在低段末 $C_l/x_l\to1/(1+f_b)$。这是因为几何增长使段前贡献可以忽略，而段中每步给 $C$ 加上 $u_g$，给 $x$ 加上 $(1+f_b)u_g$。应用引理~\ref{r:mass} 中的填充维数下界，令 $\eps\downarrow0$，再令 $f_b\uparrow\delta$，就得到精确零增长截面上的下界 $D$。}

\subsection{\Bi{Packing dimension at positive lower rate}{正下增长率时的填充维数}}
\Bi{Assume $\lambda>0$. If $t_0=\tau$, then $M=1$ by \eqref{r:rootineq} with equality. The constant choice $u_l=\tau x_l$, $v_l=0$ gives packing dimension at least $1/2$ as required. Otherwise fix $t_0<t_*<\tau$. We construct cycles of the ratios $t_l=u_l/x_l$ in $[t_*,\tau]$. Begin each cycle with a run of steps $t_l=t_{l+1}=\tau$, $v_l=f u_l$, with lengths tending to infinity. Then move from $t_l=\tau$ to $t_{l+1}=t_*$ in one step by putting}%
{设 $\lambda>0$。若 $t_0=\tau$，则 \eqref{r:rootineq} 取等，故 $M=1$。恒取 $u_l=\tau x_l$ 和 $v_l=0$ 即得所需填充维数下界 $1/2$。否则固定 $t_0<t_*<\tau$。下面让比率 $t_l=u_l/x_l$ 在 $[t_*,\tau]$ 中循环。每轮先连续取 $t_l=t_{l+1}=\tau$ 及 $v_l=f u_l$，各轮的这一段长度趋于无穷。随后从 $t_l=\tau$ 一步降到 $t_{l+1}=t_*$，办法是取}
\begin{equation}\label{r:jump}
 x_{l+1}=x_l\frac{1+(1+h)\tau}{1+c+b t_*},\qquad
 u_{l+1}=t_*x_{l+1},\qquad v_l=x_{l+1}-x_l-u_l .
\end{equation}
\Bi{Then $v_l\ge0$ by \eqref{r:rootineq} and $F_l=c x_{l+1}+b u_{l+1}$. To climb back, take $v_l=0$ and}%
{由 \eqref{r:rootineq} 得 $v_l\ge0$，且 $F_l=c x_{l+1}+b u_{l+1}$。为使比率回升，取 $v_l=0$ 和}
\[
           t_{l+1}=\min\left(\tau,\frac{h t_l/(1+t_l)-c}{b}\right).
\]
\Bi{This increases the ratio strictly below $\tau$ because $ht/(1+t)>c+bt$ on $(t_0,\tau)$. The iteration reaches or approaches $\tau$ by continuity. In cycle $n$ we may finish the climb by setting the next ratio to $\tau$ as soon as the proposed value lies within $1/n$ of it. The climb then takes finitely many steps and \eqref{r:matching} loses at most $b x_{l+1}/n$ in the last step.}%
{在 $(t_0,\tau)$ 内有 $ht/(1+t)>c+bt$，故只要尚未达到 $\tau$，比率就严格增大。由连续性，迭代会达到或趋近 $\tau$。在第 $n$ 轮，若按公式提出的下一比率与 $\tau$ 相距不超过 $1/n$，便可直接取 $\tau$ 结束回升。于是只需有限步，而 \eqref{r:matching} 在最后一步至多损失 $b x_{l+1}/n$。}

\Bi{All steps have $x_{l+1}\ge(1+t_*)x_l$ and $v_l=O(x_l)$. Except at \eqref{r:jump}, $u_{l+1}\ge u_l$. At the jump itself, despite a possible decrease,}%
{每步都有 $x_{l+1}\ge(1+t_*)x_l$ 和 $v_l=O(x_l)$。除 \eqref{r:jump} 外，$u_{l+1}\ge u_l$。在跳降这一步，即使 $u_l$ 可能减小，仍有}
\[
     2\gamma F_l=2\gamma(c+b t_*)x_{l+1}
                    \le\frac{a u_{l+1}}{1+t_*}\le a u_{l+1}.
\]
\Bi{Thus the second inequality of \eqref{r:suff} holds with $\eta=2\gamma$ throughout. The first follows from \eqref{r:matching}, which is sharp on every high run. By Lemma~\ref{r:exactgrowth}, $\kappa=\lambda$. We have $\limsup t_l=\tau$ by construction.}%
{故 \eqref{r:suff} 的第二个不等式自始至终都可取 $\eta=2\gamma$。第一个条件来自 \eqref{r:matching}，它在每个高段均取等。引理~\ref{r:exactgrowth} 给出 $\kappa=\lambda$。由构造又有 $\limsup t_l=\tau$。}

\Bi{On high runs the ratio $C_l/x_l$ evolves by $z\mapsto(z+\tau)/G$, with attracting fixed point $M$. As $0\le C_l/x_l\le1$, this ratio tends to $M$ just before the jumps. Right after them it tends to}%
{在高段中，$C_l/x_l$ 按 $z\mapsto(z+\tau)/G$ 演化，吸引固定点为 $M$。由 $0\le C_l/x_l\le1$，在各次跳降之前此比率趋于 $M$。在跳降之后它趋于}
\[
         \frac{(M+\tau)(1+c+b t_*)}{1+(1+h)\tau}
                     =\frac{1+c+b t_*}{P}.
\]
\Bi{Now \eqref{r:TZ} changes this digit cost into the mass exponent. Apply \eqref{r:lowerMass}, first letting $\eps\downarrow0$ and then $t_*\downarrow t_0$. This gives the packing lower bound in \eqref{r:two}. Every lower bound was obtained with equality of the requested growth rate, and the upper bounds used only the inequality. This proves Theorem~\ref{r:spectrum}.}%
{现在用 \eqref{r:TZ} 把数字代价换成质量指数。应用 \eqref{r:lowerMass}，先令 $\eps\downarrow0$，再令 $t_*\downarrow t_0$，得到 \eqref{r:two} 的填充维数下界。每个下界都在恰好取指定增长率的集合上得到，上界则只用了不等式。定理~\ref{r:spectrum} 得证。}

\section{\Bi{Verification and open questions}{验证范围与未决问题}}
\Bi{The proofs use no numerical certification. In the accompanying Lean project \code{Records} proves the record-square estimate, and \code{Chains} verifies the induction on predecessors and the passage from future peaks to all sufficiently late indices. Given the four-term bound in a sampling window, \code{Returns} proves bounded return and, above the threshold, return to zero for unbounded digits. The critical growth restriction needs no unboundedness assumption. Under the summed exponential bound at the earlier test scale, \code{Escape} proves the predecessor inequality for escape alone and the ceiling on the excess exponent. The stronger predecessor inequality for a positive growth rate is an input to \code{Chains}. These conditional steps use the analytic estimates in Section~\ref{r:reduction} as input. The Fourier expansion, the dimension calculations and the matching constructions are written proofs. None of the three introductory theorems has been formalized in full.}%
{证明不依赖数值证书。配套 Lean 工程中，\code{Records} 证明纪录的平方估计，\code{Chains} 验证前驱归纳和从未来峰值到全部晚位置的过渡。在采样窗内的四项上界下，\code{Returns} 对部分商无界的情形证明有界返回及临界值以上的趋零返回。临界增长限制无需部分商无界。在较早检验尺度的指数求和上界下，\code{Escape} 证明仅要求逃逸时的前驱不等式和超出二的指数上限。指定正增长率时更强的前驱不等式是 \code{Chains} 的输入。这些条件性步骤以第~\ref{r:reduction} 节的解析估计为输入。Fourier 展开、维数计算及达到上界的构造仍为书面证明。引言中的三个定理均未完成全程形式化。}

\Bi{The critical examples leave open the dimensions of the entire set with positive lower limit in modulus, without a prescribed digit growth rate. For $1<r<11/7$, what happens when the grid has bounded upper ratios but increasingly many points near selected scales? Along all real scales sign changes force returns to zero for angles with unbounded digits. The extent to which local crowding of a grid can force such returns remains to be determined.}%
{临界例还留下一个问题，即去掉数字增长率的规定后，绝对值下极限为正的整个集合有多大。对 $1<r<11/7$，如果网格只有相邻比上界，而在某些尺度附近越来越密集，结论会怎样变化？沿全部实尺度，部分商无界时符号变化迫使函数返回零。网格的局部密集在多大程度上也能迫使这种返回，仍待确定。}

\Disclosure

\begin{sources}
\bibitem{DK} Daniele Dorigoni and Axel Kleinschmidt. Resurgent expansion of Lambert series and iterated Eisenstein integrals.
\emph{Communications in Number Theory and Physics} \textbf{15} (2021), 1–57. \DOI{10.4310/CNTP.2021.v15.n1.a1}. \RefArxiv{2001.11035v1}.
\bibitem{BD} David Broadhurst and Daniele Dorigoni. Resurgent Lambert series from Feynman and beyond.
Preprint (2026). \RefArxiv{2607.14020v1}.
\bibitem{Pet2} Izabela Petrykiewicz. Differentiability of arithmetic Fourier series arising from Eisenstein series.
\emph{The Ramanujan Journal} \textbf{42} (2017), 527–581. \DOI{10.1007/s11139-015-9748-y}. \RefArxiv{1411.5871v1}.
\bibitem{Pa} Carlos Pastor. On the regularity of fractional integrals of modular forms.
\emph{Transactions of the American Mathematical Society} \textbf{372} (2019), 829–857. \RefArxiv{1603.06491v2}.
\bibitem{BJ} Dominique Barbolosi and Hendrik Jager. On a theorem of Legendre in the theory of continued fractions.
\emph{Journal de théorie des nombres de Bordeaux} \textbf{6} (1994), 81–94. \url{https://www.numdam.org/item/JTNB_1994__6_1_81_0/}.
\bibitem{LR} Lingmin Liao and Michał Rams. Upper and lower fast Khintchine spectra in continued fractions.
\emph{Monatshefte für Mathematik} \textbf{180} (2016), 65–81. \RefArxiv{1406.1148v2}.
\bibitem{Xi} Qian Xiao. Metric theory for continued fractions with multiple large partial quotients.
Preprint (2025). \RefArxiv{2508.11881v1}.
\bibitem{BKL} Yann Bugeaud, Dong Han Kim, Seonhee Lim and Michał Rams. Hausdorff dimension in inhomogeneous Diophantine approximation.
\emph{International Mathematics Research Notices} \textbf{2021} (2021), 2108–2133. \DOI{10.1093/imrn/rnz073}. \RefArxiv{1805.10436v1}.
\bibitem{DFSU} Tushar Das, Lior Fishman, David Simmons and Mariusz Urbański. A variational principle in the parametric geometry of numbers.
\emph{Advances in Mathematics} \textbf{437} (2024), 109435. \DOI{10.1016/j.aim.2023.109435}. \RefArxiv{1901.06602v13}.
\bibitem{Mi} Shahriar Mirzadeh. Dimension spectra of weighted singularity and escape of mass.
Preprint (2026). \RefArxiv{2612.00721v1}.
\end{sources}
\end{document}
