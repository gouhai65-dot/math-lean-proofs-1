\def\VersionDate{2026-12-27}
\def\PaperName{\Bi{Almost-everywhere algebraic independence of Flint--Hills series values}{Flint–Hills 级数值的几乎处处代数无关性}}
\ifzh\else\def\DisplayTitle{Almost-everywhere algebraic\\independence of Flint--Hills series values}\fi
\def\ShortName{\Bi{Flint--Hills values at almost every point}{Flint–Hills 级数值的几乎处处代数无关性}}
\def\FieldName{\Bi{METRIC NUMBER THEORY}{度量数论}}
\newcommand{\td}{\operatorname{trdeg}}
\newcommand{\dst}{\operatorname{dist}}
\newcommand{\mnorm}[1]{\lVert #1\rVert_{\Z}}
\newcommand{\ddif}{\Delta_h^2}
\newcommand{\Pc}{\mathcal P}
\newcommand{\ph}{\varphi}

\begin{document}
\Front{\Bi{We study the series with terms $n^{-s}|\sin(\pi nx)|^{-t}$ for positive $t$. For any fixed finite list of distinct pairs with $s>\max(1,t)$, the series values and the argument are jointly algebraically independent at almost every real point. A local expansion at reduced fractions separates parameters even when their orders $s-t$ agree. The sharp threshold for agreement with a function of H\"older class on large sets is $(s-t)/2$. Below it, agreement is possible on sets of measure arbitrarily close to one in $[0,1]$. At the threshold every coincidence set is null. For the classical powers $(3,2)$ we give a separate proof by convexity and density, formalized in Lean. An explicit recursion using just the partial quotients one and two yields a computable point where the argument, its exponential phase and the series value are algebraically independent. The arithmetic nature of the value at $1/\pi$ remains open.}%
{本文研究正项 $n^{-s}|\sin(\pi nx)|^{-t}$ 所成级数的有限值，其中 $t>0$。固定满足 $s>\max(1,t)$ 的有限组互异参数，则对几乎所有实数，函数值与自变量联合代数无关。既约分数附近的局部展开能分开 $s-t$ 相同的参数，并给出大测度集上与 Hölder 类函数重合的精确门槛 $(s-t)/2$。低于门槛时，重合集在 $[0,1]$ 内的测度可任意接近一。达到门槛时，重合集必为零测集。对于经典参数 $(3,2)$，另给出基于凸性与密度点的证明，并在 Lean 中形式化。用部分商仅为一和二的明确递推构造一个可计算点，使自变量、相应的指数相位和级数值代数无关。$1/\pi$ 处函数值的算术性质仍未解决。}}%
{\Bi{singular series, continued fractions, algebraic independence, H\"older regularity}{奇异级数，连分数，代数无关性，Hölder 正则性}}

\section{\Bi{Values at typical and prescribed points}{典型点与指定点的函数值}}
\Bi{For real $s$ and $t>0$ define}%
{对实数 $s$ 和 $t>0$，定义}
\begin{equation}\label{eq:def}
 F_{s,t}(x)=\sum_{n=1}^{\infty} n^{-s}\phi_t(nx),\qquad
 \phi_t(v)=|\sin\pi v|^{-t},\qquad F=F_{3,2}.
\end{equation}
\Bi{Poles and divergent sums have value $+\infty$. All these functions are lower semicontinuous, hence Borel measurable. We write $|E|$ for Lebesgue measure and $\mnorm v$ for distance to the nearest integer. The usual Flint--Hills series is $S=F(1/\pi)$. We ask how much algebraic information the argument determines about the value.}%
{极点和发散点取值 $+\infty$。这些函数均下半连续，因而 Borel 可测。$|E|$ 表示 Lebesgue 测度，$\mnorm v$ 表示到最近整数的距离。通常的 Flint–Hills 级数为 $S=F(1/\pi)$。本文考察自变量与函数值之间可能有怎样的代数关系。}

\begin{thm}\label{th:main}
\Bi{Let $(s_i,t_i)$, $1\le i\le m$, be distinct pairs satisfying}%
{设 $(s_i,t_i)$，$1\le i\le m$，两两不同，且}
\begin{equation}\label{eq:range}
                  t_i>0,\qquad s_i>\max(1,t_i).
\end{equation}
\Bi{For any fixed countable subfield $k$ of $\C$, for almost every real $x$ all $F_i(x)=F_{s_i,t_i}(x)$ are finite and}%
{任意预先固定一个可数子域 $k\subset\C$，则对几乎所有实数 $x$，各 $F_i(x)=F_{s_i,t_i}(x)$ 均有限，且}
\begin{equation}\label{eq:trdeg}
             \td_k k(x,F_1(x),\ldots,F_m(x))=m+1.
\end{equation}
\Bi{More generally fix a polynomial $P(x,Y_1,\ldots,Y_m)$ in the $Y_i$ whose coefficients are complex-valued real analytic functions on a connected open interval $I$, at least one not identically zero. The subset of $I$ where all the values are finite and $P(x,F_1(x),\ldots,F_m(x))=0$ is null.}%
{更一般地，固定一个关于 $Y_1,\ldots,Y_m$ 的多项式 $P(x,Y_1,\ldots,Y_m)$，各系数在连通开区间 $I$ 上为复值实解析函数，至少一个不恒为零。则 $I$ 中所有函数值均有限且 $P(x,F_1(x),\ldots,F_m(x))=0$ 的点构成零测集。}
\end{thm}

\Bi{One may include any fixed countable list by taking a countable union over finite sublists. The exceptional set can depend on the field. For instance one can take $k=\Q(\pi,e)$, but choosing $k=\Q(x)$ after seeing $x$ would invalidate the statement. The analytic-coefficient version also allows adjoining $\exp(2\pi i x)$ to the independent list. Indeed a nonzero polynomial in $x,\exp(2\pi i x)$ cannot vanish identically. Evaluate at $x=iv$ and divide by the lowest exponential power present. As $v\to\infty$ a nonzero polynomial in $iv$ cannot decay exponentially.}%
{预先给定的可数参数族也适用，只需对全部有限子族取可数并。例外集可以依赖基域。例如可取 $k=\Q(\pi,e)$，但若见到 $x$ 后才选 $k=\Q(x)$，断言便不成立。实解析系数的版本还允许把 $\exp(2\pi i x)$ 加入无关族。事实上，关于 $x,\exp(2\pi i x)$ 的非零多项式不可能恒为零。代入 $x=iv$ 并除以出现的最低次指数幂，当 $v\to\infty$ 时，关于 $iv$ 的非零多项式不可能指数衰减。}

\newpage\begin{thm}\label{th:reg}
\Bi{Under \eqref{eq:range} for one pair let $d=s-t$, $b=d/2$. For nonintegral $\gamma>0$ write $C^\gamma=C^{k,\gamma-k}$, $k=\lfloor\gamma\rfloor$.}%
{对一组满足 \eqref{eq:range} 的参数，令 $d=s-t$，$b=d/2$。对正的非整数 $\gamma$ 记 $C^\gamma=C^{k,\gamma-k}$，其中 $k=\lfloor\gamma\rfloor$。}
\begin{enumerate}
\item \Bi{For each nonintegral $0<\gamma<b$ and $\eps>0$ there is a compactly supported $C^\gamma(\R)$ function agreeing with $F_{s,t}$ on a compact subset of $[0,1]$ of measure greater than $1-\eps$.}%
{对每个非整数 $0<\gamma<b$ 和 $\eps>0$，存在紧支撑的 $C^\gamma(\R)$ 函数，在 $[0,1]$ 内测度大于 $1-\eps$ 的某紧集上与 $F_{s,t}$ 相同。}
\item \Bi{At $b$ there is no agreement on a set of positive measure. At integral $b$ this excludes even $C^{b-1,1}$. In fact at any density point $x_0\in E$ of a measurable set $E$ of finite values the following approximation is impossible for any fixed $D,M$. On every sufficiently small ball of radius $r$, apart from a subset of length $o(r)$, the values on the set differ from a polynomial of degree at most $D$ by at most $Mr^b$. The polynomial may depend on $r$.}%
{在指数 $b$ 处无法在正测集上重合。若 $b$ 为整数，连 $C^{b-1,1}$ 也不行。更强地，在有限值点组成的可测集 $E$ 的任一密度点 $x_0\in E$ 处，任意固定 $D,M$ 都无法做到如下逼近。在每个充分小的半径 $r$ 的球内，容许另去掉长度 $o(r)$ 的一集后，原集合上余下的函数值与某个至多 $D$ 次的多项式之差的绝对值均不超过 $Mr^b$。多项式可以随 $r$ 改变。}
\end{enumerate}
\end{thm}

\Bi{For $F$ this threshold is $1/2$. Section~\ref{se:elementary} gives an elementary proof of exclusion at equality. Section~\ref{se:profile} develops the local expansion that handles several exponents simultaneously. Section~\ref{se:extension} constructs matching examples below the threshold. We then pass from typical to explicitly prescribed points.}%
{对 $F$，门槛为 $1/2$。第 \ref{se:elementary} 节给出排除等号的初等证明。第 \ref{se:profile} 节建立能同时处理多组指数的局部展开。第 \ref{se:extension} 节在门槛以下构造相应例子。随后从典型点转向明确指定的点。}

\begin{thm}\label{th:binary}
\Bi{Let $\Pc$ be the field of complex numbers admitting primitive recursive Gaussian rational approximations with error $\le2^{-k}$ on input $k$. The recursion in Section~\ref{se:binary} specifies a computable real number $\alpha$ with partial quotients in $\{1,2\}$ and irrationality exponent two such that}%
{以 $\Pc$ 表示以下复数构成的域，输入 $k$ 时有原始递归过程给出误差不超过 $2^{-k}$ 的高斯有理数逼近。第 \ref{se:binary} 节的递推指定了一个可计算实数 $\alpha$，其部分商仅取 $1,2$，无理性指数为二，且}
\[
                  \alpha,\qquad \exp(2\pi i\alpha),\qquad F(\alpha)
\]
\Bi{are algebraically independent over $\Pc$. In particular $F(\alpha)$ is a computable transcendental number.}%
{在 $\Pc$ 上代数无关。特别地，$F(\alpha)$ 是可计算的超越数。}
\end{thm}

\Bi{The field property follows by elementary error estimates, using a fixed positive lower bound on the modulus of any fixed nonzero denominator. The field includes the algebraic numbers, $\pi$ and $e$. The recursion uses only integers. It has a universal program evaluator and can be very slow. Its definition makes no reference to the series or to algebraic relations.}%
{四则运算的误差估计给出域的封闭性。除法时，对每个固定的非零分母可以预先固定其模的一个正下界。该域含代数数、$\pi$ 和 $e$。递推仅用整数运算，含有通用程序求值步骤，可能极慢。其定义不涉及本级数或代数关系。}

\subsection{\Bi{Relation to previous results}{与已有工作的关系}}

\Bi{For the particular argument $1/\pi$, Alekseyev \cite{al} proved that convergence implies $\mu(\pi)\le5/2$ and Meiburg \cite{mei} proved sufficiency of the strict inequality. Here $\mu$ is the supremum of exponents $v$ admitting infinitely many reduced approximations $|x-a/q|<q^{-v}$. Dan \cite{dan} treats $t>1$, including the dimension of the divergence set and the occurrence of both behaviours at a critical irrationality exponent. These results concern convergence. We study relations among finite values. Straub's evaluations at real quadratic irrationals \cite{straub} require parity and size conditions. For powers $(3,2)$ neither the required parity nor the strict size inequality in his Theorem 1.1 holds.}%
{对指定自变量 $1/\pi$，Alekseyev \cite{al} 证明了收敛蕴含 $\mu(\pi)\le5/2$，Meiburg \cite{mei} 证明了严格不等式的充分性。此处 $\mu$ 为使 $|x-a/q|<q^{-v}$ 有无穷多个既约解的 $v$ 的上确界。Dan \cite{dan} 处理 $t>1$，包括发散集的维数以及临界无理性指数处两种行为的同时存在。这些工作考察收敛问题。这里研究有限值之间的关系。Straub \cite{straub} 在实二次无理数处的求值有奇偶性和大小条件。幂次 $(3,2)$ 同时不满足其定理 1.1 的奇偶性与严格大小条件。}

\Bi{The exponent-two theorem for $\pi$ reported by OpenAI \cite{pi} and the tail estimates of Casper \cite{cas} are relevant to $S$. Our proofs do not invoke them. Section~\ref{se:original} isolates the role of convergence in a result on all tails, including the full series. Regularity at irrational arguments has a parallel in the study of the Brjuno function by Jaffard and Martin \cite{jm}. Here a polynomial approximation is tested in measure, with no integrability required at neighbouring poles. The convexity argument below develops a proposed proof of the single-pair assertion. The analytic proof uses classical boundary uniqueness \cite{lp}. No claim of priority is made for that consequence.}%
{OpenAI \cite{pi} 报告的圆周率无理性指数为二的结果以及 Casper \cite{cas} 的尾项估计与 $S$ 有关。本文的证明不调用它们。第 \ref{se:original} 节单独说明收敛性在关于全体尾和的命题中起什么作用，其中包括全和。无理点正则性的相关研究可见 Jaffard 和 Martin \cite{jm} 对 Brjuno 函数的分析。本文在测度意义下检验多项式逼近，无需在相邻极点附近可积。下文凸性论证发展了针对单组参数的一个候选证明。复分析证明使用经典边界唯一性定理 \cite{lp}，本文不对这一推论主张优先权。}

\subsection{\Bi{The convergence range}{收敛区域}}\label{se:conv}
\Bi{When $s\le1$ use $\phi_t\ge1$. When $s\le t$, at convergent denominators $q$ of an irrational the corresponding terms are at least $\pi^{-t}q^{t-s}$. Thus outside \eqref{eq:range} the series diverges everywhere for $t>0$. Inside it, choose $0<p\le1$ with $sp>1$ and $tp<1$. Multiplication by $n$ modulo one preserves Lebesgue measure on $[0,1]$. Hence}%
{当 $s\le1$ 时用 $\phi_t\ge1$。当 $s\le t$ 时，对无理数的收敛分数分母 $q$，相应项至少为 $\pi^{-t}q^{t-s}$。因此在 $t>0$ 的范围内，不满足 \eqref{eq:range} 即处处发散。满足时，取 $0<p\le1$ 使 $sp>1$ 且 $tp<1$。模一乘以 $n$ 保持 $[0,1]$ 上的 Lebesgue 测度，故}
\[
 \int_0^1 F_{s,t}^p\dd x\le\zeta(sp)\int_0^1|\sin\pi v|^{-tp}\dd v<\infty
\]
\Bi{by subadditivity, monotone convergence and $|\sin\pi v|\ge2\mnorm v$. This proves almost-everywhere finiteness by periodicity. At $t=0$, interpreting the kernel as one yields the constant $\zeta(s)$ for $s>1$. The singular hypothesis matters.}%
{这里用了次可加性、单调收敛和 $|\sin\pi v|\ge2\mnorm v$。由周期性即得几乎处处有限。若 $t=0$ 时将核解释为一，$s>1$ 时得到常数 $\zeta(s)$，可见奇异性假设的作用。}

\section{\Bi{The square-root threshold by symmetric differences}{从对称差分得到平方根门槛}}\label{se:elementary}

\Bi{Here we take $F=F_{3,2}$. Let $f_n(x)=n^{-3}\phi_2(nx)$, $P_N=\sum_{1\le n\le N}f_n$, $R_N=\sum_{n>N}f_n$, and let $d_N$ be the distance to the nearest fraction of denominator at most $N$. We define the tail directly, even at infinite values. Put $\ddif f(x)=f(x+h)+f(x-h)-2f(x)$.}%
{本节取 $F=F_{3,2}$。令 $f_n(x)=n^{-3}\phi_2(nx)$，$P_N=\sum_{1\le n\le N}f_n$，$R_N=\sum_{n>N}f_n$。记 $d_N$ 为到最近的分母不超过 $N$ 的分数的距离。即使函数值无穷，也直接定义尾和。令 $\ddif f(x)=f(x+h)+f(x-h)-2f(x)$。}

\begin{lem}\label{le:weak}
\Bi{For every integer $N\ge1$ and $K,C>0$, with sets measured on $[0,1]$,}%
{对每个整数 $N\ge1$ 和 $K,C>0$，在 $[0,1]$ 上有}
\begin{equation}\label{eq:weak}
 |\{R_N>K/N\}|\le4/\sqrt K,\qquad |\{d_N>C/N^2\}|\le 2/C .
\end{equation}
\end{lem}
\begin{prf}
\Bi{For $a>0$, invariance under multiplication modulo one gives}%
{对 $a>0$，利用模一乘法保持测度得到}
\[
 \int_0^1\min(1,a\phi_2(nx))\dd x
 \le 2\int_0^\infty\min(1,a/(4v^2))\dd v=2\sqrt a .
\]
\Bi{Bound the first indicator by $\min(1,NR_N/K)$, apply subadditivity of clipping at one to finite sums and use monotone convergence. With $a=N/(Kn^3)$, summation gives the first bound since $\sum_{n>N}n^{-3/2}\le2/\sqrt N$. For fixed $N$ this also implies a.e.\ finiteness of the tail by letting $K$ tend to infinity. Dirichlet gives $1\le q\le N$ with $\mnorm{qx}\le1/N$. On the second bad set this requires $q<N/C$. For each such $q$ the indicated event has measure at most $2/N$.}%
{第一个示性函数不超过 $\min(1,NR_N/K)$。对有限和用截到一的次可加性，再用单调收敛。取 $a=N/(Kn^3)$ 求和，由 $\sum_{n>N}n^{-3/2}\le2/\sqrt N$ 得第一界。固定 $N$，令 $K$ 趋于无穷，即可单独推出尾和几乎处处有限。Dirichlet 逼近给出 $1\le q\le N$ 使 $\mnorm{qx}\le1/N$。在第二个坏集上必有 $q<N/C$。对每个这样的 $q$，上述事件测度至多 $2/N$。}
\end{prf}

\begin{lem}\label{le:peak}
\Bi{Suppose $0<d=d_N(x)\le C/N^2$, $0<\eps\le1/2$ and $(1-\eps)d<h<d$. Then}%
{设 $0<d=d_N(x)\le C/N^2$，$0<\eps\le1/2$，且 $(1-\eps)d<h<d$。则}
\begin{equation}\label{eq:peak}
                         \ddif P_N(x)\ge\frac{1}{2\pi^2\eps^2 C^2 N}.
\end{equation}
\end{lem}
\begin{prf}
\Bi{The classical partial fractions of the cotangent, differentiated off the poles, give}%
{在极点外对余切的经典部分分式展开求导，得到}
\[
                 P_N(y)=\frac1{\pi^2}\sum_{n\le N} n^{-5}
                              \sum_{a\in\Z}(y-a/n)^{-2}.
\]
\Bi{All three evaluation points lie in the same pole-free interval. Each kernel is strictly convex there, and all three positive series converge, so termwise differences are legitimate. For any one nearest occurrence $p/q$, retain only its contribution. In units of $1/(\pi^2q^5d^2)$ it is at least $\eps^{-2}-2\ge1/(2\eps^2)$. Other occurrences of the same pole and ties give nonnegative differences. Finally $q^5d^2\le C^2 N$.}%
{三个取值点位于同一无极点区间。各核在其上严格凸，三处正项级数均收敛，故可逐项取差。任选最近极点的一次出现 $p/q$，只保留这一项。以 $1/(\pi^2q^5d^2)$ 为单位，其贡献至少为 $\eps^{-2}-2\ge1/(2\eps^2)$。重复出现的同一极点与其余并列最近极点给出非负差分。最后用 $q^5d^2\le C^2 N$。}
\end{prf}

\begin{prop}\label{pr:holder}
\Bi{Suppose $E$ is measurable, $F$ is finite there and for each $x\in E$ there are finite $L_x\ge0$ and $r_x>0$ with}%
{设 $E$ 可测，$F$ 在其上有限，且对每个 $x\in E$ 存在有限的 $L_x\ge0$ 与 $r_x>0$，使得}
\begin{equation}\label{eq:holder}
     |F(y)-F(x)|\le L_x\sqrt{|y-x|}\qquad(y\in E,\ |y-x|<r_x).
\end{equation}
\Bi{Then $|E|=0$.}{则 $|E|=0$。}
\end{prop}
\begin{prf}
\Bi{If the measure is positive, restrict to a unit interval of positive intersection and translate by an integer. Choose $K,C$ so the sum of the two bounds in \eqref{eq:weak} is less than $|E|/2$. For each $N$ let $G_N$ be the set satisfying both good inequalities. Every $\bigcup_{N\ge m}(E\cap G_N)$ has measure at least $|E|/2$. Continuity from above gives the same lower bound for the intersection over $m$. Fix a density point $x$ of $E$ in that intersection. In particular $x\in E$ is irrational.}%
{若测度为正，限制在交集为正测度的某一单位区间，再平移整数。取 $K,C$ 使 \eqref{eq:weak} 两个上界之和小于 $|E|/2$。以 $G_N$ 表示同时满足两个好不等式的点集。每个 $\bigcup_{N\ge m}(E\cap G_N)$ 的测度至少为 $|E|/2$，由从上连续性，对 $m$ 取交后仍有同一下界。在此交集中固定一个 $E$ 的密度点 $x$。特别地，$x\in E$ 是无理数。}

\Bi{Now fix $0<\eps\le1/2$ with $1/(2\pi^2\eps^2 C^2)>2K+2L_x\sqrt C$. For the selected unbounded sequence of $N$, $d=d_N(x)$ tends to zero. The interval $((1-\eps)d,(1-\eps/2)d)$ has length $\eps d/2$. The subset where either $x+h$ or $x-h$ misses $E$ has length at most $2|(x-d,x+d)\setminus E|=o(d)$. For all sufficiently large selected $N$ there is thus an $h$ in the interval with both endpoints in $E$ and $h<r_x$. Positivity at the endpoints gives}%
{再固定 $0<\eps\le1/2$ 使 $1/(2\pi^2\eps^2 C^2)>2K+2L_x\sqrt C$。沿选定的无界下标列，$d=d_N(x)$ 趋于零。区间 $((1-\eps)d,(1-\eps/2)d)$ 长为 $\eps d/2$。其中使 $x+h$ 或 $x-h$ 至少一点不属于 $E$ 的部分长度至多为 $2|(x-d,x+d)\setminus E|=o(d)$。因此对足够大的所选 $N$，可在该区间内找到 $h<r_x$ 使两端同属 $E$。利用两端尾和非负得到}
\[
 \ddif P_N(x)\le\ddif F(x)+2R_N(x)
       \le (2L_x\sqrt C+2K)/N ,
\]
\Bi{contradicting \eqref{eq:peak}.}{与 \eqref{eq:peak} 矛盾。}
\end{prf}

\begin{cor}\label{co:single}
\Bi{For every fixed nonzero $Q\in\C[X,Y]$ the finite relation set $Q(x,F(x))=0$ is null. In particular $F(x)$ is transcendental for almost every $x$. The pushforward of Lebesgue measure on $[0,1]$ has no atoms.}%
{对每个固定的非零 $Q\in\C[X,Y]$，满足 $Q(x,F(x))=0$ 的有限值点构成零测集。特别地，几乎处处的 $F(x)$ 是超越数，$[0,1]$ 上 Lebesgue 测度的推前无原子。}
\end{cor}
\begin{prf}
\Bi{Take a nonzero real or imaginary part and induct on the degree in $Y$. Degree zero gives at most finitely many horizontal coordinates. Otherwise the derivative $Q_Y$ is nonzero as a polynomial. All graph zeros where $Q_Y=0$ are handled by induction, including multiple roots and any vertical components. At each remaining zero use the polynomial identity}%
{取非零的实部或虚部，对 $Y$ 的次数归纳。零次时只有有限多个横坐标。否则导数 $Q_Y$ 为非零多项式。在图像上，所有满足 $Q_Y=0$ 的零点已由归纳处理，包括重根和可能的垂直分支。对其余零点，使用多项式恒等式}
\[
 Q(z)-Q(w)=(z_1-w_1)A(z,w)+(z_2-w_2)B(z,w),\qquad B(z,z)=Q_Y(z).
\]
\Bi{This follows by varying one coordinate at a time. In a sufficiently small neighbourhood of the zero, $A$ is bounded and $|B|$ is bounded away from zero for every pair of points. Any two zeros there obey a common Lipschitz slope bound. Shrink to members of a countable plane basis, take measurable graph preimages restricted to zeros, and use Proposition~\ref{pr:holder} on each. Constants in \eqref{eq:holder} may vary between sets. Countability of the polynomials over a fixed countable field now gives \eqref{eq:trdeg} for the single pair $(3,2)$. Taking $Q=Y-a$ treats each finite atom, and infinity has measure zero by Section~\ref{se:conv}.}%
{逐个改变坐标即得此式。在零点的充分小邻域内，对任意两点，$A$ 有界且 $|B|$ 有正下界。因此其中任意两个零点满足同一个 Lipschitz 斜率界。将邻域缩为平面可数基的成员，取图像映射对其中零点集的可测原像，并对每个原像用命题 \ref{pr:holder}。不同集合的 \eqref{eq:holder} 常数可以不同。利用固定可数域上的多项式可数，即得单组 $(3,2)$ 的 \eqref{eq:trdeg}。取 $Q=Y-a$ 排除每个有限原子，无穷值的测度由第 \ref{se:conv} 节为零。}
\end{prf}

\subsection{\Bi{An independent boundary argument}{独立的边界论证}}
\Bi{Put $H(z)=\sum_{n\ge1}n^{-3}\csc^2(\pi nz)$ in the upper half-plane. The identity $|\sin(a+ib)|^2=\sin^2 a+\sinh^2 b$ gives local normal convergence. In every cone $z=u+iv$, $|u-x|\le Bv$, we have}%
{在上半平面令 $H(z)=\sum_{n\ge1}n^{-3}\csc^2(\pi nz)$。由 $|\sin(a+ib)|^2=\sin^2 a+\sinh^2 b$ 得局部正规收敛。在每个锥形区域 $z=u+iv$，$|u-x|\le Bv$ 内，有}
\[
 |\sin(\pi nx)|\le |\sin(\pi nu)|+B\pi nv
                   \le\sqrt{1+B^2}\,|\sin(\pi nz)|.
\]
\Bi{Thus $H$ has angular limit $F(x)$ at every finite point, by dominated convergence. If the relation in Corollary~\ref{co:single} held on a set of positive measure, take an upper half-disc whose diameter meets this set in positive length. The Luzin--Privalov uniqueness theorem \cite{lp} on this rectifiable boundary, then the identity theorem, would give $Q(z,H(z))\equiv0$ in the upper half-plane. But $0<-H(iv)\ll\exp(-2\pi v)$ for $v\ge1$, by the hyperbolic sine formula. Divide by the smallest power of $H$ occurring. Its nonzero polynomial coefficient would tend to zero at $iv$ as $v\to\infty$, an impossibility. This proof does not give Proposition~\ref{pr:holder}.}%
{因此在每个有限值点，由控制收敛，$H$ 的角极限为 $F(x)$。若推论 \ref{co:single} 中的关系在正测集上成立，取一个上半圆盘，使其直径与此集交出正长度。对这一可求长边界应用 Luzin–Privalov 唯一性定理 \cite{lp}，再用恒等定理，则整个上半平面上 $Q(z,H(z))\equiv0$。但由双曲正弦公式，$v\ge1$ 时 $0<-H(iv)\ll\exp(-2\pi v)$。除以出现的最低次 $H$ 幂，对应的非零多项式系数在 $iv$ 处将随 $v\to\infty$ 趋于零，矛盾。该证明不能给出命题 \ref{pr:holder}。}

\section{\Bi{Expansion uniformly over rational centres}{关于有理中心一致的局部展开}}\label{se:profile}

\Bi{Take $t>0$, $s>\max(1,t)$, $d=s-t$ and $c_{s,t}=\pi^{-t}\zeta(s+t)$. Constants below may depend on these two parameters and the indicated derivative order. For integers $j\ge0$,}%
{取 $t>0$，$s>\max(1,t)$，$d=s-t$，$c_{s,t}=\pi^{-t}\zeta(s+t)$。以下常数可以依赖这两个参数和指定的求导阶数。对整数 $j\ge0$，有}
\begin{equation}\label{eq:kernelder}
 |\phi_t^{(j)}(v)|\le C_{t,j}\mnorm v^{-t-j}\qquad(v\notin\Z).
\end{equation}
\Bi{Factor out $v^{-t}$ on $(0,1/2]$ and use the smooth extension of $(v/\sin\pi v)^t$ to zero, then reflect.}%
{在 $(0,1/2]$ 提出因子 $v^{-t}$，用 $(v/\sin\pi v)^t$ 到零点的光滑延拓，再反射即可。}

\begin{lem}\label{le:profile}
\Bi{Fix an integer $L>s$. For each reduced $a/q$, $q\ge2$, there is a polynomial $A_{a,q}$ of degree $<L$ with the following property. For each $0<\eta<1$ there is a function $\omega_\eta(u)\to0$ as $u\downarrow0$, independent of $a,q$, such that on $[u,2u]$, $0<u\le1/64$, except on a set of length $\le\eta u$,}%
{固定整数 $L>s$。对每个既约分数 $a/q$，$q\ge2$，存在次数 $<L$ 的多项式 $A_{a,q}$，具有如下性质。对每个 $0<\eta<1$，有不依赖于 $a,q$ 的函数 $\omega_\eta(u)$，当 $u\downarrow0$ 时趋于零。对 $0<u\le1/64$，在 $[u,2u]$ 中除去长度至多为 $\eta u$ 的集合后，有}
\begin{equation}\label{eq:profile}
 \left|\theta^t q^d\big(F_{s,t}(a/q+\theta/q^2)-A_{a,q}(\theta)\big)-c_{s,t}\right|
             \le \omega_\eta(u).
\end{equation}
\Bi{The same polynomial works at all window sizes.}%
{所有大小的窗口共用同一个多项式。}
\end{lem}

\begin{prf}
\Bi{Write $y=a/q+\theta/q^2$. For $1\le n<q$, put $j_n=q\mnorm{na/q}\ge1$, with each possible value occurring at most twice. Throughout the segment from zero to $\theta$, the distance of $ny$ to the integers is at least $j_n/(2q)$. Subtract the Taylor polynomial at zero of degree $L-1$ in $\theta$ for this part of the series. By \eqref{eq:kernelder} the remainder is at most}%
{令 $y=a/q+\theta/q^2$。对 $1\le n<q$ 令 $j_n=q\mnorm{na/q}\ge1$，每个可能值至多出现两次。在零至 $\theta$ 的整段上，$ny$ 到整数的距离至少为 $j_n/(2q)$。对这部分级数减去关于 $\theta$ 在零处的 $L-1$ 次 Taylor 多项式。由 \eqref{eq:kernelder}，余项绝对值至多为}
\[
 C\theta^L q^{t-L}\sum_{1\le n<q} n^{L-s}j_n^{-t-L}
                           \le C'\theta^L q^{-d}.
\]

\Bi{For $n=\ell q+r$, $\ell\ge1$, $0\le r<q$, let}%
{对 $n=\ell q+r$，$\ell\ge1$，$0\le r<q$，记}
\begin{align*}
 w_r&=(\ell+r/q)^{-s}, & z_r&\equiv ar\pmod q, & v_r&=z_r+(\ell+r/q)\theta,\\
 \psi_q(z)&=q^{-t}\phi_t(z/q), & |z|_q&=\dst(z,q\Z), & D_\ell&=\min_r|v_r|_q .
\end{align*}
\Bi{Choose any integer representatives $z_r$. The block multiplied by $q^d$ is $\sum_r w_r\psi_q(v_r)$. Subtract $B_\ell=\sum_{r\ne0}w_r\psi_q(z_r)$. For fixed $q$ the series $\sum_\ell B_\ell$ converges by $s>1$. Add the constant $q^{-d}\sum_\ell B_\ell$ to the preceding Taylor polynomial to obtain $A_{a,q}$. We claim}%
{$z_r$ 可取任意整数代表元。该块乘以 $q^d$ 后为 $\sum_r w_r\psi_q(v_r)$。减去 $B_\ell=\sum_{r\ne0}w_r\psi_q(z_r)$。对固定 $q$，由 $s>1$ 知 $\sum_\ell B_\ell$ 收敛。把常数 $q^{-d}\sum_\ell B_\ell$ 加到前述 Taylor 多项式上便得到 $A_{a,q}$。下面证明}
\begin{equation}\label{eq:block}
 \left|\sum_r w_r\psi_q(v_r)-B_\ell\right|
               \le C\ell^{-s}(1+D_\ell^{-t}).
\end{equation}

\Bi{The cancellation here matters for $t\le1$. We have $|\psi_q(z)|\ll |z|_q^{-t}$ and $|\psi'_q(z)|\ll |z|_q^{-1-t}$. The $v_r$ have circular spacing at least $1-2u$ on a circle of length $q$. Each unit band in distance contains boundedly many, and at most one has distance below $1/4$. First give the entire block constant weight $\ell^{-s}$. Translate the integer grid by the nearest integer to $\ell\theta$. This permutes the grid, and each $v_r$ lies within $1/2+2u$ of its new grid point. At grid distances $\ge2$ the total unweighted error is $O(\sum_{j\ge2}j^{-1-t})$. The bounded number of remaining terms, omitting the reference zero, cost $O(1+D_\ell^{-t})$.}%
{当 $t\le1$ 时，抵消很重要。有 $|\psi_q(z)|\ll |z|_q^{-t}$ 和 $|\psi'_q(z)|\ll |z|_q^{-1-t}$。各 $v_r$ 在周长 $q$ 的圆上间隔至少为 $1-2u$，距离落入任一单位长区间者个数有界，且距离小于 $1/4$ 者至多一个。先给整块赋相同权重 $\ell^{-s}$。将整数网格平移最接近 $\ell\theta$ 的整数，这只是重排网格。每个 $v_r$ 到新对应格点的距离至多为 $1/2+2u$。格点距离 $\ge2$ 的部分，不计权的总误差为 $O(\sum_{j\ge2}j^{-1-t})$。余下有界项数的贡献，略去参照网格零点后，为 $O(1+D_\ell^{-t})$。}

\Bi{For $|w_r-\ell^{-s}|\le s\ell^{-s-1}$ return to the original indexing. Put $H=1+(\ell+1)\theta$. For $|z_r|_q>2H$ the sum of absolute changes is at most $CH\sum_{j\ge1}j^{-1-t}$. There are at most $4H+1$ other indices. Their values in both lists, omitting the reference zero, sum to at most $C(H+D_\ell^{-t})$ by spacing. Since $H\le3\ell$, this proves \eqref{eq:block}.}%
{对剩余权重 $|w_r-\ell^{-s}|\le s\ell^{-s-1}$ 回到原来的对应。令 $H=1+(\ell+1)\theta$。在 $|z_r|_q>2H$ 处，绝对变化之和至多为 $CH\sum_{j\ge1}j^{-1-t}$。其余指标至多有 $4H+1$ 个。由间隔条件，它们在两列中的值略去参照零点后合计至多为 $C(H+D_\ell^{-t})$。因 $H\le3\ell$，得到 \eqref{eq:block}。}

\Bi{Let $J=\lfloor1/(8u)\rfloor$. For $\ell\le J$ the shift is $<1/2$. The change from $r\ne0$ is at most $C\ell^{-s}(\ell+1)\theta\le C'\ell^{-s}$ by the derivative bound. The terms with $r=0$ give}%
{令 $J=\lfloor1/(8u)\rfloor$。当 $\ell\le J$ 时，位移 $<1/2$。由导数界，$r\ne0$ 部分变化至多为 $C\ell^{-s}(\ell+1)\theta\le C'\ell^{-s}$。而 $r=0$ 的各项给出}
\[
 \theta^t\sum_{\ell\le J}\ell^{-s}\psi_q(\ell\theta)
 =\pi^{-t}\sum_{\ell\le J}\ell^{-s-t}
       \left(\frac{\pi\ell\theta/q}{\sin(\pi\ell\theta/q)}\right)^t .
\]
\Bi{Its difference from $c_{s,t}$ is at most $C(\sum_{\ell>J}\ell^{-s-t}+u^2\sum_{\ell\le J}\ell^{2-s-t})$, tending uniformly to zero.}%
{与 $c_{s,t}$ 之差的绝对值至多为 $C(\sum_{\ell>J}\ell^{-s-t}+u^2\sum_{\ell\le J}\ell^{2-s-t})$，一致趋于零。}

\Bi{On $[u,2u]$ use normalized Lebesgue measure $\PP_u$. For $\ell>J$ and $0<\rho\le1$,}%
{在 $[u,2u]$ 上用归一化 Lebesgue 测度 $\PP_u$。对 $\ell>J$ 和 $0<\rho\le1$，有}
\begin{equation}\label{eq:smallD}
                         \PP_u(D_\ell<\rho)\le C_0\rho
\end{equation}
\Bi{with an absolute constant. Indeed each candidate integer $kq-z_r$ belongs to $[\ell u-\rho,2(\ell+1)u+\rho]$ and uniquely specifies $(k,r)$. There are at most $\ell u+2u+2\rho+1$ choices, each costing length at most $2\rho/\ell$, and $\ell u>1/8$. Choose $p$ as in Section~\ref{se:conv}. Integration of \eqref{eq:smallD} bounds $\mathbb E_u D_\ell^{-tp}$ uniformly. By subadditivity and monotone convergence,}%
{其中常数绝对。每个候选整数 $kq-z_r$ 属于 $[\ell u-\rho,2(\ell+1)u+\rho]$，且唯一确定 $(k,r)$。选择数至多为 $\ell u+2u+2\rho+1$，每个对应长度至多为 $2\rho/\ell$，且 $\ell u>1/8$。按第 \ref{se:conv} 节选 $p$。由 \eqref{eq:smallD} 积分可得 $\mathbb E_u D_\ell^{-tp}$ 一致有界。利用次可加性和单调收敛，}
\[
 \mathbb E_u\left(\sum_{\ell>J}\ell^{-s}(1+D_\ell^{-t})\right)^p
          \le C_p\sum_{\ell>J}\ell^{-sp}\le C'_p J^{1-sp}.
\]
\Bi{Markov's inequality bounds the contribution of this tail to \eqref{eq:profile} by $C_p(2u)^t\eta^{-1/p}J^{1/p-s}$ off a set of length $\eta u$ at most. This tends to zero, as do the $O(u^t)$ error from the first $J$ blocks and the $O(u^{L+t})$ Taylor error.}%
{用 Markov 不等式，除去至多 $\eta u$ 的长度，\eqref{eq:profile} 中尾部贡献至多为 $C_p(2u)^t\eta^{-1/p}J^{1/p-s}$。此界趋于零，前 $J$ 块的 $O(u^t)$ 误差和 Taylor 余项 $O(u^{L+t})$ 也趋于零。}
\end{prf}

\subsection{\Bi{Comparing two window sizes}{比较两种窗口大小}}

\Bi{We use an interpolation observation. Polynomials of a fixed degree bound that are bounded by $M$ on a subset of length $\ge l>0$ of a fixed compact interval have coefficients bounded in terms of these data. If the degree is at most $D$, select $D+1$ points successively, deleting a radius $l/(4D+4)$ about each point. The denominators in the Lagrange formula are then bounded away from zero. In particular convergence in measure to a constant on one interval implies uniform convergence to that constant on any fixed compact interval for these polynomials.}%
{用到如下插值事实。次数有统一上界的多项式，若在固定紧区间内长度至少为 $l>0$ 的某子集上绝对值不超过 $M$，则各系数有仅依赖这些数据的上界。次数至多为 $D$ 时，逐次选取 $D+1$ 个点，每次删去该点半径 $l/(4D+4)$ 的邻域，Lagrange 公式中的分母便一致远离零。因此这类多项式在某区间上依测度收敛到常数，就在任意固定紧区间上一致收敛到该常数。}

\begin{prf}[\Bi{Proof of Theorem \ref{th:main}}{定理 \ref{th:main} 的证明}]
\Bi{Choose a counterexample of least total degree in $Y$, with a positive-measure relation set $E$. Degree zero is impossible by isolation of analytic zeros. Drop unused variables. For every remaining variable, $P_i=\partial_{Y_i}P$ is nonzero as a polynomial with analytic coefficients. Its zeros on the graph form a null set by minimality. We can therefore choose an irrational density point $x_0\in E$ at which all $P_i(x_0,\mathbf F(x_0))\ne0$ and every $F_i$ is approximately continuous. Here $\mathbf F=(F_i)_i$. The last property holds almost everywhere by differentiation of the bounded functions $\arctan F_i$ at finite points.}%
{若有反例，取关于 $Y$ 总次数最小者，令 $E$ 为其正测度关系集。由解析函数零点的孤立性，次数不可能为零。去掉未使用的变量。对每个余下变量，$P_i=\partial_{Y_i}P$ 作为解析系数多项式非零。由最小性，其在图像上的零点构成零测集。因此可取属于 $E$ 的无理密度点 $x_0$，使所有 $P_i(x_0,\mathbf F(x_0))\ne0$ 且各 $F_i$ 近似连续。其中 $\mathbf F=(F_i)_i$。最后一个性质几乎处处成立，只需在有限值点对有界函数 $\arctan F_i$ 使用 Lebesgue 微分定理。}

\Bi{Order the pairs by increasing $d_i=s_i-t_i$, breaking ties by decreasing $t_i$. Denote the unique first index by $*$. Along reduced approximations $|x_0-a/q|<q^{-2}$ with $q\to\infty$, use Lemma~\ref{le:profile} with a common integer $L>\max_i s_i$. Put}%
{按 $d_i=s_i-t_i$ 从小到大排列，若相同则按 $t_i$ 从大到小排列。记唯一的首项下标为 $*$。沿着 $q\to\infty$ 的既约逼近 $|x_0-a/q|<q^{-2}$，用共同的整数 $L>\max_i s_i$ 应用引理 \ref{le:profile}。令}
\[
 y=a/q+\theta/q^2,\quad \mathbf A_q=(A_{a,q,i})_i,\quad
 \delta_i=F_i(y)-A_{a,q,i}(\theta).
\]
\Bi{For each fixed $0<u\le1/64$ the proportion of $[u,2u]$ with $y\in E$ tends to one. Also $\mathbf F(y)\to\mathbf F(x_0)$ in measure there. Indeed the image interval has length $u/q^2$ and lies within distance $2/q^2$ of $x_0$. The lemma with arbitrarily small fixed $\eta$ implies $\delta_i\to0$ in measure at each fixed $u$. Interpolation on the fixed window $[1/64,1/32]$ thus gives $\mathbf A_q\to\mathbf F(x_0)$ uniformly on $[0,1/32]$.}%
{对每个固定 $0<u\le1/64$，在 $[u,2u]$ 上使 $y\in E$ 的比例趋于一，且 $\mathbf F(y)$ 依测度趋于 $\mathbf F(x_0)$。这是因为像区间长 $u/q^2$，到 $x_0$ 的距离不超过 $2/q^2$。在引理中取任意小的固定 $\eta$，得每个固定 $u$ 上 $\delta_i$ 依测度趋于零。于是用固定窗口 $[1/64,1/32]$ 上的插值可知，$\mathbf A_q$ 在 $[0,1/32]$ 上一致收敛到 $\mathbf F(x_0)$。}

\Bi{Replace the coefficients of $P$ by Taylor polynomials at $x_0$ of degree $D$ with $2(D+1)>d_*$. Call the result $P^0$. The substitution error on the compact range just obtained is $o(q^{-d_*})$ uniformly. Thus}%
{将 $P$ 各系数换成 $x_0$ 处的 $D$ 次 Taylor 多项式，取 $2(D+1)>d_*$，所得记为 $P^0$。在刚得到的紧范围内，替换误差一致为 $o(q^{-d_*})$。于是}
\[
                  T_q(\theta)=q^{d_*}P^0(y,\mathbf A_q(\theta))
\]
\Bi{is a polynomial in $\theta$ of bounded degree. For fixed $u$ take $\eta=1/(8m)$ in the lemma for each component. On the intersection of the good sets with $y\in E$, of length at least $3u/4$ for all sufficiently large $q$ along this sequence, Taylor expansion in $Y$ gives}%
{是关于 $\theta$ 的次数一致有界的多项式。固定 $u$，对各分量在引理中取 $\eta=1/(8m)$。沿此序列充分大的 $q$，各好集再与 $y\in E$ 取交，长度至少为 $3u/4$。在此交集上对 $Y$ 展开得}
\begin{equation}\label{eq:linear}
 T_q(\theta)=-\sum_i P_i(x_0,\mathbf F(x_0))q^{d_*}\delta_i+o_u(1).
\end{equation}
\Bi{The error is uniform on that intersection. Indeed $|\delta_i|\le C_u q^{-d_i}$, the scaled quadratic error is $O_u(q^{-d_*})$, and the derivatives at $(y,\mathbf A_q)$ converge uniformly to the displayed constants.}%
{交集上的误差一致。这是由于 $|\delta_i|\le C_u q^{-d_i}$，缩放后的二次误差为 $O_u(q^{-d_*})$，而 $(y,\mathbf A_q)$ 处的偏导一致收敛到式中的常数。}

\Bi{First use $u=1/64$. Interpolation gives a single bound for $|T_q|$ on $[0,1/32]$ for all large $q$. Now choose any smaller fixed $u$. Multiply \eqref{eq:linear} by $\theta^{t_*}$. Terms with $d_i>d_*$ vanish as $q\to\infty$ for fixed $u$. Terms with $d_i=d_*$ and $i\ne *$ are $O(u^{t_*-t_i})$ as $u\downarrow0$, by \eqref{eq:profile}. The left side is $O(u^{t_*})$. Taking first $q\to\infty$ in the bounds, then $u\downarrow0$, forces $P_*(x_0,\mathbf F(x_0))c_{s_*,t_*}=0$, a contradiction. We never require a rate in the density theorem. A countable union over nonzero polynomials over $k$ gives \eqref{eq:trdeg}.}%
{先用 $u=1/64$。插值给出对一切充分大的 $q$ 都适用的 $[0,1/32]$ 上 $|T_q|$ 的统一界。再取任意更小的固定 $u$，将 \eqref{eq:linear} 乘以 $\theta^{t_*}$。对 $d_i>d_*$，固定 $u$ 令 $q\to\infty$ 后相应项消失。对 $d_i=d_*$ 且 $i\ne *$，由 \eqref{eq:profile}，当 $u\downarrow0$ 时相应项为 $O(u^{t_*-t_i})$。左边为 $O(u^{t_*})$。对这些界先令 $q\to\infty$，再令 $u\downarrow0$，得到 $P_*(x_0,\mathbf F(x_0))c_{s_*,t_*}=0$，矛盾。这里无需密度定理中的速率。对 $k$ 上非零多项式取可数并即得 \eqref{eq:trdeg}。}
\end{prf}

\begin{prf}[\Bi{Proof of Theorem \ref{th:reg}, part 2}{定理 \ref{th:reg} 第二部分的证明}]
\Bi{At the density point $x_0$ use the same approximations and take $r=2/q^2$. If $U_r$ is the proposed approximant, $q^d(U_r(y)-A_{a,q}(\theta))$ is bounded on a fixed fraction of the first window, by Lemma~\ref{le:profile} with $\eta=1/4$. Interpolation bounds this polynomial down to $\theta=0$. On any smaller fixed window the exceptional length in $\theta$ from the approximation and density hypotheses is $o(1)$ as $q\to\infty$. Hence somewhere the polynomial must be within $2^bM$ of $\theta^{-t}(c_{s,t}+O(\omega_\eta(u)))$. For $u$ sufficiently small this is impossible. Taylor polynomials of a function of the stated regularity would give the prohibited approximation.}%
{在密度点 $x_0$ 使用同样的逼近并取 $r=2/q^2$。若有题设的逼近多项式 $U_r$，在引理 \ref{le:profile} 中取 $\eta=1/4$，则 $q^d(U_r(y)-A_{a,q}(\theta))$ 在第一个窗口内固定正比例的集合上有界。由插值，此多项式一直到 $\theta=0$ 均有统一界。对每个更小的固定窗口，当 $q\to\infty$ 时，逼近和密度假设带来的 $\theta$ 例外长度为 $o(1)$。因此至少在一点，该多项式与 $\theta^{-t}(c_{s,t}+O(\omega_\eta(u)))$ 之差的绝对值不超过 $2^b M$。当 $u$ 足够小时这不可能。所述正则性函数的 Taylor 多项式将给出这种被排除的逼近。}
\end{prf}

\section{\Bi{Extension on large compact sets}{在大测度紧集上的延拓}}\label{se:extension}
\Bi{For $0<c\le1/4$ and $\delta\ge0$ put}%
{对 $0<c\le1/4$ 和 $\delta\ge0$，令}
\[
 K(c,\delta)=\{x\in[0,1]:\mnorm{nx}\ge c n^{-1-\delta}
                    \quad\forall n\ge1\}.
\]
\Bi{This set is closed. For $\delta>0$ a union bound gives}%
{这是闭集。对 $\delta>0$，由次可加性有}
\begin{equation}\label{eq:mass}
             |[0,1]\setminus K(c,\delta)|
              \le 2c\zeta(1+\delta)\le2c(1+1/\delta).
\end{equation}
\begin{prf}[\Bi{Proof of Theorem \ref{th:reg}, part 1}{定理 \ref{th:reg} 第一部分的证明}]
\Bi{Write $K=K(c,\delta)$ and $f_n(x)=n^{-s}\phi_t(nx)$. Constants may depend on $s,t,c,\delta,\gamma$ and derivative order. In a block $M\le n<2M$, for $x\in K$, the residues $nx$ modulo one are separated from each other and from zero by at least $\rho=c(2M)^{-1-\delta}$. Rank the points on each half of the circle to get}%
{写 $K=K(c,\delta)$，$f_n(x)=n^{-s}\phi_t(nx)$。常数可依赖 $s,t,c,\delta,\gamma$ 及求导阶数。对 $x\in K$，在块 $M\le n<2M$ 内，各 $nx$ 的模一剩余彼此之间以及与零的间隔至少为 $\rho=c(2M)^{-1-\delta}$。在两个半圆上分别按距离排序可得}
\begin{equation}\label{eq:rank}
 \sum_{M\le n<2M}\mnorm{nx}^{-v}\le2\rho^{-v}\zeta(v)
                   \qquad (v>1).
\end{equation}
\Bi{For $v=1$ replace $\zeta(v)$ by $1+\log(2M)$. By \eqref{eq:kernelder}, for $j\ge1$, or for $j=0$ and $t>1$,}%
{$v=1$ 时以 $1+\log(2M)$ 替代 $\zeta(v)$。由 \eqref{eq:kernelder}，若 $j\ge1$ 或者 $j=0$ 且 $t>1$，则}
\begin{equation}\label{eq:jets}
 \sum_{M\le n<2M}|f_n^{(j)}(x)|\le C_j M^{2j-d+\delta(t+j)}.
\end{equation}
\Bi{For $j=0,t=1$ add a logarithmic factor. The bound still holds for the sum of suprema over segments of length at most $\rho/(4M)$ starting at $x$, with enlarged constants, as the distances decrease by at most a factor two.}%
{当 $j=0,t=1$ 时多一个对数因子。若将各项换成在从 $x$ 出发、长度至多 $\rho/(4M)$ 的线段上的上确界，放大常数后仍有此界，因为各距离至多缩小一半。}

\say{The integrable singularity.}{可积奇点。}
\Bi{When $0<t<1$ subtract the finite constant $m_t=\int_0^1\phi_t(v)\dd v$ in order zero. For any $x\in K$, the count in any circle interval for a segment of at most $2M$ consecutive multiples of $x$ differs from length times sample size by at most $CM^\delta\log(2M)$. Indeed a block of a convergent denominator $q_i$ is a translated grid perturbed by at most $1/q_i$, with bounded counting error. Greedily decompose the sample size starting at the largest denominator not exceeding it, skipping a repeated initial one. The number of blocks of size $q_i$ is at most $q_{i+1}/q_i\le c^{-1}q_i^\delta$ by the definition of $K$ and the convergent inequality. There are $O(\log(2M))$ levels by Fibonacci growth.}%
{当 $0<t<1$ 时在零阶减去有限常数 $m_t=\int_0^1\phi_t(v)\dd v$。对任意 $x\in K$，任意不超过 $2M$ 个连续倍数在任意圆周区间中的计数，与区间长度乘样本数的差至多为 $CM^\delta\log(2M)$。事实上，长度为收敛分数分母 $q_i$ 的一块是平移网格，各点扰动至多为 $1/q_i$，故计数误差有界。从不超过样本数的最大分母起贪心分解，跳过初始的重复分母一。由 $K$ 的定义与收敛分数不等式，长度 $q_i$ 的块至多有 $q_{i+1}/q_i\le c^{-1}q_i^\delta$ 个。由 Fibonacci 增长，层数为 $O(\log(2M))$。}

\Bi{Cap the kernel at $\phi_t(\rho)$, which leaves the samples on the block unchanged. The change in its mean is $O(\rho^{1-t})$ and the capped function has variation $O(\rho^{-t})$. Integrate the counting bound over the level sets of the capped kernel and sum by parts against $n^{-s}$. This gives}%
{把核截到 $\phi_t(\rho)$，块内样本值不变。均值改变 $O(\rho^{1-t})$，截断核的变差为 $O(\rho^{-t})$。沿截断核的上水平集积分上述计数界，再对权重 $n^{-s}$ 分部求和，得到}
\begin{align}
 \left|\sum_{M\le n<2M} n^{-s}(\phi_t(nx)-m_t)\right|
 &\le CM^{-s}\big(M\rho^{1-t}+\rho^{-t}M^\delta\log(2M)\big)\notag\\
 &\le C'M^{-d+\delta(t+1)}\log(2M).\label{eq:center}
\end{align}
\Bi{This also holds for every initial part of the block. The mean cancels exactly when taking differences.}%
{同一估计对块的任意前段成立。取差时均值正好抵消。}

\say{Compatible derivatives.}{各阶导数的相容性。}
\Bi{Let $k=\lfloor\gamma\rfloor$. Choose $\delta>0$ small enough that, with $\eta=\delta(t+k+2)$,}%
{令 $k=\lfloor\gamma\rfloor$。取足够小的 $\delta>0$，令 $\eta=\delta(t+k+2)$，使得}
\[
                        d-\eta>(2+\delta)\gamma .
\]
\Bi{Absorbing logarithms into $O_\delta(M^\delta)$, the dyadic sums of the derivatives of orders $0\le j\le k$ converge uniformly on $K$, by \eqref{eq:jets} and \eqref{eq:center}, adding back the constant series when necessary. Denote their sums by $J_j$, with $J_0=F_{s,t}$. For $x,y\in K$ with $h=|x-y|$ small, split the blocks at a power of two $Q\asymp h^{-1/(2+\delta)}$ chosen small enough that $h\le\rho/(4M)$ for every block $M<Q$.}%
{将对数因子吸收到 $O_\delta(M^\delta)$ 中。由 \eqref{eq:jets} 与 \eqref{eq:center}，必要时加回常数级数，$0\le j\le k$ 阶导数的二进分块和在 $K$ 上一致收敛。记各和为 $J_j$，其中 $J_0=F_{s,t}$。对 $x,y\in K$，当 $h=|x-y|$ 很小时，选二的幂 $Q\asymp h^{-1/(2+\delta)}$ 分割各块，常数取小到使每块 $M<Q$ 都满足 $h\le\rho/(4M)$。}

\Bi{For $0\le j\le k$ consider}%
{对 $0\le j\le k$ 考察}
\begin{equation}\label{eq:whitney}
 J_j(y)-\sum_{\ell=j}^k J_\ell(x)\frac{(y-x)^{\ell-j}}{(\ell-j)!}.
\end{equation}
\Bi{For $M<Q$ use Taylor's formula term by term. The total error is at most}%
{对 $M<Q$ 逐项用 Taylor 公式，总误差至多为}
\[
 Ch^{k+1-j}\sum_{\substack{M<Q\\M=2^a,\ a\ge0}} M^{2(k+1)-d+\eta}
 \le C'h^{k+1-j}Q^{(2+\delta)(k+1-\gamma)}
 \le C''h^{\gamma-j}.
\]
\Bi{The comparison exponent is positive and strictly larger than $2(k+1)-d+\eta$. For $M\ge Q$, each order $j\le\ell\le k$ contributes at most $Ch^{\ell-j}Q^{2\ell-d+\eta}\le C'h^{\gamma-j}$, using centering in order zero for $t<1$. Thus \eqref{eq:whitney} is $O(h^{\gamma-j})$. Boundedness suffices for large $h$. Choose $c$ by \eqref{eq:mass}.}%
{比较指数为正且严格大于 $2(k+1)-d+\eta$。对 $M\ge Q$，每阶 $j\le\ell\le k$ 的贡献至多为 $Ch^{\ell-j}Q^{2\ell-d+\eta}\le C'h^{\gamma-j}$，其中 $t<1$ 时对零阶使用中心化。因此 \eqref{eq:whitney} 为 $O(h^{\gamma-j})$。当 $h$ 大时只需有界性。按 \eqref{eq:mass} 选择 $c$。}

\say{Filling the gaps.}{填补间隙。}
\Bi{On each bounded gap of $K$ match all derivatives through order $k$ at both endpoints by Hermite interpolation of degree $\le2k+1$. For a gap of length $l$, subtract the Taylor polynomial at one endpoint and rescale to the unit interval. The remaining endpoint derivatives in the rescaled variable are $O(l^\gamma)$ by \eqref{eq:whitney}. By finite dimensionality the same bound holds throughout the unit interval through order $k+1$. This applies from either endpoint. Scaling back gives a uniform $(\gamma-k)$-H\"older bound for the top derivative within gaps. Across gaps use the intervening endpoints and the bound on $K$.}%
{在 $K$ 的每个有界间隙上用次数至多 $2k+1$ 的 Hermite 插值匹配两端至 $k$ 阶的所有导数。设间隙长 $l$，减去一端的 Taylor 多项式再缩放到单位区间。由 \eqref{eq:whitney}，剩余的端点导数在新变量下为 $O(l^\gamma)$。由有限维性，整个单位区间上至 $k+1$ 阶均有同样的界。两端都可作为出发点。缩放回去，最高阶导数在各间隙内有一致的 $(\gamma-k)$ 阶 Hölder 界。跨间隙时经由中间的端点使用 $K$ 上的界。}

\Bi{At distance $h\le l$ from a matching endpoint the Taylor error in order $j$ is at most $Cl^{\gamma-k-1}h^{k+1-j}\le Ch^{\gamma-j}$, since the residual vanishes there through order $k$. For any exterior point in $K$, translation of the Taylor polynomial through the intervening endpoint using \eqref{eq:whitney} gives the same estimate at the full distance. These estimates verify differentiability through order $k$ on $K$. On the exterior rays extend by endpoint Taylor polynomials, then use a smooth cutoff equal to one on $[0,1]$.}%
{距匹配端点 $h\le l$ 处，因剩余多项式在该端点至 $k$ 阶均为零，$j$ 阶 Taylor 误差至多为 $Cl^{\gamma-k-1}h^{k+1-j}\le Ch^{\gamma-j}$。若出发点为间隙外的任意 $K$ 中点，经中间端点用 \eqref{eq:whitney} 平移 Taylor 多项式，以全距离计仍得此估计。这就验证了在 $K$ 上至 $k$ 阶的可微性。两侧无界射线上用端点 Taylor 多项式延拓，再乘以在 $[0,1]$ 上为一的光滑截断函数。}
\end{prf}

\begin{cor}\label{co:sob}
\Bi{The finite coincidence set of $F$ with any fixed a.e.\ approximately differentiable function is null. This includes locally BV and $W^{1,p}_{\rm loc}$ functions, $1\le p\le\infty$. The same holds in the fractional Slobodeckij class $W^{a,p}_{\rm loc}$ for $1/2\le a<1$, $1\le p<\infty$. For $0<a<1/2$ there are compactly supported examples in $W^{a,p}$ agreeing with $F$ on sets of arbitrarily large measure in $[0,1]$.}%
{$F$ 与任一固定的几乎处处近似可微函数的有限重合集为零测集。这包括局部有界变差函数和 $W^{1,p}_{\rm loc}$ 函数，$1\le p\le\infty$。对 Slobodeckij 意义下的分数阶空间 $W^{a,p}_{\rm loc}$，在 $1/2\le a<1$，$1\le p<\infty$ 时同样成立。对 $0<a<1/2$，存在紧支撑的 $W^{a,p}$ 函数，在 $[0,1]$ 中测度任意接近一的集合上与 $F$ 重合。}
\end{cor}
\begin{prf}
\Bi{At a density point of coincidence and approximate differentiability the linear approximation has error at most $r$ off a set of length $o(r)$ in the ball of radius $r$. Use Theorem~\ref{th:reg}. In dimension one BV functions have a.e.\ differentiable representatives and first-order Sobolev functions have locally absolutely continuous representatives. Null modifications have no effect. In the fractional case Fubini gives local integrability in $y$ of $|g(y)-g(x)|^p/|y-x|^{1+ap}$ at almost every $x$. The measure where $|y-x|<r$ and $|g(y)-g(x)|>r^a$ is bounded by $r$ times its integral over the ball, hence is $o(r)$. For the converse integrate the H\"older bound with $a<\gamma<1/2$.}%
{取重合集的密度点，同时要求在该点近似可微。半径 $r$ 的球内，除去长度 $o(r)$ 的集合后，线性逼近误差不超过 $r$。应用定理 \ref{th:reg} 即可。在一维，有界变差函数有几乎处处可微的代表元，一阶 Sobolev 函数有局部绝对连续代表元。零测修改不影响结论。分数阶情形由 Fubini 定理，对几乎所有 $x$，$|g(y)-g(x)|^p/|y-x|^{1+ap}$ 关于 $y$ 局部可积。使 $|y-x|<r$ 且 $|g(y)-g(x)|>r^a$ 的集合测度不超过 $r$ 乘以此函数在球上的积分，故为 $o(r)$。反向取 $a<\gamma<1/2$，直接积分 Hölder 界。}
\end{prf}

\section{\Bi{A continued fraction with two allowed digits}{只用两个数字的连分数}}\label{se:binary}

\subsection{\Bi{Definition by integer recursion}{整数递推定义}}
\Bi{Here is the promised real number. Registers $R_0,R_1,\ldots$ hold natural numbers. Decode $z\ge0$ as $(a,b)$ by $z+1=2^a(2b+1)$. Program number $4z+i$ is defined by this table.}%
{下面给出定理 \ref{th:binary} 所指的实数。寄存器 $R_0,R_1,\ldots$ 存放自然数。以 $z+1=2^a(2b+1)$ 将 $z\ge0$ 解码为 $(a,b)$。编号 $4z+i$ 的程序按下表定义。}
\begin{center}\Body
\begin{tabular}{cl}
\toprule
$i$ & \Bi{Instruction}{指令}\\ \midrule
0&\Bi{Set $R_z$ to zero.}{将 $R_z$ 置零。}\\
1&\Bi{Set $R_a$ to $R_b+1$.}{将 $R_a$ 置为 $R_b+1$。}\\
2&\Bi{Run program $a$, then program $b$.}{先运行程序 $a$，再运行程序 $b$。}\\
3&\Bi{Run program $b$ exactly the initial $R_a$ times.}{将程序 $b$ 运行恰好 $R_a$ 初值次。}\\
\bottomrule
\end{tabular}
\end{center}
\Bi{Every subprogram has smaller index. Each invocation of a loop uses the count at entry, so all evaluations terminate. Put the input in $R_0$ and initialize all other registers to zero. The output is the final value of $R_0$ modulo two. These bounded-loop programs include every primitive recursive bit function \cite{mr}. Indeed one can copy by zeroing a fresh register and repeatedly incrementing it. Composition uses fresh registers. For primitive recursion store the base value and a counter starting at zero. Iterate the step program on copies of these and the fixed arguments, replace the value by the output and increment the counter. Temporary registers can be cleared at each call.}%
{每个子程序编号都更小。每次进入循环时固定次数，故所有求值都终止。输入放入 $R_0$，其余寄存器置零。以最后 $R_0$ 模二的余数作为输出位。这些有界循环程序覆盖所有原始递归的二值函数 \cite{mr}。事实上，可将新寄存器清零后反复加一来复制。复合时用新的寄存器。对于原始递归，存储初值并用一个从零开始的计数器。将二者和固定参数复制给步进程序，迭代时把输出存回并让计数器加一。每次调用前可清除临时寄存器。}

\Bi{Start with an empty word. At stage $j=1,2,\ldots$, run program $v_2(j)$, the exponent of two in $j$. Its input in binary is a leading one followed by the old word with digits $1,2$ encoded by bits $0,1$. For its output $e_j$, append}%
{从空字开始。在第 $j=1,2,\ldots$ 步运行程序 $v_2(j)$，编号即 $j$ 中二的指数。输入的二进展开由一个前导一和旧字的编码组成，旧字中的数字 $1,2$ 分别编码为位 $0,1$。设输出为 $e_j$，在旧字末尾添加}
\begin{equation}\label{eq:word}
                           1^j\ (1+e_j)\ 1^j ,
\end{equation}
\Bi{where powers indicate repetition. Define $\alpha$ by the resulting infinite simple continued fraction with integer part zero. The length before stage $j$ is $j^2-1$. Thus $j$ can be recovered by primitive recursion from the word, and every primitive recursive rule prescribing the middle bit from the old word is followed at infinitely many stages. The convergent intervals give a computable modulus for $\alpha$. Only termination of this universal recursion is asserted, with no feasible time guarantee.}%
{其中幂表示重复。用所得无限简单连分数定义 $\alpha$，整数部分为零。第 $j$ 步前长度为 $j^2-1$，故能从旧字用原始递归恢复 $j$。每条从旧字指定中间一位的原始递归规则，都在无穷多个阶段得到遵循。收敛分数区间给出 $\alpha$ 的可计算误差控制。这里仅断言通用递推会终止，不保证运行时间切实可行。}

\subsection{\Bi{Uniform estimates on the alphabet}{有限数字集上的一致估计}}
\Bi{Suppose all partial quotients after the integer part are bounded by $D$, and put $B=D+2$. For $q_i\le n<q_{i+1}$, the best approximation property gives $\mnorm{nx}\ge\mnorm{q_ix}>1/(q_i+q_{i+1})\ge1/(Bn)$, taking the later of repeated denominators. This and Dirichlet imply $\mu(x)=2$. For $f_n=n^{-3}\phi_2(nx)$ we have $|f'_n(x)|\le(\pi/4)n^{-2}\mnorm{nx}^{-3}$. Use \eqref{eq:rank} with $\rho=1/(2BM)$ and $\zeta(2),\zeta(3)<2$. The block bounds for values and absolute derivatives are $4B^2/M$ and $32B^3M$. Dyadic summation gives}%
{假设整数部分以后的部分商均不超过 $D$，令 $B=D+2$。若 $q_i\le n<q_{i+1}$，由最佳逼近性质，$\mnorm{nx}\ge\mnorm{q_ix}>1/(q_i+q_{i+1})\ge1/(Bn)$，分母重复时取靠后者。结合 Dirichlet 逼近得 $\mu(x)=2$。对 $f_n=n^{-3}\phi_2(nx)$ 有 $|f'_n(x)|\le(\pi/4)n^{-2}\mnorm{nx}^{-3}$。在 \eqref{eq:rank} 中取 $\rho=1/(2BM)$，用 $\zeta(2),\zeta(3)<2$。各块的函数值和导数绝对值之和分别不超过 $4B^2/M$ 与 $32B^3M$。二进求和给出}
\begin{equation}\label{eq:bound}
 \sum_{n\ge M} f_n(x)\le 8B^2/M,\qquad
 \sum_{1\le n<X}|f'_n(x)|\le64B^3 X \qquad (M,X\ge1).
\end{equation}
\Bi{For $x,y$ in this alphabet sharing a prefix of convergent denominator $q$,}%
{若这样的 $x,y$ 具有相同前缀，末个共同指定的收敛分数分母为 $q$，则}
\begin{equation}\label{eq:cont}
                      |F(x)-F(y)|\le(128B^3+16B^2)/q.
\end{equation}
\Bi{Indeed the continued fraction interval has Farey-neighbour endpoints. Its length is at most $q^{-2}$ and its interior contains no pole of denominator $<q$. Bound the derivatives of the convex terms there by the sum of their endpoint magnitudes at $x,y$. Bound both tails by \eqref{eq:bound}.}%
{事实上，连分数区间两端为 Farey 邻项，长度至多 $q^{-2}$，内部没有分母 $<q$ 的极点。在 $x,y$ 之间，对各凸项的导数用它在 $x,y$ 处的绝对值之和控制。两个尾部都由 \eqref{eq:bound} 控制。}

\subsection{\Bi{The effect of changing one digit}{改变一个部分商的影响}}
\Bi{Put $\ph=(1+\sqrt5)/2$, $\beta=1/\ph$, $W=\sqrt5$. For a prefix with convergent $p/q$ and previous convergent $p'/q'$, compare}%
{记 $\ph=(1+\sqrt5)/2$，$\beta=1/\ph$，$W=\sqrt5$。给定前缀，末两个收敛分数依次为 $p'/q'$ 与 $p/q$。比较}
\[
               x_T=\frac{pT+p'}{qT+q'},\qquad T=\ph,\ \ph+1 .
\]
\Bi{Their next digits are one and two respectively, followed by ones. Take any sequence of prefixes over $\{1,2\}$ ending in runs of ones of lengths tending to infinity. By reversing the digits, $\gamma=q'/q\to\beta$, and $q\to\infty$. For $u\in\Z[\ph]$ let $N(u)$ be its signed quadratic norm.}%
{两者下一位分别为一和二，此后都是一。任取一列仅用 $\{1,2\}$ 的前缀，末尾连续一的长度趋于无穷。逆序读部分商即知 $\gamma=q'/q\to\beta$，且 $q\to\infty$。对 $u\in\Z[\ph]$ 以 $N(u)$ 表示带符号的二次域范数。}

\begin{lem}\label{le:gap}
\Bi{Along every such sequence we have}{沿每条这样的序列均有}
\begin{align}
 \lim\pi^2q\big(F(x_{\ph+1})-F(x_\ph)\big)
    &=\sum_{u\in\Z[\ph],\ u>0}D(u)>\tfrac12,\label{eq:gap}\\
 D(u)&=\frac5{uN(u)^2}
  \left[\left(1-\frac{u^2}{(W+1)N(u)}\right)^{-2}-1\right].\label{eq:D}
\end{align}
\end{lem}

\begin{prf}
\Bi{Use the positive expansion $\pi^2 F(x_T)=\sum_{n>0,k\in\Z}n^{-3}(nx_T-k)^{-2}$ and change the integer basis to $(n,k)=m(q,p)+b(q',p')$. Its determinant is $\pm1$. Write $u_\gamma=m+b\gamma=n/q$. Then}%
{用正项展开 $\pi^2 F(x_T)=\sum_{n>0,k\in\Z}n^{-3}(nx_T-k)^{-2}$，作整基变换 $(n,k)=m(q,p)+b(q',p')$，行列式为 $\pm1$。令 $u_\gamma=m+b\gamma=n/q$，则}
\[
      q(nx_T-k)=\pm\left(\frac{u_\gamma}{T+\gamma}-b\right).
\]
\Bi{Upon multiplication by $q$ each term becomes $u_\gamma^{-3}(u_\gamma/(T+\gamma)-b)^{-2}$. In the limit $u=m+b\beta$, its conjugate is $u^*=u-bW$, and $N(u)=uu^*$. The two limiting denominators before squaring are $u/W-b$ and $u/(W+1)-b$. Their ratio, second over first, is $1-u^2/((W+1)N(u))$. Neither vanishes for a nonzero integer pair, and subtraction gives \eqref{eq:D}.}%
{乘以 $q$ 后每项变成 $u_\gamma^{-3}(u_\gamma/(T+\gamma)-b)^{-2}$。极限中 $u=m+b\beta$，共轭为 $u^*=u-bW$，$N(u)=uu^*$。平方前的两个极限分母为 $u/W-b$ 与 $u/(W+1)-b$，后者除以前者为 $1-u^2/((W+1)N(u))$。对非零整对，两者都不为零。相减得到 \eqref{eq:D}。}

\Bi{First restrict to $\rho\le n/q\le U$ with $0<\rho<1<U$ and endpoints outside $\Z[\ph]$. There are at most $U+2$ choices of $m$ per $b$. For $|b|>2U+2$ each summand is at most $4\rho^{-3}/b^2$. Thus passage to the limit on the strip is valid. Above $Uq$ the scaled tails are $O(1/U)$ by \eqref{eq:bound}. Below $\rho q$ the scaled difference is $O(\rho)$ by the derivative argument for \eqref{eq:cont}. These bounds are uniform. We next check absolute convergence of the limiting difference. No separate limit of the two full scaled sums is used.}%
{先限制在 $\rho\le n/q\le U$，其中 $0<\rho<1<U$，端点不在 $\Z[\ph]$。每个 $b$ 对应至多 $U+2$ 个 $m$。当 $|b|>2U+2$ 时，每项至多为 $4\rho^{-3}/b^2$。因此在条带内可取极限。超过 $Uq$ 部分由 \eqref{eq:bound}，缩放后尾和为 $O(1/U)$。低于 $\rho q$ 部分由 \eqref{eq:cont} 的导数论证，缩放后之差为 $O(\rho)$。这些界是一致的。下面验证极限差级数绝对收敛。这里没有分别对两个缩放后的全和取极限。}

\Bi{Write $u=v\ph^k$ uniquely with $1\le v<\ph$ in the ring and $k\in\Z$. Put $h=|N(v)|=|N(u)|\ge1$. The representatives $v=m+b\beta$ have at most one $m$ per $b$ and $h=v|v-bW|$, so $\sum_v h^{-5/2}<\infty$. For $u<1$ the bracket in \eqref{eq:D} is $O(u^2/h)$ by the mean value theorem. The resulting $O(u/h^3)$ is summable on summing first in $k$ and then in $v$. For $u\ge1$ each positive series converges by bounding any finite subset in the prefix limit by the scaled tail from $q/2$, using \eqref{eq:bound}. This proves absolute convergence and the equality in \eqref{eq:gap}.}%
{唯一地写成 $u=v\ph^k$，其中环内代表元满足 $1\le v<\ph$，$k\in\Z$。令 $h=|N(v)|=|N(u)|\ge1$。在 $v=m+b\beta$ 中每个 $b$ 至多对应一个 $m$，且 $h=v|v-bW|$，故 $\sum_v h^{-5/2}<\infty$。当 $u<1$ 时，由中值定理，\eqref{eq:D} 中方括号内为 $O(u^2/h)$。所得 $O(u/h^3)$ 先对 $k$ 再对 $v$ 求和可和。对 $u\ge1$，各正项级数均收敛，因为任意有限子集在前缀极限中可由从 $q/2$ 开始的缩放尾部用 \eqref{eq:bound} 一致控制。这证明了绝对收敛和 \eqref{eq:gap} 的等号。}

\say{Sign of the limit.}{极限的符号。}
\Bi{For $z<0$, $(1-z)^{-2}-1\ge2z$. For $0\le z\le2$ the difference is nonnegative where defined, and elsewhere it is greater than $-1$. As $2/(W+1)=\beta$, the negative part satisfies}%
{对 $z<0$，有 $(1-z)^{-2}-1\ge2z$。对 $0\le z\le2$，该差在有定义处非负，其余情形大于 $-1$。由 $2/(W+1)=\beta$，负部满足}
\[
             D(u)^-\le \frac5{h^2}\min(1/u,\beta u/h).
\]
\Bi{Over one orbit the sum is at most $5\sqrt\beta\,\ph^3h^{-5/2}<17h^{-5/2}$. Indeed for $r=u\sqrt{\beta/h}$, summing $\min(r,1/r)$ on the geometric sequence gives $(r_0+\beta/r_0)/(1-\beta)\le\ph^3$, where $\beta<r_0\le1$ is the largest member at most one.}%
{在一个轨道上总和至多为 $5\sqrt\beta\,\ph^3h^{-5/2}<17h^{-5/2}$。事实上，令 $r=u\sqrt{\beta/h}$，沿等比数列求 $\min(r,1/r)$ 的和，得 $(r_0+\beta/r_0)/(1-\beta)\le\ph^3$，其中 $\beta<r_0\le1$ 为不超过一的最大项。}

\Bi{For $|b|\le3$ the representatives have absolute norms $1,4,5,9$ once each, the first at $v=1$. For $b\ge4$ the two signs give lower bounds $bW-1,bW+1$, by monotonicity in $v$. Off $v=1$ a decreasing integral bound gives}%
{在 $|b|\le3$ 时，代表元的绝对范数为 $1,4,5,9$，各一次，第一个对应 $v=1$。若 $b\ge4$，由关于 $v$ 的单调性，两种符号分别给出下界 $bW-1,bW+1$。排除 $v=1$ 后用递减函数积分估计得}
\begin{align*}
 \sum_{v\ne1}h^{-5/2}\le {}&4^{-5/2}+5^{-5/2}+9^{-5/2}\\
 &+\sum_{\sigma=\pm1}\left((4W+\sigma)^{-5/2}
         +\frac{2}{3W}(4W+\sigma)^{-3/2}\right)<0.086.
\end{align*}
\Bi{The last bound follows from $W>2.236$, $\sqrt{4W-1}>2.818$ and $\sqrt{4W+1}>3.153$. For $v=1$ retain $-6\le k\le2$, bounding all other negative parts by $5(\beta^3+\beta^8)/(1-\beta)<3.38$. The last row of each table gives strict lower bounds on $100D(u)$.}%
{最后一个界可由 $W>2.236$，$\sqrt{4W-1}>2.818$ 与 $\sqrt{4W+1}>3.153$ 得到。对 $v=1$ 保留 $-6\le k\le2$，其余负部合计以 $5(\beta^3+\beta^8)/(1-\beta)<3.38$ 控制。以下两表末行给出 $100D(u)$ 的严格下界。}
\[
\begin{array}{c|rrrrrrrrr}
 u=\ph^k,\ k &-6&-5&-4&-3&-2&-1&0&1&2\\\hline
 &17&-28&45&-72&126&-162&547&-215&-39
\end{array}
\]
\[
\begin{array}{c|rrrrr}
 u=m+b\beta,\ (m,b)&(3,1)&(5,2)&(8,3)&(13,5)&(21,8)\\\hline
 &146&76&51&30&19
\end{array}
\]
\Bi{The second table contains only nonunits. Each entry follows by substitution, reducing by $\ph^2=1+\ph$ and testing $a+b\sqrt5>0$ by signs and squaring. For example $D(1)=1+2\sqrt5$. Exact checkers accompany the paper. Including the displayed positive terms off the unit orbit while charging all negative parts there proves}%
{第二表中没有单位。每项可直接代入，以 $\ph^2=1+\ph$ 化简，再用符号与平方比较 $a+b\sqrt5$ 与零。例如 $D(1)=1+2\sqrt5$。文稿附有精确核算程序。计入单位轨道以外表中的正项，并扣除那里的全部负部，得到}
\[
           \sum_{u>0}D(u)>2.19+3.22-3.38-17(0.086)=0.568>1/2.
\]
\end{prf}

\subsection{\Bi{Following a rule infinitely often}{无穷多次遵循同一条规则}}

\begin{prf}[\Bi{Proof of Theorem \ref{th:binary}}{定理 \ref{th:binary} 的证明}]
\Bi{At stage $j$ use the old word followed by $j$ ones as the prefix of denominator $q$. Write $x_0=x_\ph$, $x_1=x_{\ph+1}$. As $j\to\infty$, direct subtraction and Lemma~\ref{le:gap} give}%
{第 $j$ 步在旧字后加上 $j$ 个一，作为分母为 $q$ 的前缀。写 $x_0=x_\ph$，$x_1=x_{\ph+1}$。由直接相减和引理 \ref{le:gap}，当 $j\to\infty$ 时有}
\begin{equation}\label{eq:split}
 |x_0-x_1|\asymp q^{-2},\qquad F(x_1)-F(x_0)\asymp q^{-1}.
\end{equation}
\Bi{Any completion $x$ with middle bit $i$, including the $j$ following ones in \eqref{eq:word}, satisfies}%
{对中间位为 $i$ 且包含 \eqref{eq:word} 中随后 $j$ 个一的任意延续 $x$，有}
\begin{equation}\label{eq:lock}
 |x-x_i|\ll\ph^{-2j}q^{-2},\qquad |F(x)-F(x_i)|\ll\ph^{-j}q^{-1},
\end{equation}
\Bi{by Fibonacci growth and \eqref{eq:cont} with $B=4$. In particular both candidate points approach $(\alpha,F(\alpha))$ along the recursion.}%
{这是由 Fibonacci 增长及 $B=4$ 时的 \eqref{eq:cont} 得到的。因此沿此递推两个候选图像点都趋于 $(\alpha,F(\alpha))$。}

\Bi{Given the finite word, both candidates and their values admit primitive recursive approximations to error $2^{-k}$. For example take an integer $M>2^{k+2}8B^2$ in \eqref{eq:bound}. Compute $\pi$ by Machin's two alternating arctangents and $\sqrt5$ by rational bisection. For $n<M$ fold $nx_i$ to its distance to the nearest integer, a $1$-Lipschitz operation. To approximate $x_i$, the two endpoints obtained by substituting bounds for $\sqrt5$ enclose it by monotonicity, and the derivative with respect to $T$ is bounded by one.}%
{给定有限字，两个候选点和函数值都能用原始递归逼近至误差 $2^{-k}$。例如在 \eqref{eq:bound} 中取整数 $M>2^{k+2}8B^2$。以 Machin 公式的两个交错反正切级数计算 $\pi$，用有理二分法计算 $\sqrt5$。当 $n<M$ 时，将 $nx_i$ 折叠至它与最近整数的距离，这是 $1$-Lipschitz 运算。为逼近 $x_i$，代入 $\sqrt5$ 的两端界，由单调性得到包围区间，且关于 $T$ 的导数绝对值不超过一。}

\Bi{Approximate the folded distance and $\pi$ within $\epsilon=2^{-k'}$, by first approximating $x_i$ within $\epsilon/M$. With $\epsilon\le1/4$ and approximations clipped to the known ranges, the argument error is at most $6\epsilon$. The sine Taylor error on $[-3,3]$ at degree $l$ is at most $3^{l+1}/(l+1)!$, so $l=64+4k'$ suffices for error $\epsilon$. The true folded sine is at least $2/(BM)$. Provided $7\epsilon\le1/(BM)$ the reciprocal-square error is at most $14(BM)^3\epsilon$ by differentiation. Thus $k'=k+20+5BM$ suffices even on summing $M$ errors. These are primitive recursive bounds, as are the bounds for evaluating a fixed polynomial in $x_i,\exp(2\pi i x_i),F(x_i)$ with coefficients in $\Pc$, by boundedness and the elementary sine and cosine series.}%
{先把 $x_i$ 逼近至 $\epsilon/M$，使折叠距离和 $\pi$ 的逼近误差都不超过 $\epsilon=2^{-k'}$。若 $\epsilon\le1/4$，将近似值截到已知范围后，自变量误差至多 $6\epsilon$。在 $[-3,3]$ 上，正弦的 $l$ 次 Taylor 余项不超过 $3^{l+1}/(l+1)!$，故 $l=64+4k'$ 足以达到误差 $\epsilon$。折叠后的正弦真值至少为 $2/(BM)$。若 $7\epsilon\le1/(BM)$，由求导知平方倒数误差至多为 $14(BM)^3\epsilon$。因此即使累加 $M$ 个误差，取 $k'=k+20+5BM$ 也已足够。这些界都是原始递归的。由有界性和初等正余弦级数，对 $x_i,\exp(2\pi i x_i),F(x_i)$ 的任意固定 $\Pc$ 系数多项式求值也有这样的界。}

\Bi{If $H(x)=A(x,\exp(2\pi i x))$ vanishes at $\alpha$ for some nonzero $A\in\Pc[X,Z]$, this entire function is not identically zero by the imaginary-axis argument in Section 1. Some $J=H^{(r)}$ has a simple zero at $\alpha$. Evaluate $J(x_i)$ to error $\le q^{-4}$ and prescribe the bit with larger approximate modulus, comparing squared moduli and resolving ties by zero. Use a fixed default for invalid inputs. This is a primitive recursive bit rule. Since $J'(\alpha)\ne0$, \eqref{eq:split} implies $|J(x_1)-J(x_0)|\gg q^{-2}$ for large $j$, by integrating $J'$ on the segment. The selected value has modulus $\gg q^{-2}$, changed by $o(q^{-2})$ in every allowed completion by \eqref{eq:lock}. At infinitely many stages this very rule is followed, a contradiction.}%
{若存在非零 $A\in\Pc[X,Z]$ 使 $H(x)=A(x,\exp(2\pi i x))$ 在 $\alpha$ 处为零，由第 1 节的虚轴论证，此整函数不恒为零。某个 $J=H^{(r)}$ 以 $\alpha$ 为单零点。计算 $J(x_i)$ 至误差 $\le q^{-4}$，用近似值模的平方比较，指定模较大的一位，平局取零。非法输入用固定默认值。这是原始递归的二值规则。因 $J'(\alpha)\ne0$，沿线段积分 $J'$，由 \eqref{eq:split}，充分大的 $j$ 有 $|J(x_1)-J(x_0)|\gg q^{-2}$。选中的值模长 $\gg q^{-2}$，依 \eqref{eq:lock} 任意允许的延续仅改变 $o(q^{-2})$。这条规则在无穷多步被遵循，矛盾。}

\Bi{Finally take a nonzero relation of least degree in the last variable. Absorbing the phase in the analytic coefficients, write it as $P(\alpha,F(\alpha))=0$. Its degree in $Y$ is positive by the preceding paragraph, so minimality gives $P_Y(\alpha,F(\alpha))\ne0$. Integrating the gradient on the segment joining the two candidate points and using \eqref{eq:split} now gives}%
{最后若有非零关系，取关于末个变量次数最小者。将指数相位吸收进解析系数，写成 $P(\alpha,F(\alpha))=0$。由上段可知 $Y$ 的次数为正，故最小性给出 $P_Y(\alpha,F(\alpha))\ne0$。在两个候选图像点的连线上积分梯度并使用 \eqref{eq:split}，得到}
\[
            |P(x_1,F(x_1))-P(x_0,F(x_0))|\gg q^{-1}.
\]
\Bi{The horizontal displacement contributes only $O(q^{-2})$. The same comparison rule at precision $q^{-4}$ selects a value of modulus $\gg q^{-1}$, altered by $o(q^{-1})$ in every allowed completion. The rule must again be followed infinitely often. This contradiction proves the theorem, with computability of $F(\alpha)$ following from \eqref{eq:bound} and \eqref{eq:cont}.}%
{横向位移只贡献 $O(q^{-2})$。同样在精度 $q^{-4}$ 下比较，选中的值模长 $\gg q^{-1}$，在任意允许的延续中仅改变 $o(q^{-1})$。此规则也必被遵循无穷多次，矛盾。结合 \eqref{eq:bound} 和 \eqref{eq:cont} 给出的 $F(\alpha)$ 的可计算性，定理得证。}
\end{prf}

\ifzh\else\clearpage\fi\section{\Bi{Finite sums and tails at the original argument}{原级数的各项与尾和}}\label{se:original}
\Bi{We now fix the specific phase $z=\exp(2i)$. Set $a_0=1$, and for $n\ge1$ write}%
{下面专门取相位 $z=\exp(2i)$。设 $a_0=1$，对 $n\ge1$ 写}
\[
        a_n=\frac1{n^3\sin^2 n}
             =-\frac{4z^n}{n^3(1-z^n)^2}.
\]
\begin{prop}\label{pr:orig}
\Bi{The family $(a_n)_{n\ge0}$ is linearly independent over $\overline{\Q}$. Assume $\sum_{n\ge1}a_n$ converges and put $T_N=\sum_{n>N}a_n$ for $N\ge0$, so $T_0=S$. For $N\ne M$ the difference $T_N-T_M$ is transcendental and}%
{族 $(a_n)_{n\ge0}$ 在 $\overline{\Q}$ 上线性无关。设级数收敛，对 $N\ge0$ 令 $T_N=\sum_{n>N}a_n$，故 $T_0=S$。若 $N\ne M$，则差 $T_N-T_M$ 超越，且}
\begin{equation}\label{eq:pair}
                  \td_{\Q}\Q(T_N,T_M)=\td_{\Q}\Q(S,z).
\end{equation}
\Bi{In particular at most one tail is algebraic.}%
{特别地，至多一个尾和为代数数。}
\end{prop}
\begin{prf}
\Bi{By Hermite--Lindemann, $z$ is transcendental. A relation would therefore hold identically as a rational function in an indeterminate $Z$. At zero the functions have distinct orders $0,1,2,\ldots$ with nonzero leading coefficients. The term of least order in a nontrivial relation cannot cancel. Equivalently one could use a primitive root of unity of the largest positive index to isolate a double pole. Any nonempty finite sum of positive-index terms is thus transcendental. These sums give all tail differences up to sign.}%
{由 Hermite–Lindemann 定理，$z$ 超越。若有关系，则换成不定元 $Z$ 后必须是有理函数恒等式。各函数在零点的阶依次为互异的 $0,1,2,\ldots$，首系数非零。非平凡关系中最低阶项无法抵消。也可以用最大正下标对应的本原单位根分离一个二阶极点。故任意非空有限正下标子和都是超越数。这些和给出全部尾和差，至多相差符号。}

\Bi{Each tail belongs to $\Q(S,z)$. Conversely $z$ is algebraic over $\Q(T_N,T_M)$ because the difference is a nonconstant rational function of $z$ over $\Q$. Adjoining $z$ recovers $S$ by adding back a finite sum. This proves \eqref{eq:pair}.}%
{每个尾和都属于 $\Q(S,z)$。反过来，因二者之差为 $z$ 的非常数有理系数有理函数，$z$ 在 $\Q(T_N,T_M)$ 上代数。添入 $z$ 后加回有限和即可恢复 $S$，故有 \eqref{eq:pair}。}
\end{prf}

\Bi{Thus even finding one algebraically independent pair of tails would settle independence of $S$ and $z$. The result does not rule out $T_0$ as the sole algebraic exception. The metric and computable-point theorems make no assertion about the irrationality of $S$, its transcendence or its independence of $\pi$.}%
{因此只要找到一对代数无关的尾和，就可解决 $S$ 与 $z$ 的代数无关性。上述命题仍容许 $T_0$ 成为唯一的代数例外。度量定理和可计算点定理均未判定 $S$ 的无理性、超越性或它与 $\pi$ 的代数无关性。}

\subsection{\Bi{Verification scope}{验证范围}}
\Bi{The Lean development proves Proposition~\ref{pr:holder} on the unit interval, global null contact for Lipschitz restrictions, and a.e.\ simultaneous irrationality, summability and algebraic independence for $(x,F(x))$ over each fixed countable field embedded in $\R$. The proof includes divided differences and the countable cover. Real division and the real infinite sum in Lean have total conventions, so irrationality and summability are explicit. The formal proof uses bounds $16/\sqrt K$ and $4/C$ instead of the constants in \eqref{eq:weak}, and a trigonometric proof of \eqref{eq:peak} for $\pi\eps\le1$. It also proves finite linear independence and the assertion on at most one algebraic tail under the convergence assumption.}%
{Lean 工程证明了单位区间上的命题 \ref{pr:holder}、实轴上 Lipschitz 限制的零测结论，以及对每个预先固定的嵌入 $\R$ 的可数域，几乎处处同时有自变量无理、级数可和及 $(x,F(x))$ 代数无关。证明包括差商与可数覆盖。Lean 的实除法和实数无穷和有全定义约定，因此显式写出无理性与可和性。形式证明在 \eqref{eq:weak} 中使用 $16/\sqrt K$ 和 $4/C$，并用三角恒等式在 $\pi\eps\le1$ 时证明 \eqref{eq:peak}。还证明了有限线性无关性，以及在收敛假设下至多一个尾和为代数数。}

\Bi{The joint parameter theorem, extension, boundary argument, recursion and \eqref{eq:pair} are paper proofs. The finite inequalities in the sign calculation have separate exact arithmetic checks. None of these checks substitutes a finite prefix for an infinite sum.}%
{多参数联合定理、延拓、边界论证、递推和 \eqref{eq:pair} 为书面证明。符号计算中的有限不等式另有精确算术核验。所有核验均未用有限前缀代替无穷和。}

\Disclosure

\ifzh\else\clearpage\fi\begin{sources}
\bibitem{al} Max A. Alekseyev. On convergence of the Flint Hills series. Preprint, 2011. \RefArxiv{1104.5100v1}.
\bibitem{mei} Alex Meiburg. Bounds on irrationality measures and the Flint-Hills series. Preprint, 2022. \RefArxiv{2208.13356v1}.
\bibitem{dan} Yuya Dan. Critical convergence and Hausdorff measures for generalized Flint Hills series. Preprint, 2026. \RefArxiv{2609.12338v1}.
\bibitem{straub} Armin Straub. Special values of trigonometric Dirichlet series and Eichler integrals. \emph{The Ramanujan Journal} \textbf{41} (2016), 269--285. \DOI{10.1007/s11139-015-9698-4}. \RefArxiv{1407.5119v1}.
\bibitem{pi} OpenAI. \href{https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/build/main.tex}{The irrationality exponent of $\pi$ is 2}. Preprint, 24 September 2026.
\bibitem{cas} Ryan Matthew Casper. \href{https://github.com/Mattie/math/tree/2d8ee5b1ae3575d900721c6b472e0fb4443fe46c/preprints/The-tails-of-the-Flint-Hills-and-Cookson-Hills-series-decay-with-exponent-one-November-25-2026}{The tails of the Flint Hills and Cookson Hills series decay with exponent one}. Preprint, 25 November 2026.
\bibitem{jm} St\'ephane Jaffard and Bruno Martin. Multifractal analysis of the Brjuno function. Preprint, revised 2017. \RefArxiv{1512.08932v2}.
\bibitem{lp} N. N. Lusin and I. I. Priwaloff. Sur l'unicit\'e et la multiplicit\'e des fonctions analytiques. \emph{Annales scientifiques de l'\'Ecole Normale Sup\'erieure} (3) \textbf{42} (1925), 143--191. See also \href{https://encyclopediaofmath.org/wiki/Luzin-Privalov_theorems}{Luzin--Privalov theorems}, \emph{Encyclopedia of Mathematics}, assertion 1.
\bibitem{mr} Albert R. Meyer and Dennis M. Ritchie. \href{https://people.csail.mit.edu/meyer/meyer-ritchie.pdf}{The complexity of loop programs}. \emph{Proceedings of the 1967 ACM National Conference}, 465--469.
\end{sources}
\end{document}
