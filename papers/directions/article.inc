\def\VersionDate{2026-12-27}
\def\PaperName{\Bi{Signed growth of half-order divisor sums on dyadic and irregular samples}{二进与不规则取样下半阶约数和的正负增长}}
\def\ShortName{\Bi{Signed growth of half-order divisor sums}{半阶约数和的正负增长}}
\def\FieldName{\Bi{METRIC NUMBER THEORY}{度量数论}}
\newcommand{\T}{\mathbb T}
\newcommand{\dP}{\dim_{\mathrm P}}
\newcommand{\kerf}{\mathcal K}
\newcommand{\HH}{\mathcal H}
\newcommand{\fr}[1]{\left\{#1\right\}}
\newcommand{\dist}{\operatorname{dist}}
\newcommand{\cstar}{C_*}
\begin{document}
\Front{\Bi{We study half-order Riesz sums of a sine series with coefficients $n\sigma_{-2}(n)$. At an irrational angle of irrationality exponent $m$, the larger of the two signed growth exponents along powers of two equals $R(m)=3(1-2/m)/2$. Either sign can have any smaller exponent $bR(m)$. The corresponding level sets have full packing dimension and Hausdorff dimension at least $2b/m$, with equality in an explicit range. We construct common intervals of integer lengths on which either sign dominates in turn. For an arbitrary set of sample lengths, two tests characterize preservation of the larger exponent and of both exponents, respectively. The sharp upper bound on consecutive ratios for the latter is about $1.58606$, with a strict inequality required. At equality we find a second threshold for the lower ratio and construct one set of samples realizing the entire admissible spectrum.}%
{我们研究正弦系数为 $n\sigma_{-2}(n)$ 的级数的半阶 Riesz 和。若无理角的无理性指数为 $m$，则沿二幂取样时，正负两个增长指数的较大者为 $R(m)=3(1-2/m)/2$。任一侧都能取遍较小的指数 $bR(m)$。相应水平集有满填充维数，Hausdorff 维数至少为 $2b/m$，在明确的参数范围内取等。我们构造了对整族角都适用的整数长度区间，使正负两侧轮流占优。对任意取样集，我们分别给出保持较大指数和两侧同时达到该指数的充要条件。保证后者的相邻比上界有约为 $1.58606$ 的严格阈值。上界恰取临界值时，我们还确定了相邻比下界的第二个阈值，并构造了一个实现全部容许指数对的取样集。}}%
{\Bi{Riesz sums, divisor functions, irrationality exponent, continued fractions, Hausdorff measure, packing dimension}%
{Riesz 和，约数函数，无理性指数，连分数，Hausdorff 测度，填充维数}}

\section{\Bi{Two growth exponents}{两个增长指数}}\label{d:intro}

\Bi{An estimate for the absolute value of an oscillating sum can conceal a difference between its positive and negative excursions. For $N\in\N=\{1,2,\ldots\}$ and $\alpha\in\R\setminus\Q$, put}%
{对一个振荡和只估计绝对值，可能看不出正向与负向增长的差异。对 $N\in\N=\{1,2,\ldots\}$ 及 $\alpha\in\R\setminus\Q$，令}
\begin{equation}\label{d:sum}
 S_\alpha(N)=\frac1{\sqrt N}\sum_{1\le n<N}
 n\sqrt{1-\frac nN}\,\sigma_{-2}(n)\sin(2\pi n\alpha),
 \qquad \sigma_{-2}(n)=\sum_{d\mid n,\ d>0}d^{-2}.
\end{equation}
\Bi{We often suppress the subscript $\alpha$. Write $x_+=\max(x,0)$, $e(t)=\exp(2\pi\ii t)$ and $\fr t=t-\lfloor t\rfloor$. All logarithms have base two unless otherwise indicated. For $s\in\{-1,1\}$ define}%
{常省略下标 $\alpha$。记 $x_+=\max(x,0)$，$e(t)=\exp(2\pi\ii t)$，$\fr t=t-\lfloor t\rfloor$。除非另有说明，对数均以二为底。对 $s\in\{-1,1\}$ 定义}
\[
 \Gamma_s(\alpha)=\limsup_{l\to\infty}\frac1l
                 \log\big(1+(sS_\alpha(2^l))_+\big).
\]
\Bi{The irrationality exponent $\mu=\mu(\alpha)$ is the supremum of the real $v$ for which $\abs{\alpha-p/q}<q^{-v}$ infinitely often with $p\in\Z$, $q\in\N$. We use}%
{无理性指数 $\mu=\mu(\alpha)$ 是使 $\abs{\alpha-p/q}<q^{-v}$ 对无穷多组 $p\in\Z$、$q\in\N$ 成立的实数 $v$ 的上确界。记}
\[
        R(v)=\frac32\left(1-\frac2v\right),\qquad
                        2\le v\le\infty,\quad 1/\infty=0 .
\]

\begin{thm}\label{d:larger}
\Bi{Every irrational $\alpha$ satisfies}%
{每个无理数 $\alpha$ 都满足}
\[
              \max\{\Gamma_+(\alpha),\Gamma_-(\alpha)\}=R(\mu).
\]
\end{thm}

\Bi{Fix $2<m\le\infty$ and $0\le b<1$. We consider two kinds of sets, always restricted to irrational angles,}%
{固定 $2<m\le\infty$ 和 $0\le b<1$。考虑以下两类集合，始终只取无理角。}
\begin{equation}\label{d:sets}
 \begin{aligned}
 X_s(m,b)&=\{\alpha:\ \mu=m,\ \Gamma_s=bR(m),\
                                   \Gamma_{-s}=R(m)\},\\
 Y(m,b)&=\{\alpha:\ \mu\ge m,\ \min_s\Gamma_s\le bR(\mu)\}.
 \end{aligned}
\end{equation}
\Bi{Write $\dH,\dP$ for Hausdorff and packing dimension. For a positive nondecreasing gauge $G$ with $G(r)\to0$ as $r\downarrow0$, $\HH^G$ denotes the Hausdorff measure defined with cost $G(\operatorname{diam} E)$ per covering set $E$, taking $G(0)=0$.}%
{用 $\dH,\dP$ 表示 Hausdorff 维数和填充维数。对满足 $G(r)\to0$（$r\downarrow0$）的正非减规范函数 $G$，令 $\HH^G$ 表示每个覆盖集 $E$ 的费用为 $G(\operatorname{diam} E)$ 的 Hausdorff 测度，其中 $G(0)=0$。}

\begin{thm}\label{d:lower}
\Bi{For either $s$ and every nonempty open interval $I$,}%
{对任意符号 $s$ 以及任意非空开区间 $I$，}
\[
     \dH(I\cap X_s(m,b))\ge\frac{2b}m,\qquad
     \dP(I\cap X_s(m,b))=1.
\]
\Bi{More precisely, put $d_0=2b/m$, $g_s=bR(m)$ and $g_{-s}=R(m)$. Prescribe a countable family indexed by $i\ge1$. It consists of gauges $G_i$, nonnegative sequences $h_i$ and positive sequences $f_{i,\epsilon}$ for $\epsilon=\pm1$, subject to}%
{更精确地，置 $d_0=2b/m$，$g_s=bR(m)$，$g_{-s}=R(m)$。预给可数族数据，以 $i\ge1$ 编号。每组含规范函数 $G_i$、非负数列 $h_i$ 和正数列 $f_{i,\epsilon}$（$\epsilon=\pm1$），满足}
\begin{equation}\label{d:gauge}
 \lim_{r\downarrow0}\frac{\log G_i(r)}{\log r}=d_0,\qquad
 h_i(k)=o(k),\qquad
 \limsup_{k\to\infty}\frac{\log f_{i,\epsilon}(k)}k\le g_\epsilon .
\end{equation}
\Bi{Require strict inequality in the last condition when $m=\infty$ and $\epsilon=-s$. There is a nonempty compact $F\subset I\cap X_s(m,b)$ with $\dH F=d_0$, $\dP F=1$ and $\HH^{G_i}(F)=\infty$ for every $i$. There are integers $l_j$ increasing strictly to infinity and integers $H_j\to\infty$ with $H_j=o(l_j)$. Put $\epsilon_j=(-1)^j s$. For all sufficiently large $j$,}%
{当 $m=\infty$ 且 $\epsilon=-s$ 时要求最后一个不等式严格成立。存在非空紧集 $F\subset I\cap X_s(m,b)$，使 $\dH F=d_0$，$\dP F=1$，且每个 $i$ 都有 $\HH^{G_i}(F)=\infty$。存在严格递增趋于无穷的整数 $l_j$ 及整数 $H_j\to\infty$，使 $H_j=o(l_j)$。置 $\epsilon_j=(-1)^j s$。对所有充分大的 $j$，}
\begin{equation}\label{d:windows}
 \begin{gathered}
 H_j\ge\max_{i\le j} h_i(l_j),\qquad
 \epsilon_j S_\alpha(N)>
       \max_{\substack{1\le i\le j\\1\le k\le l_j+H_j}} f_{i,\epsilon_j}(k)\\
 \big(\alpha\in F,\quad N\in\N,\quad 2^{l_j-H_j}\le N\le 2^{l_j+H_j}\big).
 \end{gathered}
\end{equation}
\end{thm}

\Bi{Thus even a zero dyadic exponent permits excursions beyond any prescribed $2^{o(k)}$. For every $i$ and each sign $\epsilon$, the set of integers $N\ge2$ with $\epsilon S_\alpha(N)>f_{i,\epsilon}(\lfloor\log N\rfloor)$ has upper natural density one and lower natural density zero. Indeed, up to $2^{l_j+H_j}$ the final window occupies a fraction tending to one, uniformly on $F$. This density counts all integer lengths. The order of choice matters. A single angle cannot work for all allowed sequences, since its own $1+(sS_\alpha(2^k))_+$ would defeat the assertion. The strict restriction at $3/2$ is forced by $\abs{S_\alpha(N)}<\zeta(2)N^{3/2}/2<N^{3/2}$.}%
{因此，即使二进指数为零，也能出现超过预给 $2^{o(k)}$ 的大值。对每个 $i$ 和每个符号 $\epsilon$，满足 $\epsilon S_\alpha(N)>f_{i,\epsilon}(\lfloor\log N\rfloor)$ 的整数 $N\ge2$ 的上自然密度为一，下自然密度为零。事实上，计数到 $2^{l_j+H_j}$ 为止，末窗所占比例趋于一，对 $F$ 一致。这里按全部整数长度计数。选取次序很重要，任何单个角都无法适应所有容许数列，因为它自己的 $1+(sS_\alpha(2^k))_+$ 就能推翻这一断言。在 $3/2$ 处要求严格不等，是因为 $\abs{S_\alpha(N)}<\zeta(2)N^{3/2}/2<N^{3/2}$。}

\begin{thm}\label{d:upper}
\Bi{For $2<m<\infty$ and $0\le b<1$,}%
{设 $2<m<\infty$ 且 $0\le b<1$，则}
\begin{equation}\label{d:upperbound}
 \dH Y(m,b)\le
  \max\left\{\frac{2b}{m},\,\frac{2}{7m-8},\,
                           \frac{(4-m)_+}{7m-12}\right\}.
\end{equation}
\Bi{For $m=\infty$ the dimension is zero.}%
{当 $m=\infty$ 时该维数为零。}
\end{thm}

\begin{cor}\label{d:threshold}
\Bi{Let $2<m<\infty$. If}%
{设 $2<m<\infty$。若}
\begin{equation}\label{d:bcrit}
 b\ge b_*(m)=\max\left\{\frac{m}{7m-8},\,
                              \frac{m(4-m)_+}{2(7m-12)}\right\},
\end{equation}
\Bi{then in every nonempty open interval $I$ and for both signs}%
{则在每个非空开区间 $I$ 内，对两个符号均有}
\[
          \dH(I\cap X_s(m,b))=\dH(I\cap Y(m,b))=\frac{2b}m .
\]
\end{cor}

\Bi{Corollary~\ref{d:threshold} follows by inclusion and the two theorems. The two terms in \eqref{d:bcrit} agree at $m=(11+\sqrt{65})/7$. For instance $b_*(5/2)=15/44$ and $b_*(3)=3/13$. At $m=3,\ b=0$ the upper bound in \eqref{d:upperbound} is $2/13$. Whether the dimension formula continues below the threshold remains open in this work.}%
{推论~\ref{d:threshold} 由集合包含关系和两个定理即得。式 \eqref{d:bcrit} 的两项在 $m=(11+\sqrt{65})/7$ 相等。例如 $b_*(5/2)=15/44$，$b_*(3)=3/13$。当 $m=3,\ b=0$ 时，式 \eqref{d:upperbound} 给出的上界为 $2/13$。本文尚未确定门槛以下维数公式能否继续成立。}

\subsection{\Bi{What changes with the sample lengths?}{取样长度如何影响结论}}

\Bi{Let $E=\{n_1<n_2<\cdots\}\subset\N$ be unbounded. Put}%
{设 $E=\{n_1<n_2<\cdots\}\subset\N$ 无界。置}
\begin{equation}\label{d:eg}
 G_s^E(\alpha)=\limsup_{\substack{N\in E\\N\to\infty}}
       \frac{\log(1+(sS_\alpha(N))_+)}{\log N},\qquad
 W_\eps(x)=[x^{1-\eps},x^{1+\eps}].
\end{equation}
\Bi{The kernel $\kerf$ is given by \eqref{d:kerneldef}. In each of the following tests, for every $\eps>0$ the requirement must hold for all sufficiently large \emph{real} $x$.}%
{核 $\kerf$ 见 \eqref{d:kerneldef}。下列两个条件都要求对每个 $\eps>0$ 和所有充分大的实数 $x$ 成立。}
\[
 \begin{aligned}
 \mathrm{(D)}\quad & E\cap W_\eps(x)\ne\varnothing.\\
 \mathrm{(T)}\quad & \exists\,N\in E\cap W_\eps(x),\qquad
                              \kerf(N/x)\le -x^{-\eps}.
 \end{aligned}
\]

\begin{thm}\label{d:criterion}
\Bi{For all irrational $\alpha$ both exponents are at most $R(\mu)$. Fix any $2<m\le\infty$ and any nonempty open interval $I$.}%
{对任意无理角 $\alpha$，两个指数均不超过 $R(\mu)$。任取 $2<m\le\infty$ 和非空开区间 $I$。}

\Bi{(i) Condition (D) holds if and only if $\max_s G_s^E(\alpha)=R(m)$ for every $\alpha\in I$ with $\mu=m$. If it fails, for some $0\le b<1$ depending only on $E,m$, the set in $I$ with $\mu=m$ and $\max_s G_s^E\le bR(m)$ has Hausdorff dimension $2/m$ and packing dimension one.}%
{(i) 条件 (D) 成立当且仅当对 $I$ 中每个满足 $\mu=m$ 的角都有 $\max_s G_s^E(\alpha)=R(m)$。若它失效，存在只依赖于 $E,m$ 的 $0\le b<1$，使 $I$ 中满足 $\mu=m$ 且 $\max_s G_s^E\le bR(m)$ 的角集有 Hausdorff 维数 $2/m$、填充维数一。}

\Bi{(ii) For either fixed sign $s$, condition (T) holds if and only if $G_s^E(\alpha)=R(m)$ for every $\alpha\in I$ with $\mu=m$. If it fails, the set in $I$ with $\mu=m$ and $G_s^E<R(m)$ has Hausdorff dimension $2/m$ and packing dimension one.}%
{(ii) 固定任一符号 $s$，条件 (T) 成立当且仅当对 $I$ 中每个满足 $\mu=m$ 的角都有 $G_s^E(\alpha)=R(m)$。若它失效，$I$ 中满足 $\mu=m$ 且 $G_s^E<R(m)$ 的角集有 Hausdorff 维数 $2/m$、填充维数一。}

\Bi{(iii) For every unbounded $E$, the set in $I$ with $\mu=m$ and $G_+^E=G_-^E=R(m)$ also has these two dimensions. It contains a compact set of full packing dimension and infinite measure for each of any prescribed countable family of gauges of logarithmic order $2/m$ as in \eqref{d:gauge}.}%
{(iii) 对每个无界 $E$，$I$ 中满足 $\mu=m$ 且 $G_+^E=G_-^E=R(m)$ 的角集也有这两个维数。对预给可数族对数阶为 $2/m$ 的规范函数（如 \eqref{d:gauge}），该角集含一个满填充维数的紧集，对每个给定规范均有无穷测度。}
\end{thm}

\Bi{Write $(a_i,b_i)$, $i\ge0$, for the components of $\{\kerf<0\}$ on the positive axis in increasing order. Define}%
{把正半轴上 $\{\kerf<0\}$ 的各连通分支从左到右记为 $(a_i,b_i)$，$i\ge0$。定义}
\begin{equation}\label{d:ratios}
 A=\frac{b_0}{a_0}=1.58606025\ldots,\qquad
 C=\frac{a_1}{b_0}=1.38755934\ldots,\qquad r_i=\frac{n_{i+1}}{n_i}.
\end{equation}
\Bi{The next result concerns guarantees uniform in $E$.}%
{下一个定理考察对取样集 $E$ 一致的保证。}

\begin{thm}\label{d:sharpgrid}
\Bi{For $B>1$, every $E$ with $r_i\le B$ eventually satisfies (T) if and only if $B<A$. At the endpoint, for $1<c<A$, every $E$ with $c\le r_i\le A$ eventually satisfies (T) if and only if $c>C$.}%
{对 $B>1$，所有最终满足 $r_i\le B$ 的 $E$ 都满足 (T) 的充要条件是 $B<A$。上界恰取临界值时，对 $1<c<A$，所有最终满足 $c\le r_i\le A$ 的 $E$ 都满足 (T) 的充要条件是 $c>C$。}

\Bi{If $r_i\le A$ eventually and (T) fails, then}%
{若最终 $r_i\le A$ 且 (T) 失效，则}
\[
 \liminf_i r_i\le C,\qquad
 D_E(Y)=\#(E\cap[1,Y])-\frac{\log Y}{\log A}\longrightarrow+\infty .
\]
\Bi{For any nondecreasing $\omega(Y)\to\infty$ there is such a counterexample with $C<r_i\le A$ eventually and $D_E(Y)=O(1+\omega(Y))$.}%
{对任意非减趋于无穷的 $\omega(Y)$，都有这样的反例，且最终 $C<r_i\le A$，$D_E(Y)=O(1+\omega(Y))$。}
\end{thm}

\begin{thm}\label{d:fullgrid}
\Bi{Given $\omega$ as above, one can choose a single $E$ with $r_i\le A$ eventually and $D_E(Y)=O(1+\omega(Y))$ with the following property. For every nonempty open interval $I$, $2<m\le\infty$ and $0\le\lambda\le R(m)$, a nonempty compact perfect subset of $I$ satisfies}%
{给定上述 $\omega$，存在一个最终满足 $r_i\le A$ 且 $D_E(Y)=O(1+\omega(Y))$ 的取样集 $E$，具有如下性质。对每个非空开区间 $I$、$2<m\le\infty$ 和 $0\le\lambda\le R(m)$，$I$ 内存在非空紧完美集，其上}
\[
              \mu=m,\qquad (G_+^E,G_-^E)=(R(m),\lambda).
\]
\Bi{At $\lambda=0$ we can require $(-S_\alpha(N))_+\ll_\alpha 1+\log N$ for every $N\in E$. Interchanging the signs gives the same assertions with the same $E$.}%
{当 $\lambda=0$ 时还可要求对所有 $N\in E$ 有 $(-S_\alpha(N))_+\ll_\alpha 1+\log N$。交换正负方向，结论对同一个 $E$ 仍成立。}
\end{thm}

\Bi{Bounded consecutive ratios imply (D), so these pairs exhaust the possibilities. We do not impose the extra lower bound $r_i\ge C$ in Theorem~\ref{d:fullgrid}. At $m=2$ both exponents always vanish.}%
{相邻比有界蕴含 (D)，故这些指数对穷尽了全部可能。定理~\ref{d:fullgrid} 未附加下界 $r_i\ge C$。当 $m=2$ 时两个指数恒为零。}

\subsection{\Bi{Background and the role of the signs}{背景与符号的作用}}

\Bi{The coefficient in \eqref{d:sum} satisfies $n\sigma_{-2}(n)=n^{-1}\sum_{d\mid n}d^2$. It is the formal sine coefficient obtained by putting $a_d=-\pi d$ in the one-dimensional Davenport transformation recorded by Durand and Jaffard \cite[(4)]{DJ}. Their Section~8.3 discusses the interpretation by distributions. We need only finite sums. In particular, the coefficients grow at least linearly, so the usual assumptions of absolute summability for the Davenport data would fail. References to pages, equations or theorems below use the stated arXiv version whenever one is listed.}%
{式 \eqref{d:sum} 的系数满足 $n\sigma_{-2}(n)=n^{-1}\sum_{d\mid n}d^2$。在 Durand 与 Jaffard \cite[式 (4)]{DJ} 所列的一维 Davenport 变换中取 $a_d=-\pi d$，所得形式正弦系数恰为此式。该文第 8.3 节讨论其分布意义。本文只用有限和。特别地，这里的系数至少线性增长，Davenport 数据不满足通常的绝对可和假设。文献同时列有 arXiv 版本时，本文引用的页码、公式和定理编号以该版本为准。}

\Bi{Bayart and Heurteaux \cite{BH,BHP} study multifractal divergence and dimensions of level sets for Fourier partial sums of $L^p$ functions. Upper and lower limits of absolute growth and the two signed upper limits in \eqref{d:sets} distinguish different phenomena. Related arithmetic questions include pointwise Hölder regularity of Fourier series from modular forms \cite{Petry} and omega estimates for error terms in Riesz sums attached to $L$-functions \cite{RSV}. Here we keep the additive angle as a parameter and sample a single sequence of lengths.}%
{Bayart 与 Heurteaux \cite{BH,BHP} 研究 $L^p$ 函数的 Fourier 部分和的多重分形发散现象及等值集的维数。绝对值增长的上、下极限与 \eqref{d:sets} 中分正负的两个上极限刻画不同现象。相关算术问题包括模形式所给 Fourier 级数的逐点 Hölder 正则性 \cite{Petry}，以及与 $L$ 函数相关的 Riesz 和误差项的振幅下界 \cite{RSV}。这里保留加性角作为参数，固定在同一列长度上采样。}

\Bi{For precedents on one-sided excursions see Frühwirth and Hauke \cite{FH} on upper densities for Birkhoff sums of rotations and Aggarwal and Gorodnik \cite{AG} on discrepancy for expanding polygons. Jia, Cai and Zhai \cite[Theorem~2.1]{JCZ} find sign changes in short intervals for a weighted divisor problem with two fixed rational phases. Their weights act on the two factors separately. In \eqref{d:sum} the irrational phase acts on the product, and we allow a prescribed set of integer times.}%
{区分两个方向的先例可参看 Frühwirth 与 Hauke \cite{FH} 关于旋转的 Birkhoff 和上密度的工作，以及 Aggarwal 与 Gorodnik \cite{AG} 关于扩张多边形偏差的工作。Jia、Cai 与 Zhai \cite[定理~2.1]{JCZ} 证明了带两个固定有理相位的加权约数问题在短区间内变号。他们的权分别作用于两个因子。式 \eqref{d:sum} 中无理相位作用于乘积，且允许预先指定整数取样集。}

\Bi{For the classical dimension of an irrationality level see \cite[(13)--(14)]{Schl}. A direct source for both dimensions is Schleischitz \cite[Theorem~2.1, (4)--(5)]{Bad}. In the scalar case take $\Phi(q)=q^{1-m}$ for $2<m<\infty$ and $\Phi(q)=2^{-q}$ for $m=\infty$. The set $\mathrm{Bad}(\Phi)$ there lies in the exact level, since infinitely many approximations of any strictly better power order in the finite case would work with every constant. These background results give the dimensions without prescribing either signed exponent. We give the measure arguments we need below.}%
{无理性指数水平集的经典维数见 \cite[(13)--(14)]{Schl}。两种维数均可直接从 Schleischitz \cite[定理~2.1，(4)--(5)]{Bad} 得到。取一维标量情形，若 $2<m<\infty$ 则取 $\Phi(q)=q^{1-m}$，若 $m=\infty$ 则取 $\Phi(q)=2^{-q}$。该文的 $\mathrm{Bad}(\Phi)$ 包含于相应的精确水平集，因为在有限指数情形，无穷多次达到任何严格更高幂次就能适应任意常数。这些背景结果给出未指定正负增长时的维数。下文直接证明所需的测度结论。}

\subsection{\Bi{Proof strategy}{证明思路}}

\Bi{In Section~\ref{d:kernel} a convergent at distance $d$ with denominator $q$ contributes an oscillation of size $(q^2d)^{-3/2}$. Its sign at powers of two depends on a doubling orbit. In Sections~\ref{d:stage}--\ref{d:cantor} we alternate two constructions. In the first, several rational points have nearly the same logarithmic weight, but each new one outweighs the earlier ones by a growing factor. Lattice counting and continued-fraction folding control all unprescribed terms. In the second, one fraction produces a long excursion of the weaker sign.}%
{第~\ref{d:kernel} 节中，距离为 $d$、分母为 $q$ 的收敛分数产生量级为 $(q^2d)^{-3/2}$ 的振荡。它在二幂处的符号取决于倍角轨道。第~\ref{d:stage} 至~\ref{d:cantor} 节交替使用两种构造。第一种构造中，若干有理点的对数权重十分接近，但每个新点相对于此前各点的权重之比趋于无穷。格点计数和连分数折叠控制全部未指定项。第二种构造只用一个分数，让较弱一侧在一整段长度上占优。}

\Bi{Sections~\ref{d:grid}--\ref{d:tree} treat arbitrary samples. A missed window produces intervals of angles near many reduced fractions. At the sharp ratio, hitting a closed interval can mean hitting just its endpoints. We exploit this by approximating the ratio from below and bounding all extra continued-fraction digits forced by the approximation.}%
{第~\ref{d:grid} 至~\ref{d:tree} 节处理任意取样。每个未能检出的窗口都在许多既约分数附近产生角区间。相邻比达到临界值时，取样集可能只命中闭区间的端点。我们从下方逼近端点比，并控制这一逼近迫使出现的所有额外连分数商。}

\Bi{For the upper bound in Sections~\ref{d:two}--\ref{d:summing}, the absence of a large excursion on one side restricts the binary digits of the angle. A single large term permits just two limiting phases. With two terms one must also count occasions when the complex amplitudes nearly cancel. A third large term changes the problem. We use the variation of its weight across an interval, the spacing of rational phase differences with different denominators, and a short-arc estimate when two near cancellations occur in one block. Some covers stop at that block, before reaching the finest scale.}%
{第~\ref{d:two} 至~\ref{d:summing} 节的上界证明从一侧没有大值出发，限制角度的二进数位。只有一个大项时，极限相位仅有两种。出现两项时，还要计数复振幅接近相消的位置。第三个大项出现后，我们利用它的权重在区间上的变化、不同分母有理相位差的间距，以及同一块内两次接近相消时的短弧估计。部分覆盖在该块起点便停止，不必达到最细尺度。}

\section{\Bi{The kernel and the largest exponent}{核函数与最大增长指数}}\label{d:kernel}

\Bi{For a reduced fraction $p/q$ with $q>0$ write}%
{对既约分数 $p/q$，$q>0$，记}
\[
 d=\abs{\alpha-p/q},\qquad \epsilon=\operatorname{sgn}(\alpha-p/q),
 \qquad B=\frac1{q^2d},\qquad W=B^{3/2}.
\]
\Bi{At a convergent $p_j/q_j$ of the regular continued fraction these symbols carry a subscript $j$. The integer part has index zero. We use the standard recurrences, which give}%
{当分数为正则连分数的收敛分数 $p_j/q_j$ 时，以上符号加下标 $j$，其中整数部分的下标为零。由标准递推式有}
\begin{equation}\label{d:cf}
 \begin{gathered}
 \epsilon_j=(-1)^j,\qquad q_{j+2}\ge2q_j,\qquad
 \frac{q_{j+1}}{q_j}<B_j\le\frac{2q_{j+1}}{q_j},\\
 \frac{d_i}{d_j}=\left(\frac{q_j}{q_i}\right)^2\frac{B_j}{B_i}
                         \ge\frac{B_i B_j}4\qquad(i<j).
 \end{gathered}
\end{equation}
\Bi{Indeed $B_j$ is the next complete quotient plus $q_{j-1}/q_j$ with $q_{-1}=0$. In particular $B_j$ lies strictly between $a_{j+1}$ and $a_{j+1}+2$ for the next partial quotient $a_{j+1}$. By Legendre's criterion, $B>2$ implies that the fraction is a convergent.}%
{事实上 $B_j$ 等于下一个完整商加 $q_{j-1}/q_j$，其中 $q_{-1}=0$。特别地，若下一个部分商为 $a_{j+1}$，则 $B_j$ 严格介于 $a_{j+1}$ 和 $a_{j+1}+2$ 之间。由 Legendre 判据，$B>2$ 时该分数必为收敛分数。}

\Bi{For $t>0$ put}%
{对 $t>0$ 令}
\begin{equation}\label{d:kerneldef}
 \kerf(t)=t^{3/2}\int_0^1 u\sqrt{1-u}\sin(2\pi tu)\dd u,
 \qquad \cstar=\frac1{4\sqrt2\pi}.
\end{equation}

\begin{lem}\label{d:phaselemma}
\Bi{The following estimates hold, with the asymptotic formula for $t\ge1$,}%
{下列估计成立，其中渐近公式用于 $t\ge1$。}
\begin{equation}\label{d:kernelbounds}
 \begin{gathered}
 \abs{\kerf(t)}\le\min\{(32\pi/105)t^{5/2},\,0.095\},\qquad
                         \abs{\kerf'(t)}\le2,\\
 \kerf(t)=\cstar\sin(2\pi(t-3/8))+O(t^{-1}).
 \end{gathered}
\end{equation}
\Bi{We have $\kerf(t)>0$ on $(0,1/2]$, and $\kerf(2^j\cdot5/7)>10^{-3}$ for integers $j\ge0$. For $1\le y\le2$ and every integer $H\ge20$,}%
{在 $(0,1/2]$ 上有 $\kerf(t)>0$，且对整数 $j\ge0$ 有 $\kerf(2^j\cdot5/7)>10^{-3}$。对 $1\le y\le2$ 和每个整数 $H\ge20$，}
\begin{equation}\label{d:finitephase}
 \min_{-1\le j\le H}\kerf(2^j y)\ge-1/2000
       \quad\Longrightarrow\quad
 \dist\big(y,\{10/7,19/14\}\big)\le 8\cdot2^{-H}.
\end{equation}
\Bi{Conversely, for either of the two exceptional values of $y$, $\kerf(2^j y)>0$ for every integer $j$.}%
{反过来，若 $y$ 取这两个特殊值之一，则对每个整数 $j$ 都有 $\kerf(2^j y)>0$。}
\end{lem}

\Bi{We give the proof, including the numerical inequalities, in Appendix~\ref{d:analytic}.}%
{证明及其中数值不等式的核算见附录~\ref{d:analytic}。}

\begin{lem}\label{d:expansion}
\Bi{For all positive integers $N$,}%
{对每个正整数 $N$ 有}
\begin{equation}\label{d:expand}
 \frac{S_\alpha(N)}{\zeta(3)}
 =\sum_{p/q}\epsilon W\kerf(Nd)
 =\sum_{j\ge0}\epsilon_j W_j\kerf(Nd_j)+O(\log(2N)).
\end{equation}
\Bi{The first sum runs over all reduced fractions. Both series converge absolutely. The convergents with $q_j\ge H$ contribute in absolute sum $O(N^{3/2}H^{-3})$ for $H\ge1$, with absolute constants throughout.}%
{第一项和遍历所有既约分数。两个级数都绝对收敛。当 $H\ge1$ 时，分母 $q_j\ge H$ 的收敛分数项的绝对值之和为 $O(N^{3/2}H^{-3})$，各处常数均为绝对常数。}
\end{lem}
\begin{prf}
\Bi{Let $\psi$ be the odd extension of $t^{-3/2}\kerf(t)$, with value zero at the origin. It is $O((1+|t|)^{-3/2})$, and Fourier inversion with the $e(-t\xi)$ convention gives $\widehat\psi(\xi)=\xi\sqrt{(1-|\xi|)_+}/(2\ii)$. Indeed the inverse integral is exactly the sine integral in \eqref{d:kerneldef}. For each $q\ge1$ periodize to obtain}%
{将 $t^{-3/2}\kerf(t)$ 奇延拓为 $\psi$，在原点取零。它是 $O((1+|t|)^{-3/2})$。采用 $e(-t\xi)$ 约定，由 Fourier 反演得 $\widehat\psi(\xi)=\xi\sqrt{(1-|\xi|)_+}/(2\ii)$，因为反变换积分恰为 \eqref{d:kerneldef} 中的正弦积分。对每个 $q\ge1$ 作周期化，得到}
\[
 \sum_{p\in\Z}\psi\big(N(\alpha-p/q)\big)
       =\frac qN\sum_{q\mid n,\ n\in\Z}\widehat\psi(n/N)e(n\alpha).
\]

\Bi{This follows by integration over one period. The left series converges locally uniformly with absolute sum $O(1+q/N)$, and the right series is finite. Multiply by $N^{3/2}q^{-3}$ and sum over $q$. Pairing opposite frequencies on the right gives \eqref{d:sum}. On the left, grouping by the reduced fraction yields the factor $\sum_{j\ge1}j^{-3}=\zeta(3)$, proving the first equality.}%
{逐项在一个周期上积分即可得到该式。左侧局部一致收敛，绝对值之和为 $O(1+q/N)$，右侧为有限和。乘以 $N^{3/2}q^{-3}$ 并对 $q$ 求和。右侧配对正负频率得到 \eqref{d:sum}。左侧按约分后的分数分组得到因子 $\sum_{j\ge1}j^{-3}=\zeta(3)$，即得第一个等号。}

\Bi{For nonconvergents $B\le2$. On a band $u\le d<2u$ this requires $q\ge1/(2\sqrt u)$. For $A\le q<2A$ there are $O(1+uA^2)$ fractions in the band by the spacing $1/(4A^2)$. Thus the sum of $W$ is bounded absolutely on each band, by summing}%
{非收敛分数满足 $B\le2$。在 $u\le d<2u$ 这一带内，必须有 $q\ge1/(2\sqrt u)$。当 $A\le q<2A$ 时，由间距 $1/(4A^2)$ 知该带内至多有 $O(1+uA^2)$ 个分数。因此每带的 $W$ 之和有绝对常数上界，只需对以下各项求和。}
\[
         (1+uA^2)A^{-3}u^{-3/2},
                 \qquad A=2^j/(2\sqrt u),\quad j\ge0 .
\]
\Bi{For $d<1$ sum over dyadic bands, using \eqref{d:kernelbounds} for the geometric tail $u<1/N$. For $d\ge1$ each unit distance band on either side contains at most $q$ points per denominator, and the sum is $O(\zeta(2)\zeta(3/2))$. This gives the second equality. Finally $\abs{\kerf(t)}\ll t^{3/2}$ and \eqref{d:cf} give the convergent tail estimate.}%
{对 $d<1$ 按二进带相加，在 $u<1/N$ 的几何尾部用 \eqref{d:kernelbounds}。对 $d\ge1$，在任一侧的每个单位距离带内每个分母至多有 $q$ 个点，求和得 $O(\zeta(2)\zeta(3/2))$。这就证明第二个等号。最后用 $\abs{\kerf(t)}\ll t^{3/2}$ 和 \eqref{d:cf} 得到收敛分数的尾部估计。}
\end{prf}

\begin{prf}[\Bi{Proof of Theorem~\ref{d:larger}}{定理~\ref{d:larger} 的证明}]
\Bi{If $\mu<\infty$, fix $v>\mu$. For the $O(\log(2N))$ convergents of denominator at most $\sqrt N$ we have}%
{若 $\mu<\infty$，固定 $v>\mu$。对分母不超过 $\sqrt N$ 的 $O(\log(2N))$ 个收敛分数，有}
\[
 W_j\abs{\kerf(Nd_j)}
 \ll \min(B_j,N/q_j^2)^{3/2}
 \ll_{\alpha,v}\min(q_j^{v-2},N/q_j^2)^{3/2}\le N^{R(v)} .
\]
\Bi{Here the last two powers balance at $q_j=N^{1/v}$. The tail is $O(1)$, so letting $v\downarrow\mu$ gives the upper bound, including equality when $\mu=2$. For $\mu=\infty$ the direct estimate from \eqref{d:sum} is $O(N^{3/2})$.}%
{最后两幂在 $q_j=N^{1/v}$ 处平衡。尾部为 $O(1)$，令 $v\downarrow\mu$ 得上界，当 $\mu=2$ 时已有等号。若 $\mu=\infty$，由 \eqref{d:sum} 直接得 $O(N^{3/2})$。}

\Bi{Suppose $\mu>2$. By the definition and Legendre's criterion, we can take a sequence of indices $j\to\infty$ with $\log B_j/\log q_j\to\mu-2$. Write}%
{下设 $\mu>2$。由定义和 Legendre 判据，可取一列指标 $j\to\infty$ 使 $\log B_j/\log q_j\to\mu-2$。记}
\begin{equation}\label{d:subseq}
 k_j=\lceil\log(1/d_j)\rceil,\qquad
       1\le 2^{k_j}d_j<2,\qquad \frac{\log W_j}{k_j}\longrightarrow R(\mu).
\end{equation}
\Bi{If $\mu<\infty$, choose $v>\mu$ close enough to $\mu$ that $(v-2)/(v-1)<\mu-2$. For $r<j$,}%
{若 $\mu<\infty$，取充分接近 $\mu$ 的 $v>\mu$，使 $(v-2)/(v-1)<\mu-2$。对 $r<j$ 有}
\begin{equation}\label{d:prior}
 B_r\ll_{\alpha,v}\min(q_r^{v-2},q_j/q_r)
                         \le q_j^{(v-2)/(v-1)} .
\end{equation}

\Bi{For $\mu=\infty$ use $B_r\le2q_j$ instead. In either case the $O(\log q_j)$ earlier terms satisfy, eventually along this sequence,}%
{若 $\mu=\infty$，则用 $B_r\le2q_j$。两种情形下，对前面 $O(\log q_j)$ 项沿此列最终都有}
\begin{equation}\label{d:smallpast}
             1+\sum_{r<j} W_r\le W_j/k_j .
\end{equation}
\Bi{Take $N=2^{k_j-3}$. Now $Nd_j\in[1/8,1/4]$, where the kernel has a positive minimum. Since $N\asymp q_j^2 B_j$ and $q_{j+1}\ge q_j B_j/2$, all later terms contribute $O(B_j^{-3/2})$. The error $O(k_j)$ in \eqref{d:expand} is $o(W_j)$. Hence $\abs{S_\alpha(N)}\gg W_j$, and at least one sign realizes the asserted exponent by \eqref{d:subseq}.}%
{取 $N=2^{k_j-3}$。此时 $Nd_j\in[1/8,1/4]$，核在该区间有正的最小值。因 $N\asymp q_j^2 B_j$ 且 $q_{j+1}\ge q_j B_j/2$，所有后项贡献为 $O(B_j^{-3/2})$。\eqref{d:expand} 的误差 $O(k_j)$ 为 $o(W_j)$。所以 $\abs{S_\alpha(N)}\gg W_j$，由 \eqref{d:subseq} 至少一个符号达到所述指数。}
\end{prf}

\section{\Bi{Rational points in one stage}{单层中的有理点}}\label{d:stage}

\Bi{We construct the set of Theorem~\ref{d:lower} with $s=-1$. Two real parameters $2<M<U<\infty$ control a single stage. The first will prescribe the quality of a rational approximation and the second the time at which a large negative contribution appears. Put}%
{先对 $s=-1$ 构造定理~\ref{d:lower} 中的集合。单层用两个实参数 $2<M<U<\infty$。第一个指定有理逼近的强度，第二个指定大负贡献出现的时刻。置}
\begin{equation}\label{d:parameters}
 \tau=M-2,\qquad \nu=\frac{2U}{U-\tau}\in(2,M),\qquad
 M_i=(2^{i+1}-1)M\quad(i\ge0).
\end{equation}
\Bi{Assume $M_L<U<M_{L+1}$ for an integer $L\ge0$. All parameters of this stage are fixed as the integer $n\to\infty$. Define}%
{假设对某整数 $L\ge0$ 有 $M_L<U<M_{L+1}$。本层的各参数固定，让整数 $n\to\infty$。定义}
\begin{equation}\label{d:scales}
 \begin{gathered}
 Q=2^n,\qquad h=\lfloor\sqrt n\rfloor,\qquad K=\lfloor Un\rfloor,
                    \qquad k_0=\lceil Mn\rceil,\\
 k_i=2k_{i-1}+k_0+ih\quad(1\le i\le L),\qquad
 t_i=2^{k_0+ih}\quad(0\le i\le L),\\
 \beta_i=\sum_{0\le j<i}2^{-k_j},\qquad
 a=5/7,\qquad z_i=a\beta_i\quad(0\le i\le L+1),\qquad z=z_{L+1}.
 \end{gathered}
\end{equation}
\Bi{Here $k_i=M_i n+O_L(h)$ and $K-k_L\to\infty$. Take a reduced $p/q$ in an interval of length at most two, with $Q\le q<2Q$ prime. Consider}%
{此处 $k_i=M_i n+O_L(h)$ 且 $K-k_L\to\infty$。在长度至多为二的区间中取既约 $p/q$，其中 $Q\le q<2Q$ 为素数。考虑}
\begin{equation}\label{d:theta}
 \alpha=p/q+z+\theta 2^{-K},\qquad 1/4\le\theta\le3/4,\qquad
 C_i=p/q+z_i\quad(0\le i\le L+1).
\end{equation}
\Bi{For rational $w$ use $d(w),B(w)$ with its reduced denominator, putting $B(w)=\infty$ when $d(w)=0$. For $i>0$, the denominator of $C_i$ is $q2^{k_{i-1}}$ or $7q2^{k_{i-1}}$, since $2^{k_{i-1}}\beta_i$ is odd and $q>7$. Thus}%
{对有理数 $w$ 用其既约分母计算 $d(w),B(w)$，若 $d(w)=0$ 则置 $B(w)=\infty$。当 $i>0$ 时，因 $2^{k_{i-1}}\beta_i$ 为奇数且 $q>7$，$C_i$ 的分母为 $q2^{k_{i-1}}$ 或 $7q2^{k_{i-1}}$。故}
\begin{equation}\label{d:stagesize}
 \begin{gathered}
 d(C_i)\sim a2^{-k_i},\qquad B(C_i)\asymp t_i/Q^2
                       \asymp Q^\tau 2^{ih}\quad(0\le i\le L),\\
 B(C_{L+1})\ll Q^{U-2-2M_L}=Q^{\tau-(M_{L+1}-U)}.
 \end{gathered}
\end{equation}

\Bi{For irrational $\alpha$ the points $C_0,\ldots,C_L$ are therefore convergents from below. Choose}%
{故对无理数 $\alpha$，$C_0,\ldots,C_L$ 都是从下方逼近的收敛分数。取}
\begin{equation}\label{d:cutoffs}
 \begin{gathered}
 0<\gamma<\tfrac14\min(\tau,U-2),\qquad
 T=2^{K/2}Q^{-\gamma},\\
 0<\varepsilon<\tfrac14\min(\tau,M_{L+1}-U).
 \end{gathered}
\end{equation}
\Bi{Then $T>2Q$ and the denominators of $C_0,\ldots,C_L$ are below $T$. For $L\ge1$ use $M_L/2=M_{L-1}+1+\tau/2$. Constants in estimates for this stage may depend on $M,U,\gamma,\varepsilon$.}%
{则 $T>2Q$，且 $C_0,\ldots,C_L$ 的分母均小于 $T$。当 $L\ge1$ 时用 $M_L/2=M_{L-1}+1+\tau/2$。本层估计中的常数可依赖 $M,U,\gamma,\varepsilon$。}

\begin{lem}\label{d:fold}
\Bi{There is a closed interval $\Theta_n\subset[1/4,3/4]$ independent of $p/q$, of fixed positive length depending only on $L$, such that}%
{存在与 $p/q$ 无关的闭区间 $\Theta_n\subset[1/4,3/4]$，其长度为只依赖 $L$ 的正常数，满足}
\begin{equation}\label{d:negend}
         \kerf(2^K d(C_L))<-0.05\qquad(\theta\in\Theta_n).
\end{equation}
\Bi{Except for $O(Q^{2-\delta})$ choices of $p/q$ for some $\delta>0$, the following holds for every $\theta\in\Theta_n$. If a reduced fraction $w/v$ with $Q\le v\le T$ satisfies}%
{除至多 $O(Q^{2-\delta})$ 个 $p/q$ 外，其中 $\delta>0$，对每个 $\theta\in\Theta_n$ 都有以下结论。若既约分数 $w/v$ 满足 $Q\le v\le T$ 且}
\[
 w/v\notin\{C_0,\ldots,C_L\},\qquad B(w/v)>Q^{\tau-\varepsilon},
\]
\Bi{then for some $1\le i\le L$,}%
{则存在 $1\le i\le L$ 使}
\begin{equation}\label{d:assigned}
       B(w/v)\ll 2^{-h}B(C_i),\qquad d(w/v)\ll 2^{-k_i}.
\end{equation}
\Bi{In particular there are no such fractions for $L=0$.}%
{特别地，当 $L=0$ 时无此类分数。}
\end{lem}

\subsection{\Bi{Counting the lattice points}{格点计数}}
\begin{prf}[\Bi{Proof of Lemma~\ref{d:fold}, first part}{引理~\ref{d:fold} 的证明，第一部分}]
\Bi{Allow all $\theta\in[1/4,3/4]$, including values giving rational $\alpha$. By \eqref{d:stagesize} and \eqref{d:cutoffs} the candidate cannot be $C_{L+1}$. Group $v$ by $V\le v<2V$, $V=Q,2Q,\ldots$, $V\le T$. We have}%
{先容许所有 $\theta\in[1/4,3/4]$，包括使 $\alpha$ 为有理数的值。由 \eqref{d:stagesize} 和 \eqref{d:cutoffs}，候选点不可能是 $C_{L+1}$。将 $v$ 分入 $V\le v<2V$，其中 $V=Q,2Q,\ldots$ 且 $V\le T$。有}
\[
 \begin{gathered}
 d(w/v)\le\Delta=\max(Q^{-\tau+\varepsilon}V^{-2},2^{-K}),\\
 V^2\Delta\le Q^{-\delta_0},\qquad
                  \delta_0=\min(\tau-\varepsilon,2\gamma)>0.
 \end{gathered}
\]

\Bi{If $\Delta\ge2^{-k_0}$ then $1/(qv)\le\abs{w/v-p/q}\ll\Delta$, impossible as $q<2Q\le2V$. Choose the largest $i\in[0,L]$ with $2^{-k_i}>\Delta$. It follows that}%
{若 $\Delta\ge2^{-k_0}$，则 $1/(qv)\le\abs{w/v-p/q}\ll\Delta$，与 $q<2Q\le2V$ 矛盾。取使 $2^{-k_i}>\Delta$ 的最大下标 $i\in[0,L]$。于是}
\[
         \abs{w/v-C_i}\ll 2^{-k_i},\qquad \abs{w/v-C_{i+1}}\ll\Delta .
\]
\Bi{Let $D=1$ for $i=0$ and $D=2^{k_{i-1}}$ otherwise. Set $H=D\beta_i$, $J=2^{k_i}/D$. Then $D\mid J$ and $2^{k_i}\beta_{i+1}=JH+1$. Clearing the two differences gives nonzero integers}%
{若 $i=0$ 置 $D=1$，否则置 $D=2^{k_{i-1}}$。记 $H=D\beta_i$，$J=2^{k_i}/D$。则 $D\mid J$ 且 $2^{k_i}\beta_{i+1}=JH+1$。把两差式清除分母，得到非零整数}
\[
 \begin{aligned}
 x&=7D(qw-pv)-5Hqv,& \abs{x}&\le X=cDQV2^{-k_i},\\
 y&=Jx-5qv,& \abs{y}&\le Y=c\,2^{k_i}QV\Delta ,
 \end{aligned}
\]
\Bi{where $c$ is an absolute constant. They satisfy}%
{其中 $c$ 为绝对常数。它们满足}
\begin{equation}\label{d:lattice}
       x\equiv Hy\pmod D,\qquad XY/D\ll Q^{2-\delta_0}.
\end{equation}

\Bi{The congruence defines a lattice of determinant $D$. If the rectangle $[-X,X]\times[-Y,Y]$ contains two independent lattice vectors, it contains $O(XY/D)$ lattice points. Indeed, scale to the square $[-1,1]^2$ and let $\ell$ be the shortest nonzero vector length in the new lattice of determinant $\Delta_*=D/(XY)$. A shortest vector extends to a basis, so lattice lines parallel to it have spacing $\Delta_*/\ell$. Independence within the square gives $\ell,\Delta_*/\ell\le\sqrt2$. Thus the number of points is $O((1+\ell/\Delta_*)(1+1/\ell))=O(1/\Delta_*)$.}%
{同余式定义了行列式为 $D$ 的格。若矩形 $[-X,X]\times[-Y,Y]$ 内有两个独立格向量，则其中有 $O(XY/D)$ 个格点。事实上，缩放到方块 $[-1,1]^2$，记新格行列式为 $\Delta_*=D/(XY)$，最短非零格向量长为 $\ell$。最短向量可扩充为一组基，故与它平行的格线间距为 $\Delta_*/\ell$。方块中有两个独立格向量，故 $\ell,\Delta_*/\ell\le\sqrt2$。于是点数为 $O((1+\ell/\Delta_*)(1+1/\ell))=O(1/\Delta_*)$。}

\Bi{In this case discard every $p/q$ giving a solution with $q\nmid v$. Indeed $5qv=Jx-y$ has size $Q^{O(1)}$, so each pair $x,y$ allows only $O(1)$ primes $q\ge Q$ and determines $v$ for each of them. The first equation for $x$ determines $p\bmod q$ because $7Dv$ is invertible. We lose $O(Q^{2-\delta_0})$ choices by \eqref{d:lattice}.}%
{在这种情形下，删去给出 $q\nmid v$ 的解的所有 $p/q$。因为 $5qv=Jx-y$ 大小为 $Q^{O(1)}$，每对 $x,y$ 只容许 $O(1)$ 个素数 $q\ge Q$，且对每个素数确定了 $v$。由 $7Dv$ 可逆，关于 $x$ 的第一式确定了 $p\bmod q$。由 \eqref{d:lattice} 损失 $O(Q^{2-\delta_0})$ 个选择。}

\Bi{At most two directions $[x:y]$ remain per group. If independence failed, there is at most one. For $q\mid v$ the point $(x/q,y/q)$ is in the same lattice since $q$ is odd. Its coordinates are bounded by $X/Q,Y/Q$, so there is again at most one direction. Otherwise a nonzero determinant of absolute value at least $D$ would be bounded by $2XY/Q^2=o(D)$. Each direction fixes the translation}%
{每组至多剩两个方向 $[x:y]$。若无独立向量则至多一个。对 $q\mid v$，因 $q$ 为奇数，点 $(x/q,y/q)$ 仍在同一格中。其坐标受 $X/Q,Y/Q$ 控制，故也至多有一个方向。否则绝对值至少为 $D$ 的非零行列式将不超过 $2XY/Q^2=o(D)$。每个方向确定一个平移}
\[
            \xi=w/v-p/q=z_i+\frac{5x}{7D(Jx-y)} .
\]
\Bi{Its reduced denominator $d_*$ is at most $Q^{O(1)}$. Discard the primes $q\mid d_*$, losing $O(Q)$ more starting points per direction. Now $v=q d_*$. Across $O(\log Q)$ groups the total loss is $O(Q^{2-\delta})$ for some $\delta>0$.}%
{其既约分母 $d_*$ 不超过 $Q^{O(1)}$。删去素数 $q\mid d_*$，每个方向再损失 $O(Q)$ 个起点。此后 $v=q d_*$。共 $O(\log Q)$ 组，总损失为某个 $\delta>0$ 下的 $O(Q^{2-\delta})$。}
\end{prf}

\subsection{\Bi{Folding and the terminal interval}{折叠与末端区间}}
\begin{prf}[\Bi{Completion of the proof of Lemma~\ref{d:fold}}{引理~\ref{d:fold} 证明的续篇}]
\Bi{Let $b_*$ be the reduced denominator of $\xi/a$. Then $d_*/7\le b_*\le5d_*$. By $\abs{\xi-z}\ll\Delta$,}%
{设 $\xi/a$ 的既约分母为 $b_*$。则 $d_*/7\le b_*\le5d_*$。由 $\abs{\xi-z}\ll\Delta$ 得}
\[
       b_*^2\abs{\xi/a-\beta_{L+1}}\ll d_*^2\Delta
                                  \ll Q^{-2-\delta_0}.
\]

\Bi{Thus $\xi/a$ is a convergent of $\beta_{L+1}$ by Legendre's criterion. This works for either finite expansion of the rational target. Append an irrational tail with first partial quotient so large that the strict bound $1/(2b_*^2)$ for the error persists and all new denominators exceed $b_*$. The desired convergent must already occur in the chosen expansion.}%
{故由 Legendre 判据，$\xi/a$ 为 $\beta_{L+1}$ 的收敛分数。这对有理目标的任一种有限展开均成立。在末尾接上无理尾部，令其第一项充分大，使误差仍严格小于 $1/(2b_*^2)$ 且新增分母均大于 $b_*$。于是所求收敛分数必已出现在选定的展开中。}

\Bi{We use the continued-fraction folding identity of Mendès France, in the form of \cite[Proposition~3]{vP}. Start with $\beta_1=[0;t_0-1,1]$ and always end at an even index. Given $\beta_i=[0;b_1,\ldots,b_l]$ for $1\le i\le L$, append}%
{使用 Mendès France 的连分数折叠恒等式，形式见 \cite[Proposition~3]{vP}。从 $\beta_1=[0;t_0-1,1]$ 开始，始终让末下标为偶数。已知 $\beta_i=[0;b_1,\ldots,b_l]$，其中 $1\le i\le L$，在末尾接上}
\begin{equation}\label{d:foldword}
                 t_i-1,\ 1,\ b_l-1,\ b_{l-1},\ldots,b_1 .
\end{equation}
\Bi{If $b_l=1$, merge $1,0,b_{l-1}$ to $1+b_{l-1}$. To verify the identity, the complete quotient being appended is $t_i-[0;b_l,\ldots,b_1]$, where the subtracted fraction is the ratio of the penultimate denominator to the final denominator $2^{k_{i-1}}$. The determinant formula for convergents gives the positive increment $1/(t_i2^{2k_{i-1}})=2^{-k_i}$. Thus \eqref{d:foldword} gives $\beta_{i+1}$ and the final length is bounded in terms of $L$.}%
{若 $b_l=1$，把 $1,0,b_{l-1}$ 合为 $1+b_{l-1}$。验证时，所接的完整商为 $t_i-[0;b_l,\ldots,b_1]$，其中减去的分数即倒数第二个分母与末分母 $2^{k_{i-1}}$ 的比。收敛分数的行列式恒等式给出正增量 $1/(t_i2^{2k_{i-1}})=2^{-k_i}$。故 \eqref{d:foldword} 得到 $\beta_{i+1}$，最终长度有只依赖 $L$ 的上界。}

\Bi{The intermediate point $[0;t_0-1]$ has next partial quotient one, so cannot have the required small error. Every remaining possibility other than the prescribed $\beta_i$ first occurs at a step $1\le i\le L$, having already passed the digit $t_i-1$. Its next partial quotient is at most $t_{i-1}+O_L(1)$ by the construction. The convergent bounds then give}%
{中间点 $[0;t_0-1]$ 的下一项为一，不能有上述小误差。除指定的 $\beta_i$ 外，其余候选均在某步 $1\le i\le L$ 首次出现，已经读过了 $t_i-1$。由构造，它的下一项至多为 $t_{i-1}+O_L(1)$。收敛分数估计给出}
\begin{equation}\label{d:folderror}
 b_*\ge(t_i-1)2^{k_{i-1}},\qquad
 \frac1{b_*^2\abs{\xi/a-\beta_{L+1}}}\ll t_{i-1},\qquad
                         \abs{\xi-z}\ll 2^{-k_i}.
\end{equation}
\Bi{For the last inequality use the error bound $b_*^{-2}$.}%
{最后一式用了误差上界 $b_*^{-2}$。}

\Bi{To prevent the shift $\theta2^{-K}$ from cancelling this error, first take}%
{为防平移 $\theta2^{-K}$ 抵消此误差，先取}
\[
       \theta_0=9/8-\fr{a2^{K-k_L}},\qquad
                  \theta_0\le\theta\le\theta_0+1/64 .
\]
\Bi{The fractional part is $3/7,5/7$ or $6/7$, so this interval is contained in $[1/4,3/4]$. The sine in \eqref{d:kernelbounds} at $2^K d(C_L)$ is at most $-\cos(\pi/32)$. As $K-k_L\to\infty$ this gives \eqref{d:negend}. Cut this interval at all points $2^K(aP-z)$ for convergents $P$ of the chosen expansion of $\beta_{L+1}$. In the middle half of a longest gap take a closed interval $\Theta_n$ of a fixed positive length depending only on $L$. Its distance from all the cutting points, including those outside the original interval, is bounded below in terms of $L$.}%
{小数部分为 $3/7,5/7$ 或 $6/7$，故该段包含于 $[1/4,3/4]$。在 $2^K d(C_L)$ 处，\eqref{d:kernelbounds} 中的正弦值至多为 $-\cos(\pi/32)$。因 $K-k_L\to\infty$，得到 \eqref{d:negend}。用 $\beta_{L+1}$ 所选展开的全部收敛分数 $P$ 对应的点 $2^K(aP-z)$ 分割此段。在最长间隙的中间一半取闭区间 $\Theta_n$，使长度为只依赖 $L$ 的正常数。它到所有分割点的距离均有只依赖 $L$ 的正下界，包括原段以外的点。}

\Bi{For the remaining candidates $d(w/v)=\abs{z-\xi+\theta2^{-K}}\gg_L 2^{-K}$, so $\abs{\xi-z}\ll_L d(w/v)$. Conversely $d(w/v)\ll_L2^{-k_i}$ by \eqref{d:folderror}. Since $v=q d_*$, we obtain $B(w/v)\ll_L t_{i-1}/Q^2\ll_L2^{-h}B(C_i)$, as required.}%
{对剩余候选有 $d(w/v)=\abs{z-\xi+\theta2^{-K}}\gg_L 2^{-K}$，故 $\abs{\xi-z}\ll_L d(w/v)$。反向由 \eqref{d:folderror} 得 $d(w/v)\ll_L2^{-k_i}$。因 $v=q d_*$，得到 $B(w/v)\ll_L t_{i-1}/Q^2\ll_L2^{-h}B(C_i)$，证毕。}
\end{prf}

\section{\Bi{Controlling the sign and joining stages}{符号控制与层间连接}}\label{d:join}

\Bi{Retain $p/q$ and $\Theta_n$ as in Lemma~\ref{d:fold}. For irrational $\alpha$ as in \eqref{d:theta} with $\theta\in\Theta_n$ write}%
{取引理~\ref{d:fold} 保留的 $p/q$ 与 $\Theta_n$。对 \eqref{d:theta} 中 $\theta\in\Theta_n$ 对应的无理 $\alpha$，记}
\[
 \mathcal S(N)=\sum_{Q\le q_j\le T}\epsilon_jW_j\kerf(Nd_j),\qquad
                  W_i^*=B(C_i)^{3/2}\quad(0\le i\le L).
\]

\begin{lem}\label{d:stagesign}
\Bi{For sufficiently large $n$ and all powers of two $N\ge1$,}%
{当 $n$ 充分大时，对所有二幂 $N\ge1$ 有}
\begin{equation}\label{d:stagethree}
 \begin{aligned}
  \abs{\mathcal S(N)}&\ll W_L^*\asymp 2^{(3/2)(\tau n+Lh)},\\
       \mathcal S(N)&\ge-O(n)\qquad(N\le2^{K-20}),\\
     \mathcal S(2^K)&\le -0.04 W_L^* .
 \end{aligned}
\end{equation}
\end{lem}

\begin{prf}
\Bi{There are only $O_U(n)$ convergents in this stage. For those before $p/q$ we have $B_j\le 2q/q_j<4$, so set aside an error $O(n)$. All later ones have $d_j\le d(C_0)$ by the decreasing errors of convergents. Put $y_i=N2^{-k_i}$. Group the unprescribed terms after $p/q$ with $B_j\le Q^{\tau-\varepsilon}$ at $i=0$ and the others according to \eqref{d:assigned}. By \eqref{d:kernelbounds}, \eqref{d:stagesize} and \eqref{d:assigned}, the absolute sum in group $i$ is at most}%
{本层只有 $O_U(n)$ 个收敛分数。对 $p/q$ 之前的各项有 $B_j\le 2q/q_j<4$，先搁置这笔 $O(n)$ 的误差。其后各项因收敛分数的误差递减，均有 $d_j\le d(C_0)$。记 $y_i=N2^{-k_i}$。把 $p/q$ 之后未指定的项中 $B_j\le Q^{\tau-\varepsilon}$ 的列入第 $i=0$ 组，其余按 \eqref{d:assigned} 分组。由 \eqref{d:kernelbounds}、\eqref{d:stagesize} 与 \eqref{d:assigned}，第 $i$ 组的绝对和至多为}
\begin{equation}\label{d:grouperror}
 O\big(n(2^{-3h/2}+Q^{-3\varepsilon/2})\big)\,
                              W_i^*\min(1,y_i^{5/2}).
\end{equation}
\Bi{The prefactor tends to zero. As $W_{i-1}^*/W_i^*\ll 2^{-3h/2}$ for $i>0$, this proves the first and last claims in \eqref{d:stagethree} using \eqref{d:negend}.}%
{前面的因子趋于零。当 $i>0$ 时有 $W_{i-1}^*/W_i^*\ll 2^{-3h/2}$，结合 \eqref{d:negend} 就得到 \eqref{d:stagethree} 的首尾两式。}

\Bi{Assume $N\le2^{K-20}$. If $y_i\le1/2$, then $Nd(C_i)\asymp y_i$ and $Nd(C_i)<1/2$ for large $n$. Hence $\kerf(Nd(C_i))\gg y_i^{5/2}$, since $\kerf(t)/t^{5/2}$ has a positive limit at zero and stays positive up to $1/2$. Thus this prescribed term dominates \eqref{d:grouperror}. If all $y_i\le1/2$ we are done.}%
{设 $N\le2^{K-20}$。若 $y_i\le1/2$，则 $Nd(C_i)\asymp y_i$，且当 $n$ 充分大时 $Nd(C_i)<1/2$。因 $\kerf(t)/t^{5/2}$ 在零点有正极限，且到 $1/2$ 为止均为正，故 $\kerf(Nd(C_i))\gg y_i^{5/2}$。于是该指定项足以吸收 \eqref{d:grouperror}。若全部 $y_i\le1/2$，即已证完。}

\Bi{Otherwise take the last $i$ with $y_i\ge2^{-20}$. All later terms and their groups have just been handled. If $y_i\le1/2$ then $\kerf(Nd(C_i))$ has an absolute positive lower bound. In the other case $y_i\ge1$, because $y_i$ is a power of two, and}%
{否则取满足 $y_i\ge2^{-20}$ 的最后一个 $i$。之后各项及其组已由上段处理。若 $y_i\le1/2$，则 $\kerf(Nd(C_i))$ 有绝对正下界。其余情形因 $y_i$ 为二幂，有 $y_i\ge1$，且}
\[
       \abs{Nd(C_i)-a y_i}\le a\sum_{j=i+1}^L y_j+2^{-20}
                                               \le3\cdot2^{-20}.
\]
\Bi{Lemma~\ref{d:phaselemma} gives $\kerf(Nd(C_i))>0.0009$. In either case the $i$th prescribed term with its group contributes at least $c W_i^*$ for some $c>0$, dominating all earlier prescribed terms and their groups even if their signs have changed. Restoring the $O(n)$ error proves the lemma.}%
{由引理~\ref{d:phaselemma} 得 $\kerf(Nd(C_i))>0.0009$。两种情形下第 $i$ 个指定项及其组的贡献都至少为某个 $c>0$ 下的 $c W_i^*$，即使先前指定项及其组已经变号也足以吸收。恢复 $O(n)$ 误差即得结论。}
\end{prf}

\begin{lem}\label{d:children}
\Bi{Fix a closed parent interval of length $0<r\le1$ and a cutoff $P\ge1$. Suppose}%
{固定长 $0<r\le1$ 的闭父区间和下截止 $P\ge1$。设}
\begin{equation}\label{d:link}
                     P^{-\nu}+rP^{2-\nu}\le c_\nu r
\end{equation}
\Bi{for a sufficiently small $c_\nu>0$. For all sufficiently large $n$, at least $c\,rQ^2/n$ closed child intervals \eqref{d:theta}, $\theta\in\Theta_n$, retained by Lemma~\ref{d:fold}, lie inside this parent and satisfy throughout}%
{其中 $c_\nu>0$ 充分小。则当 $n$ 充分大时，父区间内部有至少 $c\,rQ^2/n$ 个引理~\ref{d:fold} 保留的闭子区间 \eqref{d:theta}，$\theta\in\Theta_n$，其上处处满足}
\begin{equation}\label{d:gap}
 \abs{\alpha-w/v}\ge v^{-\nu}\quad
                  (P\le v<Q,\ \gcd(w,v)=1).
\end{equation}

\Bi{They are separated by at least $1/(8Q^2)$ and every interval of length $R\ge1/Q$ meets $O(RQ^2/n)$ of them. Here $c>0$ and the implied constant are absolute.}%
{子区间之间的距离至少为 $1/(8Q^2)$，且任意长 $R\ge1/Q$ 的区间至多与其中的 $O(RQ^2/n)$ 个相交。这里 $c>0$ 和隐含常数均为绝对常数。}
\Bi{We will also use the lemma with arbitrary fixed $M,\nu>2$ and a single closed interval assigned to each prime centre $p/q$, all its points within $O(Q^{-M})$ of that centre. In this version no preliminary deletions are needed.}%
{下文还使用如下版本。任取固定的 $M,\nu>2$，给每个素数分母中心 $p/q$ 配一个闭区间，其中各点距该中心均为 $O(Q^{-M})$。此时不需要预先删点。}
\end{lem}

\begin{prf}
\Bi{Start with the reduced $p/q$ in the middle half of the parent with $Q\le q<2Q$ prime. Each prime gives $rq/2+O(1)$ starting points, hence their number is at least $c' rQ^2/n$ by the prime number theorem. Their spacing is at least $1/(4Q^2)$ and both the shift and the interval length are $o(Q^{-2})$. Counting $O(1+RQ)$ starting points per prime gives the claimed local bound when $R\ge1/Q$. Lemma~\ref{d:fold} discards $o(rQ^2/n)$ choices.}%
{先在父区间中间一半取所有既约 $p/q$，其中 $Q\le q<2Q$ 为素数。每个素数给出 $rq/2+O(1)$ 个起点，故由素数定理共有至少 $c' rQ^2/n$ 个。其间距至少为 $1/(4Q^2)$，而平移和区间长度均为 $o(Q^{-2})$。逐个素数计数至多 $O(1+RQ)$ 个起点，当 $R\ge1/Q$ 时得到所述局部上界。引理~\ref{d:fold} 删去 $o(rQ^2/n)$ 个选择。}

\Bi{If \eqref{d:gap} fails anywhere in a child, $v<Q$ gives}%
{若某子区间中有一点违反 \eqref{d:gap}，由 $v<Q$ 得}
\[
       \frac1{2Qv}\le\abs{p/q-w/v}\le O(Q^{-M})+v^{-\nu}.
\]
\Bi{Since $M>2$, the first term on the right is negligible relative to the lower bound, so $v\ll Q^{1/(\nu-1)}$ and $\abs{p/q-w/v}\le 2v^{-\nu}$. In a band $V\le v<2V$, $V=2^jP$, $j\ge0$, there are $O(1+rV^2)$ possible centres $w/v$, by spacing in the parent enlarged by $O(V^{-\nu})$. For $V\le Q^{1/3}$ count per prime. The number of affected starting points in this band is at most}%
{因 $M>2$，右边第一项相对左端下界可忽略，故 $v\ll Q^{1/(\nu-1)}$ 且 $\abs{p/q-w/v}\le 2v^{-\nu}$。在每个分母段 $V\le v<2V$，其中 $V=2^jP$，$j\ge0$，把父区间扩宽 $O(V^{-\nu})$ 后用间距估计，候选中心 $w/v$ 至多有 $O(1+rV^2)$ 个。当 $V\le Q^{1/3}$ 时逐个素数计数，该段影响的起点数至多为}
\[
             O\big((1+rV^2)(Q/n)(1+Q V^{-\nu})\big).
\]

\Bi{Summing the terms without $V^{-\nu}$ costs $O((\log Q+rQ^{2/3})Q/n)=o(rQ^2/n)$. The others sum to $O_\nu((Q^2/n)(P^{-\nu}+rP^{2-\nu}))$, small enough by \eqref{d:link}. For $V>Q^{1/3}$ use spacing among all starting points, at a cost per band of}%
{不含 $V^{-\nu}$ 的项共 $O((\log Q+rQ^{2/3})Q/n)=o(rQ^2/n)$。其余项共 $O_\nu((Q^2/n)(P^{-\nu}+rP^{2-\nu}))$，由 \eqref{d:link} 足够小。当 $V>Q^{1/3}$ 时使用全体起点的间距，每段至多损失}
\[
                     O\big((1+rV^2)(1+Q^2 V^{-\nu})\big).
\]
\Bi{As $V\ll Q^{1/(\nu-1)}$ and $\nu>2$, their sum is}%
{因 $V\ll Q^{1/(\nu-1)}$ 且 $\nu>2$，这些段的总损失为}
\[
 O_\nu\big(\log Q+rQ^{2/(\nu-1)}+Q^{2-\nu/3}+rQ^{2+(2-\nu)/3}\big)
                                  =o(rQ^2/n).
\]
\Bi{This leaves the required number of children.}%
{所以保留的子区间数符合要求。}
\end{prf}

\section{\Bi{The limiting exponents and measures}{极限指数与测度}}\label{d:cantor}

\begin{prf}[\Bi{Proof of Theorem~\ref{d:lower}}{定理~\ref{d:lower} 的证明}]
\Bi{We prove the result for $s=-1$. For $s=+1$ use $f'_{i,\epsilon}=f_{i,-\epsilon}$ on $-I$, keeping $G_i,h_i$ unchanged, before reflecting. Write $g=bR(m)$ and $\nu_0=2/(1-2g/3)$. Then $2\le\nu_0<m$ and $R(\nu_0)=g$. First fix the parameters of all stages, writing $M,U,\nu$ for their values at stage $j$. Each uses $Q=2^n$ and prime centres as in Lemma~\ref{d:children}.}%
{先证 $s=-1$ 的情形。对 $s=+1$，在 $-I$ 上改用 $f'_{i,\epsilon}=f_{i,-\epsilon}$，保持 $G_i,h_i$ 不变，再作反射。记 $g=bR(m)$，$\nu_0=2/(1-2g/3)$，则 $2\le\nu_0<m$ 且 $R(\nu_0)=g$。先固定所有层的参数，用 $M,U,\nu$ 表示它们在第 $j$ 层的值。各层均取 $Q=2^n$，素数分母中心同引理~\ref{d:children}。}

\say{Odd stages.}{奇数层。}
\Bi{Use Section~\ref{d:stage}. For finite $m$ take $M>m$ tending to $m$ and let $U>M$ approach $m/b$ from below, tending to infinity if $b=0$. For infinite $m$ take $M\to\infty$, $U>M$ with $(M-2)/U$ approaching $b$ from above. In the latter case also take $R(M)$ larger than the first $j$ upper limits for the positive sign in \eqref{d:gauge}. In both cases avoid $U=M_i$. Thus along odd stages}%
{使用第~\ref{d:stage} 节的构造。若 $m$ 有限，取 $M>m$ 趋于 $m$，使 $U>M$ 从下方趋于 $m/b$，若 $b=0$ 则令 $U$ 趋于无穷。若 $m$ 无穷，取 $M\to\infty$，$U>M$，使 $(M-2)/U$ 从上方趋于 $b$，并令 $R(M)$ 大于 \eqref{d:gauge} 中正号的前 $j$ 个上极限。两种情形均避开 $U=M_i$。于是沿奇数层有}
\begin{equation}\label{d:limits}
 2/U>d_0,\quad 2/U\to d_0,\qquad
 R(\nu)=3(M-2)/(2U)>g,\quad \nu\to\nu_0.
\end{equation}

\say{Even stages.}{偶数层。}
\Bi{Take $\nu_0<M<m$ with $M\to\nu_0$, set $U=M$, $\nu=(\nu_0+M)/2$ and use only the interval}%
{取 $\nu_0<M<m$ 且 $M\to\nu_0$，置 $U=M$，$\nu=(\nu_0+M)/2$，只用区间}
\begin{equation}\label{d:single}
 K=\lfloor Un\rfloor,\qquad \alpha=p/q-\theta2^{-K},
                         \qquad 1/8\le\theta\le1/4 .
\end{equation}
\Bi{Again $2/U>d_0$ and $\nu\to\nu_0$. Here $R(M)>g$ tends to $g$. In both types of stage $2<\nu<M$. Use $T=2^{K/2}Q^{-\gamma}$ with $0<\gamma<(M-2)/4$, respecting \eqref{d:cutoffs} on odd stages. Take $\gamma$ small enough that the exponent $\nu_{j+1}$ of the next gap satisfies}%
{仍有 $2/U>d_0$，$\nu\to\nu_0$。此时 $R(M)>g$ 且趋于 $g$。两种层均有 $2<\nu<M$。取 $T=2^{K/2}Q^{-\gamma}$，其中 $0<\gamma<(M-2)/4$，奇数层还须遵守 \eqref{d:cutoffs}。取 $\gamma$ 足够小，使下一间隔指数 $\nu_{j+1}$ 满足}
\[
                      (U/2-\gamma)\nu_{j+1}>U .
\]

\Bi{Start with a closed interval inside $I$ of length $0<r_0\le1$ and take $P$ large enough for \eqref{d:link}. At stage $j$ apply Lemma~\ref{d:children} with common $n=n_j$ for all parents. Write $Q_j=2^{n_j}$, $T_j=T$ and $r_j\asymp_j Q_j^{-U}$ for the common length of the children, using $\Theta_n$ on odd stages. Use $P=T_j$ for the next stage. The last inequality gives $T_j^{-\nu_{j+1}}/r_j\to0$ for fixed $j$ as $n\to\infty$, so both terms of \eqref{d:link} are small enough for the next application. Require $Q_j>T_{j-1}$ from the second stage on and $\log(1/r_{j-1})=o(n_j)$. Whenever a normalized error tends to zero for fixed $j$ with the previous choices fixed, we can impose a bound $1/j$ on it, including logarithms of stage constants divided by $n_j$. Only finitely many such requirements arise at each stage.}%
{从 $I$ 内长 $0<r_0\le1$ 的闭区间开始，取充分大的 $P$ 满足 \eqref{d:link}。第 $j$ 层对所有父区间用共同的 $n=n_j$ 应用引理~\ref{d:children}。记 $Q_j=2^{n_j}$，$T_j=T$，子区间的共同长度为 $r_j\asymp_j Q_j^{-U}$，奇数层使用 $\Theta_n$。下一层用 $P=T_j$。由上式，固定 $j$ 而 $n\to\infty$ 时 $T_j^{-\nu_{j+1}}/r_j\to0$，故可使 \eqref{d:link} 两项对下一层充分小。从第二层起要求 $Q_j>T_{j-1}$，并使 $\log(1/r_{j-1})=o(n_j)$。凡固定 $j$ 和此前选择后能趋零的归一化误差，均可令其不超过 $1/j$，包括层常数的对数除以 $n_j$。每层只有有限个此类要求。}

\Bi{The nested intervals define a nonempty compact set $F$. Every point is irrational, since its distance to each successive centre is $O(Q^{-M})$ whereas a fixed rational is separated by $\gg 1/q$ for all large prime $q$. On even stages $B(p/q)\asymp Q^{M-2}$ and the next convergent denominator is $\gg Q^{M-1}>T$. Convergents in $[Q,q)$ have $B<4$. Thus the convergents of this stage contribute in absolute sum at most}%
{嵌套区间定义非空紧集 $F$。各点均无理，因为到各层中心的距离为 $O(Q^{-M})$，而固定有理数对充分大的素数 $q$ 与中心相距 $\gg 1/q$。偶数层中 $B(p/q)\asymp Q^{M-2}$，下一个收敛分母 $\gg Q^{M-1}>T$。分母在 $[Q,q)$ 内的收敛分数满足 $B<4$。故这一层收敛分数的绝对贡献至多为}
\[
 O_j(n)+O\big(\min(Q^{M-2},N/Q^2)^{3/2}\big)
                                      \ll_j n+N^{R(M)} .
\]
\Bi{On both kinds of stage every reduced fraction of denominator in $[Q,T]$ satisfies $B\le Q^{M-2+o(1)}$, using \eqref{d:stagesize} and Lemma~\ref{d:fold} on odd stages. Combining this with \eqref{d:gap} and the approximation at odd-stage centres gives $\mu=m$ on $F$.}%
{两种层中分母在 $[Q,T]$ 内的每个既约分数均满足 $B\le Q^{M-2+o(1)}$，其中奇数层用 \eqref{d:stagesize} 和引理~\ref{d:fold}。结合 \eqref{d:gap} 以及奇数层中心处的逼近，得到 $F$ 上 $\mu=m$。}

\Bi{To bound the negative part in \eqref{d:expand}, each convergent of denominator $v$ in the gap before stage $j$ contributes at most a constant times}%
{为估计 \eqref{d:expand} 的负部，先看第 $j$ 层前的间隔，其中分母为 $v$ 的每个收敛分数的贡献绝对值至多为下式的常数倍}
\[
                 \min(v^{\nu_j-2},N/v^2)^{3/2}\le N^{R(\nu_j)}.
\]
\Bi{Count gap terms only up to $\sqrt N$, but count an entire stage when $Q_j\le\sqrt N$. The omitted convergents cost $O(1)$ by Lemma~\ref{d:expansion}. For dyadic $N$, odd stages with $N\le2^{K-20}$ contribute at worst $-O_j(n)$ by \eqref{d:stagethree}. Otherwise their absolute contribution is $\le N^{R(\nu_j)+o(1)}$ by \eqref{d:limits}. On even stages we just proved the required bound with $R(M)\to g$. The included stages and gap terms number $O(1+\log N)$ and $O_j(n)=N^{o(1)}$ for late included stages. A fixed initial segment is bounded at each angle. Hence $\Gamma_-\le g$.}%
{间隔项只计至 $\sqrt N$，但只要 $Q_j\le\sqrt N$ 就计入整层。由引理~\ref{d:expansion}，略去的收敛分数只耗费 $O(1)$。对二幂 $N$，若 $N\le2^{K-20}$，则奇数层由 \eqref{d:stagethree} 贡献至少 $-O_j(n)$。否则其绝对贡献由 \eqref{d:limits} 不超过 $N^{R(\nu_j)+o(1)}$。偶数层刚才已得到所需上界，其中 $R(M)\to g$。计入的层及间隔项共 $O(1+\log N)$ 个，且对计入的晚层有 $O_j(n)=N^{o(1)}$。固定初段在每个角上均有界。因此 $\Gamma_-\le g$。}

\say{Common windows.}{共同窗口。}
\Bi{Take $D=k_0-1$ on odd stages and $D=K$ on even ones. The centre $p/q$ has sign $\epsilon_j$ from Theorem~\ref{d:lower} and weight $W\asymp Q^{3(M-2)/2}$, with $2^D d\in[1/8,1/2]$. Indeed on odd stages $2^D d\to5/14$. Put}%
{奇数层取 $D=k_0-1$，偶数层取 $D=K$。中心 $p/q$ 的符号为定理~\ref{d:lower} 中的 $\epsilon_j$，权重为 $W\asymp Q^{3(M-2)/2}$，且 $2^D d\in[1/8,1/2]$。事实上奇数层有 $2^D d\to5/14$。置}
\[
 H_j=\left\lceil\max\left\{\sqrt D,\,
           \max_{i\le j,\,1\le k\le D}h_i(k)\right\}\right\rceil,\qquad l_j=D-H_j.
\]
\Bi{For fixed $j$, $H_j=o(D)$ as $n\to\infty$. Impose $H_j/D<1/(j+2)$ and strict increase of $l_j$. For every integer $2^{D-2H_j}\le N\le 2^D$, the centre contributes with the desired sign at least $cW2^{-5H_j}$ in \eqref{d:expand}, since $\kerf(t)\gg t^{5/2}$ up to $1/2$. The next denominator is $\gg q B$, so all later terms together cost $O(Q^{-3(M-2)/2})$. Earlier terms in the stage and the preceding gap cost}%
{固定 $j$ 而令 $n\to\infty$ 时，$H_j=o(D)$。要求 $H_j/D<1/(j+2)$ 且 $l_j$ 严格递增。对每个整数 $2^{D-2H_j}\le N\le2^D$，因 $\kerf(t)\gg t^{5/2}$ 在 $0<t\le1/2$ 成立，中心在 \eqref{d:expand} 中沿目标方向贡献至少 $cW2^{-5H_j}$。下一收敛分母 $\gg qB$，故其后全部项只耗费 $O(Q^{-3(M-2)/2})$。本层较早各项及此前紧邻的间隔共耗费}
\[
                         O_j\big(n Q^{3(\nu_j-2)/2}\big).
\]
\Bi{Its exponential rate per $D$ is at most $3(\nu_j-2)/(2M)<R(M)$, whereas $\log(W2^{-5H_j})/D\to R(M)$ for fixed $j$. The latter limit exceeds each of the first $j$ relevant upper limits in \eqref{d:gauge}, also after taking the running maximum over $k\le D$ since $R(M)>0$. Thus we can make the listed costs, the logarithmic error, the already fixed bounds for earlier stages and gaps, and the right side of \eqref{d:windows} together at most $W2^{-5H_j}/j$. Require $W2^{-5H_j}\ge j^2$. The finitely many initial denominators below the first cutoff have a uniform bound on the final compact set, which avoids rationals. This proves \eqref{d:windows}. At $N=2^{l_j}$ the same lower estimate gives $\Gamma_-\ge g$ and $\Gamma_+\ge R(m)$ by taking even and odd stages, respectively. Theorem~\ref{d:larger} supplies the remaining upper bound.}%
{按 $D$ 计，其指数率至多为 $3(\nu_j-2)/(2M)<R(M)$，而固定 $j$ 时 $\log(W2^{-5H_j})/D\to R(M)$。后一极限严格超过 \eqref{d:gauge} 中目标符号的前 $j$ 个上极限。因 $R(M)>0$，对 $k\le D$ 取历次最大值后也成立。故可使上述耗费、对数误差、更早各层和间隔已固定的上界以及 \eqref{d:windows} 右端之和至多为 $W2^{-5H_j}/j$。另要求 $W2^{-5H_j}\ge j^2$。首个截止点以下有限多个分母在最终的紧集上有统一上界，因为该集不含有理数。这就证明 \eqref{d:windows}。在 $N=2^{l_j}$ 处对偶数层和奇数层分别应用同一下界，得到 $\Gamma_-\ge g$ 和 $\Gamma_+\ge R(m)$。余下上界来自定理~\ref{d:larger}。}

\say{Measures.}{测度。}
\Bi{Fix $d_0<\sigma<1$. For each $G=G_i$ use the smaller gauge}%
{固定 $d_0<\sigma<1$。对每个 $G=G_i$ 使用较小的规范函数}
\[
                 G_*(r)=\inf_{0<t\le r}G(t)(r/t)^\sigma .
\]
\Bi{This is nondecreasing, as is seen by separating the old and new values of $t$ when enlarging $r$. The ratio $G_*(r)/r^\sigma$ is nonincreasing and $G_*(r)=r^{d_0+o(1)}$. Indeed for $0<\eta<\sigma-d_0$ the bound $G(t)\ge t^{d_0+\eta}$ for small $t$ passes to $G_*$.}%
{将 $r$ 增大时，分开考察原有和新增的 $t$ 即见该函数非减。比值 $G_*(r)/r^\sigma$ 非增，且 $G_*(r)=r^{d_0+o(1)}$。事实上对 $0<\eta<\sigma-d_0$，在充分小的 $t$ 上成立的下界 $G(t)\ge t^{d_0+\eta}$ 也适用于 $G_*$。}

\Bi{Distribute the mass of each parent equally among its children, giving a probability measure $\mathcal M$ on the limit set. With $r=r_{j-1}$, every child $J$ satisfies}%
{把每个父区间的质量等分给其子区间，得到极限集上的概率测度 $\mathcal M$。记 $r=r_{j-1}$，每个子区间 $J$ 均满足}
\begin{equation}\label{d:childmass}
              \mathcal M(J)\ll n/(rQ^2)=o(G_*(r_j)).
\end{equation}
\Bi{At stage $j$ impose the little-oh bound with ratio at most $1/j$ for all $i\le j$. This is possible since $Ud_0<2$, keeping the previous stages fixed. Now fix $i$. An interval $B$ of length $R\in[r_j,r]$ meets a bounded number of parents. If $R\le Q^{-2}$ then spacing and \eqref{d:childmass} imply $\mathcal M(B)=o(G_*(R))$. For $Q^{-2}<R<Q^{-1}$ spacing gives $O(RQ^2)$ children, so}%
{第 $j$ 层对前 $j$ 个规范把小量比值都压到 $1/j$ 以下。因 $Ud_0<2$，固定此前各层后即可做到。现固定 $i$。长 $R\in[r_j,r]$ 的区间 $B$ 只与有界个父区间相交。若 $R\le Q^{-2}$，间距和 \eqref{d:childmass} 给出 $\mathcal M(B)=o(G_*(R))$。若 $Q^{-2}<R<Q^{-1}$，间距给出 $O(RQ^2)$ 个子区间，故}
\[
         \mathcal M(B)/G_*(R)\ll nR^{1-\sigma}/r
                                      \le n Q^{-(1-\sigma)}/r=o(1).
\]
\Bi{For $R\ge Q^{-1}$ Lemma~\ref{d:children} bounds the mass from each parent $J'$ by $O(\mathcal M(J')R/r)$. Since $R/r\le G_*(R)/G_*(r)$, \eqref{d:childmass} at the preceding stage gives the same conclusion. Thus the ratio tends to zero uniformly. Covering sets can be replaced by intervals of the same diameter, so every sufficiently fine cover has arbitrarily large $G$ cost.}%
{若 $R\ge Q^{-1}$，由引理~\ref{d:children}，每个父区间 $J'$ 提供的质量至多为 $O(\mathcal M(J')R/r)$。因 $R/r\le G_*(R)/G_*(r)$，对上一层用 \eqref{d:childmass} 即得相同结论。故该比值一致趋于零。任意覆盖集可换成直径相同的区间，因此足够细的覆盖的 $G$ 费用任意大。}

\Bi{This also gives Hausdorff dimension at least $d_0$, since $G(r)\le r^t$ for small $r$ whenever $0<t<d_0$. For packing dimension, in any countable cover one member has intersection of positive $\mathcal M$ outer measure with the limit set. By the first bound in \eqref{d:childmass} and $\log(1/r_{j-1})=o(n_j)$, this intersection meets at least $Q^{2-o(1)}$ children at every sufficiently late stage. Across distinct parents the same separation $1/(8Q^2)$ holds by the previous stages. Centre disjoint balls of radius $1/(32Q^2)$ at the points of intersection, one per child. For every $0<t<1$ the sum of the $t$th powers of their diameters tends to infinity. Thus this member has infinite $t$-dimensional packing premeasure, which proves full packing dimension by the countable-cover definition of packing measure. Reflecting the construction in $-I$ gives the claim in $I$ for $s=+1$.}%
{这也给出 Hausdorff 维数至少为 $d_0$，因为当 $0<t<d_0$ 时，对充分小的 $r$ 有 $G(r)\le r^t$。考虑填充维数。任意可数覆盖中有一项与极限集的交具有正的 $\mathcal M$ 外测度。由 \eqref{d:childmass} 的第一个界和 $\log(1/r_{j-1})=o(n_j)$，该交集在每个充分晚的层上至少遇到 $Q^{2-o(1)}$ 个子区间。对来自不同父区间者，由先前各层也有间距下界 $1/(8Q^2)$。在每个相遇的子区间中取一个交点，放置以其为中心、半径为 $1/(32Q^2)$ 的互不相交的球。对任意 $0<t<1$，这些球的直径的 $t$ 次幂和趋于无穷。于是该覆盖项有无穷的 $t$ 维填充预测度，由填充测度的可数覆盖定义即得满填充维数。把在 $-I$ 中的构造反射后即得 $I$ 上 $s=+1$ 的结论。}
\Bi{Finally, the $O_I(Q_j^2)$ intervals at each odd stage have length $Q_j^{-U+o(1)}$ and $2/U\to d_0$ along those stages. Their covers give $\dH F\le d_0$.}%
{最后，每个奇数层的 $O_I(Q_j^2)$ 个区间长度为 $Q_j^{-U+o(1)}$，且沿这些层 $2/U\to d_0$。相应覆盖给出 $\dH F\le d_0$。}
\end{prf}

\section{\Bi{Tests for arbitrary sample sets}{任意取样集的判据}}\label{d:grid}

\Bi{Condition (D) is equivalent to $\log n_{i+1}/\log n_i\to1$. Indeed for fixed $0<\eps<1$, taking logarithms turns the covering requirement into eventual overlap of the intervals $[\log n_i/(1+\eps),\log n_i/(1-\eps)]$. A similar observation will turn multiplicative intervals into consecutive ratios.}%
{条件 (D) 等价于 $\log n_{i+1}/\log n_i\to1$。事实上，固定 $0<\eps<1$，取对数后覆盖要求恰好是区间 $[\log n_i/(1+\eps),\log n_i/(1-\eps)]$ 最终逐个相接或重叠。类似的观察也能把乘法区间转化为相邻比条件。}

\begin{prf}[\Bi{Sufficiency in Theorem~\ref{d:criterion}}{定理~\ref{d:criterion} 的充分性}]
\Bi{The upper estimate in Theorem~\ref{d:larger} was proved for every $N$. First observe that (D) supplies a positive test. Apply it at $x^{1-\eps/6}$ with accuracy $\eps/12$ for $0<\eps<1/2$. The resulting sample satisfies}%
{定理~\ref{d:larger} 中的上界对所有 $N$ 都成立。先注意 (D) 提供正向检验。对 $0<\eps<1/2$，在 $x^{1-\eps/6}$ 处用精度 $\eps/12$ 应用该条件。所得样本满足}
\[
 x^{-\eps/4}\le N/x\le x^{-\eps/12},\qquad
                  \kerf(N/x)\gg x^{-5\eps/8}\ge x^{-\eps}
\]
\Bi{for large $x$, with the implied constant absorbed by the strict gain in the exponent. Take $x=1/d_j$ along \eqref{d:subseq}. We have $W_j=x^{R(m)+o(1)}$, $q_j=x^{1/m+o(1)}$. By \eqref{d:prior} the earlier terms total $O_\alpha(x^{R(m)-c})$ for some $c>0$, using $B_r\le2q_j$ when $m=\infty$. Since $q_{j+1}\gg x/q_j$, later terms for $N\in W_\eps(x)$ cost at most}%
{其中 $x$ 充分大时指数上的严格余量可吸收隐常数。沿 \eqref{d:subseq} 取 $x=1/d_j$。有 $W_j=x^{R(m)+o(1)}$，$q_j=x^{1/m+o(1)}$。由 \eqref{d:prior}，更早各项共 $O_\alpha(x^{R(m)-c})$，其中 $c>0$，$m=\infty$ 时改用 $B_r\le2q_j$。因 $q_{j+1}\gg x/q_j$，在 $N\in W_\eps(x)$ 时更晚各项共至多为}
\[
                 O\big(x^{(3/2)(\eps-1+2/m)+o(1)}\big).
\]
\Bi{For sufficiently small $\eps$, a successful test therefore gives magnitude at least $x^{R(m)-\eps+o(1)}$ in \eqref{d:expand}. The positive test gives an absolute value bound. With (T) we have both tests, so we can choose the sign after seeing $\epsilon_j$. Divide logarithms by $\log N\le(1+\eps)\log x$ and let $\eps\downarrow0$. The limsup of the maximum of two sequences equals the maximum of their limsups.}%
{故当 $\eps$ 足够小时，检验成功便在 \eqref{d:expand} 中给出至少 $x^{R(m)-\eps+o(1)}$ 的幅值。正向检验给出绝对值下界。有 (T) 时两种检验都可用，因而能在知道 $\epsilon_j$ 后选择所需符号。取对数后除以 $\log N\le(1+\eps)\log x$，再令 $\eps\downarrow0$。两个数列最大值的上极限等于二者上极限的最大值。}
\end{prf}

\subsection{\Bi{Placing a fraction at a selected scale}{在选定尺度布置分数}}

\Bi{We give the construction used for both necessity and simultaneous equality. At each stage choose a large real $x$ from any prescribed unbounded set. Fix $M>2$, $\eta\ge0$ at that stage and write}%
{下面的构造同时用于必要性与两侧取等。每层从任意给定的无界集合选取充分大的实数 $x$。在该层固定 $M>2$ 和 $\eta\ge0$，记}
\[
 n=\lfloor(\log x)/M\rfloor,\qquad Q=2^n,\qquad U=M(1+\eta).
\]
\Bi{Use a sequence of $M$ tending to $m$, with a fixed $2<\nu<\inf M$. Suppose $U/2<M-1$. Take $T=Q^{U/2-\gamma}$, where $\gamma>0$ is small enough that $U/2-\gamma>1$ and $(U/2-\gamma)\nu>U$. The children will have common length $r_j\asymp x^{-1-\eta}$, with distances from their prime centres comparable to $x^{-1}$. Thus $r_j\asymp_j Q^{-U}$. Apply Lemma~\ref{d:children} in its single-interval version. Just as in Section~\ref{d:cantor}, using the previous $T$ as $P$ works since $T^{-\nu}/r_j\to0$ and $T^{2-\nu}\to0$ at the current stage. We impose the same separation of scales.}%
{选取趋于 $m$ 的一列 $M$，固定 $2<\nu<\inf M$。设 $U/2<M-1$。取 $T=Q^{U/2-\gamma}$，其中 $\gamma>0$ 充分小，使 $U/2-\gamma>1$ 且 $(U/2-\gamma)\nu>U$。子区间共同长度为 $r_j\asymp x^{-1-\eta}$，距各自的素数分母中心均为 $x^{-1}$ 量级。故 $r_j\asymp_j Q^{-U}$。应用引理~\ref{d:children} 的单区间版本。同第~\ref{d:cantor} 节一样，当前层有 $T^{-\nu}/r_j\to0$ 和 $T^{2-\nu}\to0$，故可把当前 $T$ 作为下一层的 $P$。各层尺度间仍施加同样的分离条件。}

\Bi{Every limit point is irrational. The centre $p/q$ is a convergent with $B\asymp x/q^2$ and $W\asymp x^{R(M)}$. Its successor has denominator $\gg x/q>T$, while convergents of denominator in $[Q,q)$ have $B<4$. The gap condition now gives $\mu=m$. Indeed the logarithmic orders of the centres tend to $m$, and all reduced fractions other than the selected centres with sufficiently large denominators have order at most $\nu+o(1)$. Choosing $n_j$ large compared with the fixed parameters of its stage takes care of the rounding in $n$, even when $M\to\infty$.}%
{每个极限点均无理。中心 $p/q$ 是收敛分数，且 $B\asymp x/q^2$，$W\asymp x^{R(M)}$。后继分母 $\gg x/q>T$，分母在 $[Q,q)$ 的收敛分数满足 $B<4$。由间隔条件得到 $\mu=m$。事实上各层中心的对数逼近阶趋于 $m$，所选中心以外、分母充分大的既约分数的逼近阶至多为 $\nu+o(1)$。即使 $M\to\infty$，令 $n_j$ 相对于本层固定参数足够大即可控制 $n$ 的取整。}

\Bi{The mass proof starting at \eqref{d:childmass} applies to any countable family of gauges of common order $d_0<1$ provided $Ud_0<2$ at each stage. It gives infinite gauge measures and packing dimension one. If $U$ is constant, taking $d_0\uparrow2/U$ gives the corresponding Hausdorff lower bound for the set being constructed, allowing different compact subsets. Even without a strict size margin for the gauge, the packing argument uses only child counts and separation. In any bounded interval the whole level $\mu=m$ has Hausdorff dimension at most $2/m$, by summing $O(q)$ intervals of length $2q^{-v}$ per denominator for any $2<v<m$ and letting $v\uparrow m$.}%
{从 \eqref{d:childmass} 开始的质量论证适用于任意共同对数阶为 $d_0<1$ 的可数规范族，只需每层 $Ud_0<2$。由此得到无穷规范测度和填充维数一。若 $U$ 固定，令 $d_0\uparrow2/U$ 便给出所研究集合的相应 Hausdorff 下界，此时允许选取不同的紧子集。即使没有规范上的严格余量，填充维数论证只需子区间计数和间距。任取 $2<v<m$，在有界区间内对每个分母求和 $O(q)$ 个长 $2q^{-v}$ 的区间，再令 $v\uparrow m$，可知整个 $\mu=m$ 水平集的 Hausdorff 维数至多为 $2/m$。}

\begin{prf}[\Bi{Proof of Theorem~\ref{d:criterion}(iii)}{定理~\ref{d:criterion}(iii) 的证明}]
\Bi{Take $M\uparrow m$ strictly from below, $\eta=0$, $x\in E$ and children}%
{令 $M$ 严格从下方趋于 $m$，取 $\eta=0$，$x\in E$，子区间为}
\[
        \alpha=p/q+(-1)^j\theta/x,\qquad 1/8\le\theta\le1/4 .
\]
\Bi{At $N=x$ the centre has the indicated sign and contributes $\gg x^{R(M)}$ in magnitude. Earlier terms cost $O_\alpha(1+\log x)+O_j(nQ^{3(\nu-2)/2})$ plus bounds fixed at previous stages. Later ones cost $O(B^{-3/2})$. Since $\nu<M$, the centre dominates for sufficiently large choices. Alternation gives both lower bounds. The measure assertion follows with $d_0=2/m$, since $U=M<m$.}%
{在 $N=x$ 处，中心项有指定符号，幅值 $\gg x^{R(M)}$。更早项耗费 $O_\alpha(1+\log x)+O_j(nQ^{3(\nu-2)/2})$ 及此前各层已固定的界。更晚项耗费 $O(B^{-3/2})$。因 $\nu<M$，选取充分大时中心占优。由交替符号得到两侧下界。因 $U=M<m$，可用 $d_0=2/m$ 得到测度结论。}
\end{prf}

\subsection{\Bi{When a window fails}{窗口条件失效时}}

\begin{prf}[\Bi{Necessity and exceptional sets in Theorem~\ref{d:criterion}}{定理~\ref{d:criterion} 的必要性与例外集}]
\Bi{If (D) fails, fix $0<\eps<1/2$ for which there are arbitrarily large $x$ with no sample in $W_\eps(x)$. If (T) fails, fix such an $\eps$ for which arbitrarily large $x$ have $\kerf(N/x)>-x^{-\eps}$ at every sample in that window. Use scales from the corresponding unbounded set. For finite $m$ take $M=m$, and for $m=\infty$ take $M\to\infty$ starting above four. Take $\eta=0$ for the empty windows in (i), and any $0<\eta<\min(\eps,(1-2/m)/4)$ for (ii). Then $U/2<M-1$. Use the children}%
{若 (D) 失效，固定 $0<\eps<1/2$，使得存在任意大的 $x$ 令 $W_\eps(x)$ 内无样本。若 (T) 失效，固定这样的 $\eps$，使得存在任意大的 $x$，其窗内每个样本均满足 $\kerf(N/x)>-x^{-\eps}$。从相应的无界集合选尺度。若 $m$ 有限则取 $M=m$，若 $m=\infty$ 则从大于四处取 $M\to\infty$。在 (i) 的空窗情形取 $\eta=0$，在 (ii) 中任取 $0<\eta<\min(\eps,(1-2/m)/4)$，于是 $U/2<M-1$。取子区间}
\[
          \alpha=p/q+x^{-1}+\theta x^{-1-\eta},\qquad 1/4\le\theta\le3/4.
\]

\Bi{Write $r=R(m)>0$. Fix $0<\xi<\eps/8$, also requiring $\xi<\eta/8$ in (ii). For every $N\in E$ the centre gives a strict power saving in absolute value in (i) and in the negative part in (ii). Indeed, outside the middle region, $W\ll x^r$ and \eqref{d:kernelbounds} give}%
{记 $r=R(m)>0$。固定 $0<\xi<\eps/8$，在 (ii) 中另要求 $\xi<\eta/8$。对每个 $N\in E$，中心项在 (i) 中的绝对值、在 (ii) 中的负部都能严格降幂。事实上，在中间区域之外，由 $W\ll x^r$ 和 \eqref{d:kernelbounds} 得到}
\[
 W\abs{\kerf(Nd)}\ll
 \begin{cases}
 x^r(N/x)^{5/2}\le N^{r-(5/2-r)\xi/(1-\xi)},& N\le x^{1-\xi},\\
 x^r\le N^{r/(1+\xi)},& N\ge x^{1+\xi}.
 \end{cases}
\]
\Bi{Between these regions (i) has no sample. In (ii), $W(-\kerf(Nd))_+\ll x^r(x^{-\eps}+x^{\xi-\eta})$ by the derivative bound and the choice of $x$. This is $O(N^{r-c})$ for some $0<c<r$, since both $\eps$ and $\eta-\xi$ exceed $r\xi$. The gap terms individually cost $O(N^{R(\nu)})$ with $R(\nu)<r$. All remaining convergents of denominator up to $\sqrt N$ have bounded weight, allowing an angle-dependent initial constant. There are only $O(1+\log N)$ terms in total up to that cutoff. The tail and the error in \eqref{d:expand} preserve a strict saving.}%
{在两区之间，(i) 没有样本。在 (ii) 中由导数界和 $x$ 的选取，$W(-\kerf(Nd))_+\ll x^r(x^{-\eps}+x^{\xi-\eta})$。因 $\eps$ 和 $\eta-\xi$ 均大于 $r\xi$，这给出某个 $0<c<r$ 下的 $O(N^{r-c})$。间隔项各自耗费 $O(N^{R(\nu)})$，其中 $R(\nu)<r$。分母至 $\sqrt N$ 的其余收敛分数权重有界，初始常数可依赖于角。截止到该处分母的项共只有 $O(1+\log N)$ 个。计入尾项与 \eqref{d:expand} 中的误差后仍能严格降幂。}

\Bi{The saving in (i) can be fixed independently of $I$ and the desired lower dimension, with $U=m$ for finite $m$. In (ii) we get lower dimension $2/(m(1+\eta))$ and then let $\eta\downarrow0$. Both constructions have full packing dimension, also when $m=\infty$. Reflection exchanges the two signs and sends $-I$ to $I$.}%
{在 (i) 中降幅可固定，不依赖于 $I$ 和所求维数下界，有限 $m$ 时 $U=m$。在 (ii) 中先得到维数下界 $2/(m(1+\eta))$，再令 $\eta\downarrow0$。两种构造均有满填充维数，$m=\infty$ 也包括在内。反射交换两个符号，并把 $-I$ 送到 $I$。}
\end{prf}

\Bi{A common saving in (ii) is generally impossible. For $E=\{2^k:k\ge1\}$ take $x=2^l/(5/7)$. Lemma~\ref{d:phaselemma} gives $\kerf(N/x)>0$ for every sample, so (T) fails. Yet for finite $m>2$ and fixed $0\le b<1$ every term on the right of \eqref{d:upperbound} is strictly below $2/m$.}%
{在 (ii) 中通常不能固定统一降幅。对 $E=\{2^k:k\ge1\}$ 取 $x=2^l/(5/7)$。由引理~\ref{d:phaselemma}，每个样本均有 $\kerf(N/x)>0$，故 (T) 失效。然而对有限 $m>2$ 和固定 $0\le b<1$，\eqref{d:upperbound} 右端每项都严格小于 $2/m$。}

\subsection{\Bi{Amplitudes at a power scale}{幂次归一化后的幅值}}

\Bi{The exponents lose some information even when both are maximal. A single convergent describes each sufficiently large normalized excursion. Write $u_0=2+(m-2)/(m-1)$ for finite $m>2$, and $u_0=3$ for $m=\infty$.}%
{即使两个指数都达到最大值，它们仍会丢失一部分信息。每个充分大的归一化峰都可由一个收敛分数描述。有限 $m>2$ 时记 $u_0=2+(m-2)/(m-1)$，$m=\infty$ 时记 $u_0=3$。}

\begin{prop}\label{d:amplitude}
\Bi{Suppose $\mu=m>2$, $u_0<u<\infty$ and $\beta=R(u)$. For any unbounded $E$ and either sign, in the extended nonnegative reals,}%
{设 $\mu=m>2$，$u_0<u<\infty$，$\beta=R(u)$。对任意无界 $E$ 和任一符号，在扩充非负实数中有}
\begin{equation}\label{d:amp}
 \limsup_{\substack{N\in E\\N\to\infty}}\frac{(sS_\alpha(N))_+}{\zeta(3)N^\beta}
 =\limsup_{j\to\infty}(q_j^u d_j)^{-3/u}
       \sup_{N\in E}\frac{(s\epsilon_j\kerf(Nd_j))_+}{(Nd_j)^\beta}.
\end{equation}
\end{prop}
\begin{prf}
\Bi{For small enough $\delta>0$ at most one convergent contributes magnitude $\ge N^{\beta-\delta}$ at any sufficiently large $N$. Indeed, with $r=1-2/u$, two such indices $j<k$ would give}%
{取充分小的 $\delta>0$，则对所有充分大的 $N$，至多一个收敛分数贡献的幅值 $\ge N^{\beta-\delta}$。事实上记 $r=1-2/u$，若有两个这样的指标 $j<k$，则}
\[
 B_j\gg N^{r-2\delta/3},\qquad
 q_j B_j/2\le q_k\ll N^{1/u+\delta/3}
\]
\Bi{by \eqref{d:cf} and $W_i\abs{\kerf(Nd_i)}\ll\min(B_i,N/q_i^2)^{3/2}$. For finite $m$, use $B_j\ll_{\alpha,v} q_j^{v-2}$ for $v>m$. This is impossible since}%
{这里用了 \eqref{d:cf} 和 $W_i\abs{\kerf(Nd_i)}\ll\min(B_i,N/q_i^2)^{3/2}$。在有限 $m$ 时，对 $v>m$ 使用 $B_j\ll_{\alpha,v}q_j^{v-2}$。这就产生矛盾，因为}
\[
 \left(1+\frac1{m-2}\right)r>\frac1u
\]
\Bi{and the inequality persists with $v$ close to $m$ and the indicated small losses. For $m=\infty$, already $r>1/u$. The other terms up to $\sqrt N$ cost $O(N^{\beta-\delta}\log N)$, and the tail costs $O(1)$. Thus after normalization the signed positive part differs from the supremum of the individual signed positive parts by $o(1)$, even by $O(N^{-\delta/2})$ after reducing $\delta$. Here we used that taking the positive part is 1-Lipschitz, even if the largest term has the wrong sign. Put $A_{j,N}=N^{-\beta}W_j(s\epsilon_j\kerf(Nd_j))_+$. For fixed $j$ this is $O_j(N^{-\beta})$, and for fixed $N$ it is $O_N(q_j^{-3})$. Thus deleting any fixed finite set of rows or columns gives}%
{当 $v$ 接近 $m$ 并计入上述小损失后，不等式仍严格成立。若 $m=\infty$，已有 $r>1/u$。分母至 $\sqrt N$ 的其余各项共耗费 $O(N^{\beta-\delta}\log N)$，尾项耗费 $O(1)$。故归一化后，给定方向的正部与各单项相应正部的上确界之差为 $o(1)$，缩小 $\delta$ 后甚至为 $O(N^{-\delta/2})$。这里用了正部函数的 1-Lipschitz 性，即使最大项的符号相反也成立。置 $A_{j,N}=N^{-\beta}W_j(s\epsilon_j\kerf(Nd_j))_+$。固定 $j$ 时为 $O_j(N^{-\beta})$，固定 $N$ 时为 $O_N(q_j^{-3})$。故可删去任意有限行或列，得到}
\[
 \limsup_{\substack{N\in E\\N\to\infty}}\sup_j A_{j,N}
 =\inf_{J,H}\sup_{\substack{j\ge J\\ N\in E,\ N\ge H}} A_{j,N}
 =\limsup_{j\to\infty}\sup_{N\in E} A_{j,N}.
\]
\Bi{Now use $W_jd_j^\beta=(q_j^u d_j)^{-3/u}$.}{再用 $W_jd_j^\beta=(q_j^u d_j)^{-3/u}$ 即得结论。}
\end{prf}

\Bi{For example, fix $2<m<\infty$ and set the next partial quotient to $\lceil\theta_j q_j^{m-2}\rceil$, $j\ge1$, after an arbitrary prefix. Take $\theta_j=1/j,1,j$ in three separate constructions. Then $B_j\sim\theta_j q_j^{m-2}$ and $\mu=m$. On the dyadic grid, \eqref{d:amp} at $u=m$ is respectively zero, positive finite and infinite for each sign. Indeed the inner supremum is bounded, and bounded below on the matching parity by taking $Nd_j\in[1/8,1/4]$. In all three examples both exponents are $R(m)$ by taking $u\uparrow m$ from below. No sharpness of $u_0$ is asserted.}%
{例如固定 $2<m<\infty$，在任意前缀后令下一部分商为 $\lceil\theta_j q_j^{m-2}\rceil$，$j\ge1$。分别取 $\theta_j=1/j,1,j$ 作三种构造。则 $B_j\sim\theta_j q_j^{m-2}$，$\mu=m$。在二进网格上取 $u=m$，两种符号各自在 \eqref{d:amp} 中依次得到零、正有限值和无穷。事实上内层上确界有界，且在奇偶性相合时取 $Nd_j\in[1/8,1/4]$ 即有统一正下界。在这三个例子中令 $u$ 从下方趋于 $m$，可见两个增长指数均为 $R(m)$。这里未断言 $u_0$ 最优。}

\section{\Bi{Two sharp ratio thresholds}{两个最优相邻比阈值}}\label{d:thresholds}

\begin{lem}\label{d:lobes}
\Bi{In $[n+1/2,n+3/2]$ for each integer $n\ge0$ the kernel has exactly two zeros. They are simple, with}%
{在每个整数 $n\ge0$ 对应的区间 $[n+1/2,n+3/2]$ 内，核恰有两个零点。它们都是单零点，且}
\[
 n+\tfrac34<a_n<n+\tfrac78,\qquad n+\tfrac54<b_n<n+\tfrac{11}8 .
\]
\Bi{The kernel is negative precisely between these pairs of zeros on the positive axis. Only the first pair maximizes the endpoint ratio. Moreover}%
{正半轴上核恰在这些成对零点之间为负。只有第一对使端点比最大。并且}
\begin{equation}\label{d:separate}
 \frac{13}{16}<a_0<\frac67,\quad
 \frac43<b_0<\frac{27}{20},\quad
 1<C<\frac{45}{32}<\frac{14}9<A,\quad Ab_0<\frac94<b_1.
\end{equation}
\end{lem}
\begin{prf}
\Bi{Set $c=3/(4\pi)$, $\phi=2\pi(t-3/8)$, $F=\kerf/\cstar$. With $e_0(t)=E(2\pi t)$, \eqref{d:vertical} and its derivative estimate give}%
{置 $c=3/(4\pi)$，$\phi=2\pi(t-3/8)$，$F=\kerf/\cstar$。令 $e_0(t)=E(2\pi t)$，由 \eqref{d:vertical} 及其导数估计有}
\[
 \begin{aligned}
 F(t)&=\sin\phi+(c/t)\cos\phi+e_0(t),&
 0<e_0(t)&\le \frac1{\sqrt2\,\pi^2 t^{3/2}},\\
 F'(t)&=(2\pi-c/t^2)\cos\phi-\frac{3}{2t}\sin\phi+e_0'(t),&
 |e_0'(t)|&\le\frac9{2^{3/2}\pi^2t^{5/2}}.
 \end{aligned}
\]
\Bi{For $t\ge3/4$, $e_0(t)<c/t$, $|e_0'(t)|<1$ and $2\pi-c/t^2>50/9$. Write $t=n+u$ with $1/2\le u\le3/2$. On $[1/2,3/4]$ in $u$ we have $F>0$ by $\sin\phi\ge1/\sqrt2$ and $c/t<1/2$. On $[3/4,7/8]$ we have $F'<-2$ since $\cos\phi\le-1/\sqrt2$ and $\sin\phi\ge0$. On $[7/8,9/8]$ both trigonometric functions are nonpositive and their weighted sum is at most $-c/t$. On $[9/8,5/4]$, $\sin\phi\le-1/\sqrt2$ and the remaining terms total less than $2c/t<1/2$. Thus $F<0$ on $[7/8,5/4]$. On $[5/4,11/8]$ we have $F'>2$ by the reverse signs in the derivative estimate. The last interval $[11/8,3/2]$ gives $F>0$ term by term. The original integral is positive for $0<t\le1/2$. This accounts for every zero and gives $b_n/a_n<19/14<10/7<b_0/a_0$ for $n\ge1$.}%
{当 $t\ge3/4$ 时，$e_0(t)<c/t$，$|e_0'(t)|<1$，$2\pi-c/t^2>50/9$。写 $t=n+u$，$1/2\le u\le3/2$。按 $u$ 分段。在 $[1/2,3/4]$ 上，$\sin\phi\ge1/\sqrt2$ 且 $c/t<1/2$，故 $F>0$。在 $[3/4,7/8]$ 上，$\cos\phi\le-1/\sqrt2$ 且 $\sin\phi\ge0$，故 $F'<-2$。在 $[7/8,9/8]$ 上两三角函数均非正，加权和至多为 $-c/t$。在 $[9/8,5/4]$ 上，$\sin\phi\le-1/\sqrt2$，其余两项之和小于 $2c/t<1/2$。故在 $[7/8,5/4]$ 上 $F<0$。在 $[5/4,11/8]$ 上导数估计中的符号反向，得 $F'>2$。末段 $[11/8,3/2]$ 上逐项可见 $F>0$。原积分在 $0<t\le1/2$ 时严格正。至此已找出所有零点，且 $n\ge1$ 时有 $b_n/a_n<19/14<10/7<b_0/a_0$。}

\Bi{For the finer bounds use the same formula at four arguments, with $3<\pi<22/7$.}%
{较细的界由同一公式在四个点处得到，使用 $3<\pi<22/7$。}
\[
 \begin{aligned}
 F(13/16)&>1/3-4/13>0,&
 F(6/7)&<\pi/28-49\cdot7/(50\cdot8\pi)+1/9<0,\\
 F(4/3)&<-1/4+3/16+1/16=0,&
 F(27/20)&>-\pi/20+49\cdot5/(50\cdot9\pi)>0 .
 \end{aligned}
\]
\Bi{Here $\sin(\pi/8)>1/3$, $\sin(\pi/12)>1/4$ and $\cos(\pi/20),\cos(\pi/28)>49/50$ follow from the half-angle and quadratic bounds. At the two negative tests the squares of the remainders are less than $343/34992$ and $1/384$, respectively. Thus \eqref{d:separate} follows, using $b_0^2/a_0<729/325$. The decimal values in \eqref{d:ratios} are checked separately in Appendix~\ref{d:cert}.}%
{其中 $\sin(\pi/8)>1/3$、$\sin(\pi/12)>1/4$ 和 $\cos(\pi/20),\cos(\pi/28)>49/50$ 来自半角公式与二次界。两个负值检验处的余项平方分别小于 $343/34992$ 和 $1/384$。结合 $b_0^2/a_0<729/325$ 得 \eqref{d:separate}。式 \eqref{d:ratios} 的小数值由附录~\ref{d:cert} 单独验证。}
\end{prf}

\begin{prf}[\Bi{Proof of Theorem~\ref{d:sharpgrid}}{定理~\ref{d:sharpgrid} 的证明}]
\Bi{The eventual bound $r_i\le B$ says exactly that $[y/B,y]$ hits $E$ for every sufficiently large real $y$. A larger consecutive ratio leaves a gap for $y$ between $Bn_i$ and $n_{i+1}$. Conversely take the last sample at most $y$. For $1<B<A$, choose $a_0 B<z<b_0$ and use $y=zx$. The compact interval $[z/B,z]$ lies in the first negative component, giving (T) with a fixed margin.}%
{最终有 $r_i\le B$ 恰好等价于对每个充分大的实数 $y$，$[y/B,y]$ 遇到 $E$。更大的相邻比会在 $Bn_i$ 与 $n_{i+1}$ 之间留下可选的 $y$ 使窗口落空。反之取不超过 $y$ 的最后一个样本即可。若 $1<B<A$，选 $a_0 B<z<b_0$，用 $y=zx$。紧区间 $[z/B,z]$ 落在首个负分支内，以固定余量给出 (T)。}

\Bi{Now let $B=A$ and suppose $r_i\ge c>C$ eventually. Choose $\eta>0$ so small that $a_0+\eta<b_0-\eta$, $c(b_0-\eta)>a_1$ and $A(b_0+A\eta)<b_1$, possible by \eqref{d:separate}. Take a sample with $n_i/x\in[a_0+\eta,b_0+A\eta]$. If $n_i/x\le b_0-\eta$ we are done. Otherwise}%
{现设 $B=A$，且最终 $r_i\ge c>C$。由 \eqref{d:separate} 可取充分小的 $\eta>0$，使 $a_0+\eta<b_0-\eta$，$c(b_0-\eta)>a_1$，$A(b_0+A\eta)<b_1$。取满足 $n_i/x\in[a_0+\eta,b_0+A\eta]$ 的样本。若 $n_i/x\le b_0-\eta$ 即已得到所需结论。否则}
\[
             n_{i+1}/x\in[c(b_0-\eta),A(b_0+A\eta)]\subset(a_1,b_1).
\]
\Bi{Again the two compact intervals give a fixed negative margin. If (T) fails then $\liminf r_i\le C$. For $n_k\le Y<n_{k+1}$,}%
{两段紧区间同样给出固定的负向余量。因此若 (T) 失效，则 $\liminf r_i\le C$。当 $n_k\le Y<n_{k+1}$ 时，}
\begin{equation}\label{d:loss}
 D_E(Y)=1-\log_A n_1-\log_A(Y/n_k)+\sum_{i<k}\log_A(A/r_i).
\end{equation}
\Bi{The sum tends to infinity. Its terms are eventually nonnegative and infinitely many exceed $\log_A(2A/(A+C))>0$. The term depending on $Y/n_k$ is bounded.}%
{末和趋于无穷，因为各项最终非负，且无穷多项大于 $\log_A(2A/(A+C))>0$。含 $Y/n_k$ 的一项有界。}

\say{An integer construction at equality.}{等号处的整数构造。}
\Bi{Given $\omega$, start with a sufficiently large integer. The ordinary step is $n\mapsto\lfloor An\rfloor$. For the $j$th exceptional segment, follow ordinary steps to a large $Z$, put}%
{给定 $\omega$，从充分大的整数开始。通常一步取 $n\mapsto\lfloor An\rfloor$。构造第 $j$ 个特殊段时，先按通常步法走到很大的 $Z$，置}
\[
 L=\lfloor 3Z/2\rfloor,\qquad x=L/a_0,\qquad
 P=\lfloor AL\rfloor,\qquad J=\lfloor CP\rfloor+1 .
\]
\Bi{Require $\omega(Z)\ge j$ and $\sqrt x$ larger than the last point of the previous exceptional segment. After $Z$ take, in order,}%
{要求 $\omega(Z)\ge j$ 且 $\sqrt x$ 超过上个特殊段的末点。在 $Z$ 后依次取}
\[
 L,\quad P,\quad J,\quad\lfloor2.64x\rfloor,\quad
                    \lfloor3.72x\rfloor,\quad\lfloor5.5x\rfloor .
\]
\Bi{The six ratios tend to $3/2,A,C,2.64/a_1,31/22,275/186$. Apart from the second and third these limits lie strictly between $45/32$ and $14/9$, by $7/4<a_1<15/8$. The one-sided roundings ensure $P/L\le A$ and $J/P>C$. Thus all actual ratios belong to $(C,A]$ for large $Z$.}%
{六个比值依次趋于 $3/2,A,C,2.64/a_1,31/22,275/186$。由 $7/4<a_1<15/8$，除第二、三个外，极限均严格介于 $45/32$ 与 $14/9$ 之间。单侧舍入保证 $P/L\le A$ 且 $J/P>C$。故对充分大的 $Z$，实际比值均在 $(C,A]$ 内。}

\Bi{Starting at $n=\lfloor5.5x\rfloor$, while $n<x^{3/2}$ take the next sample $k=\lfloor tx\rfloor$ with}%
{从 $n=\lfloor5.5x\rfloor$ 开始，只要 $n<x^{3/2}$，就取下一样本 $k=\lfloor tx\rfloor$，其中}
\[
                 An/x-4/5\le t\le An/x,\qquad
                        9/20\le\fr t\le13/20 .
\]
\Bi{Such a $t$ exists since the two lengths add up to one and the endpoints are allowed. We have $45/32\le k/n\le A$, since $An-k\le 0.8x+1$, $n/x\ge5.45$ and $(14/9-45/32)5.45>0.81$. Once $n\ge x^{3/2}$, resume ordinary steps.}%
{两个区间长度之和为一且允许端点，故这样的 $t$ 存在。由 $An-k\le0.8x+1$、$n/x\ge5.45$ 和 $(14/9-45/32)5.45>0.81$，得 $45/32\le k/n\le A$。一旦 $n\ge x^{3/2}$，便恢复通常步法。}

\Bi{Every sample in $[\sqrt x,x^{3/2}]$ up through $Z$ has $N/x\le Z/x\to2a_0/3<a_0$. The samples $L,P,J$ have scaled positions within $O(1/x)$ of $a_0,b_0,a_1$. All later samples in the window have fractional parts of $N/x$ in $(3/8,3/4)$ for large $Z$, so their kernel is positive by the zero bounds. Thus throughout this window $\kerf(N/x)>-x^{-1/2}$, by the derivative bound. This violates (T) at the endpoint.}%
{在 $[\sqrt x,x^{3/2}]$ 中，直至 $Z$ 的样本都满足 $N/x\le Z/x\to2a_0/3<a_0$。样本 $L,P,J$ 的缩放位置分别距 $a_0,b_0,a_1$ 至多 $O(1/x)$。窗内其后各样本的 $N/x$ 的小数部分对充分大的 $Z$ 均在 $(3/8,3/4)$ 内，由零点界可知核为正。由导数界，窗内处处有 $\kerf(N/x)>-x^{-1/2}$，故在临界处 (T) 失效。}

\Bi{Ordinary steps have summable loss $O(1/n)$ in \eqref{d:loss}. Each exceptional segment costs $O(1)$ for its first six steps, then $O(x/n)$ per step, summing geometrically to $O(1)$. At most $\omega(Y)$ such segments have begun by $Y$. This proves the asserted rate, and the same construction disproves the uniform assertions for every $B\ge A$ or $c\le C$ in their respective ranges.}%
{在 \eqref{d:loss} 中通常步的损失为可求和的 $O(1/n)$。每个特殊段前六步共损失 $O(1)$，以后每步 $O(x/n)$，按几何级数合计仍为 $O(1)$。截至 $Y$ 至多开始了 $\omega(Y)$ 个这样的段。这证明计数结论，同一构造也否定了各自范围内 $B\ge A$ 或 $c\le C$ 时的一致保证。}
\end{prf}

\section{\Bi{All exponent pairs on one critical grid}{同一临界网格上的全部指数对}}\label{d:tree}

\begin{prf}[\Bi{Proof of Theorem~\ref{d:fullgrid}}{定理~\ref{d:fullgrid} 的证明}]
\Bi{The difficulty at weak exponent zero is that rounding a time of size $X$ to a nearby integer can leave an error of order $W/X$ for a term of weight $W$. This can grow like a positive power of $X$. We first align two integer times with the two zeros, then choose the fractions.}%
{弱侧指数为零时的困难在于，把量级为 $X$ 的时刻舍入为邻近整数，可能给权重为 $W$ 的项留下 $W/X$ 量级的误差。这个误差可能按 $X$ 的正幂增长。我们先让两个整数时刻对准两个零点，再选择分数。}

\say{Two times.}{两个时刻。}
\Bi{Abbreviate $a=a_0$ and $b=b_0$ in this section. Since all zeros are simple and only the first negative component has ratio $A$, the function}%
{本节简记 $a=a_0$，$b=b_0$。所有零点都是单零点，且仅首个负分支有端点比 $A$，所以函数}
\[
                       M_A(t)=\max_{1/A\le z\le1}\kerf(tz)
\]
\Bi{is positive for $t>0$ except at $t=b$, where it vanishes. Indeed if $M_A(t)\le0$, the entire interval $[t/A,t]$ must be in the closure of one negative component. Take $\rho>0$ small enough that $a+3\rho<b$, $b+3\rho<Ab$ and $-\kerf(a+u)\asymp u$ for $0\le u\le2\rho$. By continuity on compact sets and the sine asymptotic, choose $c_0>0$ with $4c_0<\cstar$ such that}%
{在 $t>0$ 时除 $t=b$ 取零外处处严格正。事实上若 $M_A(t)\le0$，则整个 $[t/A,t]$ 必落在同一负分支的闭包中。取 $\rho>0$ 足够小，使 $a+3\rho<b$、$b+3\rho<Ab$ 且在 $0\le u\le2\rho$ 时 $-\kerf(a+u)\asymp u$。由紧集上的连续性和正弦渐近式，可取 $c_0>0$，$4c_0<\cstar$，使}
\begin{equation}\label{d:peak}
   M_A(t)\ge 4c_0\qquad (t\ge1/4,\quad |t-b|\ge\rho).
\end{equation}
\Bi{Choose arbitrarily large integers $L$ admitting an integer $P$ with $0\le AL-P\le1/L$. For irrational $A$ use convergents from below, and for rational $A$ use multiples of its denominator. With $X=L/a$ we have $P=bX+O(1/X)$, $L<P\le AL$. In particular $[x/A,x]$ contains $L$ or $P$ whenever $L\le x\le AP$.}%
{可取任意大的整数 $L$，使某个整数 $P$ 满足 $0\le AL-P\le1/L$。若 $A$ 无理，取从下方逼近的收敛分数，若有理则取分母的倍数。令 $X=L/a$，则 $P=bX+O(1/X)$，$L<P\le AL$。特别地，当 $L\le x\le AP$ 时，$[x/A,x]$ 必含 $L$ 或 $P$。}

\say{A countable family of trees.}{可数族树。}
\Bi{In each bounded open interval with rational endpoints start a tree at a finite continued-fraction cylinder whose closure is interior to the interval. Such a cylinder exists by following any irrational inside. At depth $r\ge1$ take all labels}%
{在每个有界有理端点开区间内，以一个闭包位于其内部的有限连分数柱为根建立一棵树。沿内部任一无理数取足够长的前缀即可得到这样的柱。深度 $r\ge1$ 时取遍标签}
\[
 m_v=2+\frac{k}{2^r-k},\quad 1\le k<2^r,\qquad
 \sigma_v=\frac{l}{2^r},\quad 0\le l\le2^r,
\]
\Bi{where $k,l$ are integers. For each parent and each label pair create two children indexed by a free bit. Order all nonroot nodes $v=1,2,\ldots$ by the sum of tree number and depth, resolving finite ties arbitrarily. For any target $m,\lambda$ one can choose a label at each depth with $m_v\to m$ and $\sigma_v\to\lambda/R(m)$ along every path with those labels. Approximate $(m-2)/(m-1)$ by $k/2^r$, taking $k=2^r-1$ for $m=\infty$. For $\lambda=0$ always take $l=0$.}%
{其中 $k,l$ 为整数。对每个父节点和每对标签生成两个子节点，以一位自由选择的比特区分。把所有非根节点按树号加深度排列为 $v=1,2,\ldots$，有限个同序项任意排序。对任给的 $m,\lambda$，每层均能选定一对标签，使沿这些标签的每条路径都有 $m_v\to m$ 和 $\sigma_v\to\lambda/R(m)$。只需用 $k/2^r$ 逼近 $(m-2)/(m-1)$，$m=\infty$ 时取 $k=2^r-1$。当 $\lambda=0$ 时始终取 $l=0$。}

\say{One node.}{单个节点。}
\Bi{Append 2 or 3 to the inherited prefix according to the bit. Choose $L$ as above, then append ones until the first even index $j$ with $q=q_j\ge X^{1/m_v}$. Choose $L$ large enough that at least two ones are used, so $q\le4X^{1/m_v}$. Writing $U_{v-1}$ for the end of the preceding time interval, with $U_0=1$, require}%
{在继承的前缀后按自由位添加 2 或 3。按前述选取 $L$，再续写一串 1，直至第一个使 $q=q_j\ge X^{1/m_v}$ 的偶指标 $j$。令 $L$ 足够大使至少续写两个 1，故 $q\le4X^{1/m_v}$。记前一个时间区间的末点为 $U_{v-1}$，取 $U_0=1$，要求}
\[
 q^2>U_{v-1}+2,\qquad \omega(q^2/A)\ge v,\qquad
              \log q\ge v m_v,\qquad B=X/q^2\ge16v .
\]
\Bi{All are possible since $m_v>2$ is fixed before choosing $L$. Let $p=p_j$ and set}%
{由于选择 $L$ 前已固定 $m_v>2$，这些条件均可满足。令 $p=p_j$，置}
\[
 W=B^{3/2},\quad H=W^{\sigma_v},\quad u=\rho H/W,\qquad
 \alpha_0=p/q+(a+u)/L,\quad \Delta=(XW)^{-1}.
\]
\Bi{Require the final angle to lie in $[\alpha_0,\alpha_0+\Delta]$. For large choices this lies inside the current cylinder, which extends to the right of $p/q$ by at least $1/(2q^2)$ since $j$ is even. Throughout the required interval}%
{要求最终的角落在 $[\alpha_0,\alpha_0+\Delta]$ 中。选择充分大时该区间位于当前柱内，因为 $j$ 为偶数，柱从 $p/q$ 向右延伸至少 $1/(2q^2)$。整个指定区间均有}
\begin{equation}\label{d:aligned}
 \begin{gathered}
 B_j\asymp B,\quad W_j\asymp W,\quad q_{j+1}\asymp X/q,\qquad
 u\le Ld_j-a\le u+a/W,\qquad |Pd_j-b|\ll H/W .
 \end{gathered}
\end{equation}
\Bi{In the last estimate the rounding contributes $O(X^{-2})=O(H/W)$ even for unbounded $m_v$, since $W\le X^{3/2}$ and $H\ge1$.}%
{末项中舍入贡献为 $O(X^{-2})=O(H/W)$，即使 $m_v$ 无界也成立，因为 $W\le X^{3/2}$ 且 $H\ge1$。}

\say{The additional quotients.}{附加部分商。}
\Bi{The narrow interval can force large partial quotients after the centre. Choose an irrational $y$ in its middle half, set $D=16/\sqrt\Delta$ and take $q_i(y)<D\le q_{i+1}(y)$. Since $D/q_{j+1}(y)\asymp B^{1/4}$, we may assume $i\ge j+1$. Copy the digits of $y$ through $i$, then take as the next digit}%
{窄区间可能迫使中心之后出现大部分商。在其中间一半选无理数 $y$，置 $D=16/\sqrt\Delta$，取 $q_i(y)<D\le q_{i+1}(y)$。因 $D/q_{j+1}(y)\asymp B^{1/4}$，可要求 $i\ge j+1$。照抄 $y$ 的部分商至 $i$，下一商取为}
\[
                 \min\big(a_{i+1}(y),\lceil D^2/q_i(y)^2\rceil\big).
\]
\Bi{If unaltered, the new cylinder has diameter at most $D^{-2}$. Otherwise $y$ and every point in the new cylinder are on the same side of $p_i/q_i$ and within $D^{-2}$ of it. In either case the new cylinder stays inside the required interval. For $j<k<i$ we have $a_{k+1}<D/q_k$ and the last digit has just been bounded. Thus for every descendant}%
{若未改变部分商，则新柱直径至多为 $D^{-2}$。否则 $y$ 和新柱中每点都在 $p_i/q_i$ 同侧，距它至多 $D^{-2}$。两种情形下新柱都处于指定区间内。当 $j<k<i$ 时有 $a_{k+1}<D/q_k$，最后一个商也已受控。因此对每个后代有}
\begin{equation}\label{d:extra}
 B_k\ll D^2/q_k^2\quad(j<k\le i),\qquad
 \sum_{j<k\le i} W_k\ll(D/q_{j+1})^3\ll B^{3/4}=W^{1/2},
\end{equation}
\Bi{using $q_{k+2}\ge2q_k$. In particular $B_k\ll B^{1/2}$ for these extra indices. Along each chosen path $\log B_j/\log q=m_v-2+o(1)$ by the size requirements on $q$. The extra indices therefore have order at most $2+(m-2)/2+o(1)$ for finite $m$. Apart from the initial prefix and these blocks all digits are at most three. Consequently $\mu=m$, also in the infinite case by the centres alone.}%
{这里用了 $q_{k+2}\ge2q_k$。特别地，这些附加指标满足 $B_k\ll B^{1/2}$。由对 $q$ 的大小要求，沿所选路径有 $\log B_j/\log q=m_v-2+o(1)$。故有限 $m$ 时附加指标的阶至多为 $2+(m-2)/2+o(1)$。除起始前缀和这些块外，各商均不超过三。因此 $\mu=m$，无穷情形仅看中心即得。}

\say{Time intervals and sampling.}{时间区间与取样。}
\Bi{Temporarily continue the new cylinder by ones forever. Let $\delta_v$ be the distance of this reference angle from $p/q$ and $\widehat W_v=\sum_{k=j}^i(a_{k+1}+2)^{3/2}$ using the fixed digits. Choose an integer $U_v$ such that}%
{暂在新柱之后无限续写 1，记该参考角距 $p/q$ 的距离为 $\delta_v$。用已固定的部分商置 $\widehat W_v=\sum_{k=j}^i(a_{k+1}+2)^{3/2}$。选整数 $U_v$ 使}
\[
 U_v>\max(P,2X,q_{i+1}^2),\qquad
             \log U_v\ge v\Big(1+\sum_{w\le v}\widehat W_w\Big).
\]
\Bi{Now fix enough of those ones that on the resulting cylinder $|d_j-\delta_v|\le\delta_v/U_v$. This finishes the node. For every $N$ in $I_v=[q^2,U_v]\cap\N$ we have $|Nd_j-N\delta_v|\le\delta_v$. The $I_v$ are disjoint, including those on different trees. Keep every positive integer outside these intervals. In $I_v$ keep exactly those satisfying at least one condition}%
{现在固定足够多的 1，使所得柱上 $|d_j-\delta_v|\le\delta_v/U_v$，至此完成本节点。对每个 $N\in I_v=[q^2,U_v]\cap\N$ 有 $|Nd_j-N\delta_v|\le\delta_v$。所有 $I_v$ 两两不交，即使属于不同的树。在这些区间外保留全部正整数。在 $I_v$ 内恰保留满足下列至少一项的整数}
\begin{equation}\label{d:keep}
      N\delta_v\le1/4,\qquad \kerf(N\delta_v)\ge2c_0,\qquad
                                         N\in\{L,P\}.
\end{equation}
\Bi{Call this set $F_0$. If $[x/A,x]$ misses $F_0$ for arbitrarily large $x$, all its integers must belong to the same $I_v$ with $v\to\infty$. Put $t=x\delta_v$. If $t\le1/4$ all are kept. If $t\ge1/4$ and $|t-b|\ge\rho$, round a maximizing point in \eqref{d:peak}, in time units, towards the interior of $[x/A,x]$ within one unit. The kernel changes by at most $2\delta_v$, giving a retained integer. Otherwise \eqref{d:aligned} at the reference angle, with $\delta_v\ge1/X$, gives}%
{所得集合记为 $F_0$。若有任意大的 $x$ 使 $[x/A,x]$ 避开 $F_0$，其中整数必全属于同一 $I_v$，且 $v\to\infty$。置 $t=x\delta_v$。若 $t\le1/4$ 则全保留。若 $t\ge1/4$ 且 $|t-b|\ge\rho$，把 \eqref{d:peak} 的最大点换算为时刻，向 $[x/A,x]$ 内部舍入至距离不超过一的整数。核的变化不超过 $2\delta_v$，故得到保留点。其余情形在参考角处用 \eqref{d:aligned} 及 $\delta_v\ge1/X$ 得}
\[
 L\delta_v\le a+\rho+a/W<b-\rho,\qquad
 AP\delta_v\ge Ab-o(1)>b+\rho .
\]
\Bi{Hence $L\le x\le AP$, and $L$ or $P$ is in the interval. These times both belong to $I_v$ for all sufficiently late nodes. This proves the eventual ratio bound for $F_0$.}%
{故 $L\le x\le AP$，区间内必有 $L$ 或 $P$。对充分晚的节点，这两个时刻都在 $I_v$ 内。这就证明了 $F_0$ 的最终相邻比上界。}

\say{Checking a path.}{逐路径核验。}
\Bi{Fix a path and its angle. For $N\in I_v$ with $v$ on this path, \eqref{d:expand} takes the form}%
{固定一条路径及其角。当 $N\in I_v$ 且 $v$ 在该路径上时，\eqref{d:expand} 变为}
\begin{equation}\label{d:path}
 \frac{S_\alpha(N)}{\zeta(3)}
  =W_j\kerf(Nd_j)+\sum_{j<k\le i}\epsilon_k W_k\kerf(Nd_k)
                                          +O_\alpha(1+\log N).
\end{equation}
\Bi{At other times only the error is needed. Indeed, ordinary terms up to $\sqrt N$ have bounded weight apart from the fixed prefix. Completed blocks together cost at most a constant times $\log N$ by the choice of their last $U_w<N$. Blocks yet to start have denominators above $\sqrt N$ and are covered by the tail estimate, as are all other omitted late terms.}%
{在其他时刻仅需误差项。事实上截至 $\sqrt N$ 的普通项除固定前缀外权重有界。由已结束各块最后一个 $U_w<N$ 的选择，这些块总耗费至多为常数倍 $\log N$。尚未开始的块分母均超过 $\sqrt N$，与其余略去的晚项一并由尾估计控制。}

\Bi{For $N\ll X$, the entire tail after $j$ costs $O((N/q_{j+1}^2)^{3/2})=O(B^{-3/2})$. This covers the first and last conditions in \eqref{d:keep}. In the first case $Nd_j\le1/2$, so the centre is positive. Under the second condition, $\kerf(Nd_j)\ge c_0$ for late nodes, and the positive centre dominates \eqref{d:extra} even when $N$ is much larger than $X$. Finally \eqref{d:aligned}, the derivative bound and the simple zero at $a$ give}%
{当 $N\ll X$ 时，$j$ 之后全部项耗费 $O((N/q_{j+1}^2)^{3/2})=O(B^{-3/2})$。这涵盖 \eqref{d:keep} 的第一和最后一个条件。第一种情形下 $Nd_j\le1/2$，故中心项为正。在第二个条件下，晚节点有 $\kerf(Nd_j)\ge c_0$，即使 $N$ 远大于 $X$，中心正贡献仍压过 \eqref{d:extra}。最后由 \eqref{d:aligned}、导数界和 $a$ 处的单零点有}
\[
 W_j\big(\abs{\kerf(Ld_j)}+\abs{\kerf(Pd_j)}\big)\ll H,\qquad
                      -W_j\kerf(Ld_j)\gg Wu=\rho H .
\]
\Bi{Since $\log W/\log X\to R(m)$ and $\log H/\log L\to\lambda$, the negative exponent is exactly $\lambda$. For $\lambda>0$ the lower bound at $L$ dominates the error in \eqref{d:path}. For $\lambda=0$ the exponent is nonnegative and $H=1$ gives the logarithmic bound. At $N_v^+=\lfloor1/(8\delta_v)\rfloor$ the argument $Nd_j\to1/8$ and $N\asymp X$, so the positive exponent is $R(m)$.}%
{因 $\log W/\log X\to R(m)$ 且 $\log H/\log L\to\lambda$，负向指数恰为 $\lambda$。若 $\lambda>0$，则 $L$ 处下界压过 \eqref{d:path} 中的误差。若 $\lambda=0$，指数非负且 $H=1$ 给出对数界。在 $N_v^+=\lfloor1/(8\delta_v)\rfloor$ 处，自变量 $Nd_j\to1/8$ 且 $N\asymp X$，故正向指数为 $R(m)$。}

\Bi{For a given $I$ start in a rational subinterval. Fixing the labels at every depth leaves the independent bits. Different bit sequences give different continued fractions. The map to angles is continuous by shrinking of the cylinders, so the image is compact and perfect. Starting in $-I$ and reflecting exchanges the signs. No path was used in defining $F_0$.}%
{给定 $I$，在其有理端点子区间内开始。各层标签固定后仍有自由位。不同位列给出不同的连分数。柱直径趋于零保证到角的映射连续，故像集紧且无孤立点。在 $-I$ 内开始再反射即可交换符号。定义 $F_0$ 时未选定任何路径。}

\say{Reducing the count.}{减少样本数。}
\Bi{Starting at a sufficiently large $n_1\in F_0$, take $n_{i+1}=\max\{n\in F_0:n\le An_i\}$. This increases strictly and $n_{i+2}>An_i$ by maximality. Put $k_i=\lfloor An_i\rfloor$. If $k_i\in F_0$, the loss in \eqref{d:loss} is $O(1/n_i)$, summable. Otherwise $k_i\in I_v$ with $k_i\delta_v>1/4$. We claim that the loss is $O(1/(n_i\delta_v))$. This is immediate for bounded $k_i\delta_v$. For larger arguments, by the sine asymptotic, a fixed length interval ending at $k_i\delta_v$ contains a point with kernel at least $4c_0$. Scale back and round down. If still in $I_v$ this integer is kept for late $v$, by the derivative bound. If it crossed the left endpoint, take the integer immediately before $I_v$, also retained. Thus $k_i-n_{i+1}=O(1/\delta_v)$, proving the claim since $n_{i+1}>n_i$.}%
{从充分大的 $n_1\in F_0$ 出发，令 $n_{i+1}=\max\{n\in F_0:n\le An_i\}$。该列严格递增，且由最大性有 $n_{i+2}>An_i$。置 $k_i=\lfloor An_i\rfloor$。若 $k_i\in F_0$，则在 \eqref{d:loss} 中的损失为可求和的 $O(1/n_i)$。否则 $k_i\in I_v$ 且 $k_i\delta_v>1/4$。此时损失为 $O(1/(n_i\delta_v))$。当 $k_i\delta_v$ 有界时显然成立。自变量更大时，由正弦渐近式，以 $k_i\delta_v$ 为右端的某固定长度区间含有核值至少为 $4c_0$ 的点。缩放回去并向下取整。若仍在 $I_v$ 内，则对晚节点由导数界可知此整数被保留。若越过左端，就取 $I_v$ 前紧邻的整数，它也被保留。故 $k_i-n_{i+1}=O(1/\delta_v)$，再由 $n_{i+1}>n_i$ 得证。}

\Bi{For each $v$, the relevant $n_i\delta_v>1/(4A)$ grow by at least a factor $A$ every two steps. Summing separately over both parities costs $O(1)$ per interval. Up to $Y$, even counting intervals reached by $k_i$ for $n_i\le Y$, we have $q^2\le AY$ and hence $v\le\omega(Y)$. By \eqref{d:loss} this gives the required count for the subsequence. Add back $L,P,N_v^+$ for all sufficiently late nodes to obtain $E$. These belong to $F_0$ and to their respective $I_v$. They add only $O(1+\omega(Y))$ points, preserve the ratio bound and retain all the required lower estimates.}%
{对每个 $v$，相关的 $n_i\delta_v>1/(4A)$ 每两步至少增大 $A$ 倍。按奇偶分别求和，每个区间总耗费 $O(1)$。截至 $Y$，即使计入 $n_i\le Y$ 时 $k_i$ 到达的区间，也有 $q^2\le AY$，因而 $v\le\omega(Y)$。由 \eqref{d:loss} 得到子列所需的计数。把所有充分晚节点的 $L,P,N_v^+$ 加回得到 $E$。它们属于 $F_0$ 及各自的 $I_v$，只增加 $O(1+\omega(Y))$ 个样本，保持相邻比上界并保留全部所需下界。}
\end{prf}

\section{\Bi{Covers from one or two large terms}{由一至两个大项得到的覆盖}}\label{d:two}

\subsection{\Bi{The indices used in the cover}{覆盖所用的指标}}
\Bi{We turn to Theorem~\ref{d:upper}. By periodicity we work in $[0,1]$. For $\mu=\infty$ the usual cover by intervals of radius $q^{-v}$ about rationals of denominator $q$ gives dimension at most $2/v$ for every finite $v>2$, hence zero. In what follows take $2<m<\infty$ and fix $s$ with $\Gamma_s\le bR(\mu)$, where $m\le\mu<\infty$. Fix}%
{转向定理~\ref{d:upper}。由周期性只需考虑 $[0,1]$。对 $\mu=\infty$，以分母为 $q$ 的有理数为中心取半径 $q^{-v}$ 的通常覆盖，对任意有限 $v>2$ 得到维数至多 $2/v$，故维数为零。以下设 $2<m<\infty$，固定满足 $\Gamma_s\le bR(\mu)$ 的符号 $s$，其中 $m\le\mu<\infty$。固定}
\[
                 1<\lambda<\infty,\qquad \lambda b<1,\qquad
                           0<\eta<m-2 .
\]
\Bi{Use the sequence of convergents from \eqref{d:subseq}. From now on the parameters of the construction for the lower bound are no longer in force. Write}%
{采用 \eqref{d:subseq} 的收敛分数列。下界构造中的参数从此不再使用。记}
\begin{equation}\label{d:vars}
 \begin{gathered}
 p/q=p_j/q_j,\qquad A=B_j,\qquad W=W_j,\qquad n=\lfloor\log q\rfloor,\\
 k_r=\lceil\log(1/d_r)\rceil,\qquad k=k_j,\qquad
 x=k-2n,\qquad y=x/n,\qquad u=k/n=2+y,\\
 z=4n-k=2n-x,\qquad F=5k-8n=z+6x,\qquad g=\frac{3x}{2\lambda k}.
 \end{gathered}
\end{equation}
\Bi{We have $2^x/8<A\le2^x$, $u\to\mu$, $g\to R(\mu)/\lambda>bR(\mu)$. Retain only indices satisfying}%
{有 $2^x/8<A\le2^x$，$u\to\mu$，$g\to R(\mu)/\lambda>bR(\mu)$。只保留满足下式的指标}
\begin{equation}\label{d:tests}
 \begin{gathered}
 n\ge1,\qquad k\ge(m-\eta)n,\qquad
                   1+\sum_{r<j}W_r\le W/k,\\
 s S_\alpha(2^l)\le\min(2^{g l},W/k)
                           \quad(k-3\le l\le\lambda k,\ l\in\Z).
 \end{gathered}
\end{equation}
\Bi{Every angle under consideration satisfies these conditions eventually along its sequence. Indeed use \eqref{d:smallpast} and a fixed exponent strictly between $bR(\mu)$ and $R(\mu)/\lambda$ for the signed upper bound. The second bound $W/k$ supplies a uniform saving at the end of the window. In particular $x\gg_{m,\eta} k$.}%
{所考虑的每个角沿自己的序列最终都满足这些条件。对前项用 \eqref{d:smallpast}，对带符号的上界用严格介于 $bR(\mu)$ 和 $R(\mu)/\lambda$ 之间的固定指数即可。第二个上界 $W/k$ 确保在窗末也有一致的节省。特别地，$x\gg_{m,\eta} k$。}

\Bi{For later use also impose}%
{为后文所需，再加上}
\begin{equation}\label{d:paststrong}
 y>2/3\quad\Longrightarrow\quad 1+\sum_{r<j} W_r\le W2^{-x/2}.
\end{equation}
\Bi{If the premise holds infinitely often, $\mu-2\ge2/3$. At $v=\mu$ we have $3(v-2)/(2(v-1))<\mu-2$, still true for some $v>\mu$. Thus \eqref{d:prior} bounds the left side by $2^{x-c_\alpha k}$ with some $c_\alpha>0$, as needed. From now on the covers use the displayed conditions, without assuming uniform convergence along different sequences.}%
{若前提无穷多次成立，则 $\mu-2\ge2/3$。在 $v=\mu$ 处有 $3(v-2)/(2(v-1))<\mu-2$，对某个 $v>\mu$ 仍然成立。故 \eqref{d:prior} 给出左边的上界 $2^{x-c_\alpha k}$，其中 $c_\alpha>0$，满足要求。以下覆盖只用所列条件，不要求不同序列上一致收敛。}

\Bi{A prefix of length $L$ means a dyadic interval of length $2^{-\lfloor L\rfloor}$. We count closed intervals, also called cells, so boundary points can be counted on both sides. An interval of comparable size takes $O(1)$ cells. Real lengths used in exponent calculations are rounded down for cell counts and times, with bounded changes in the exponents. In a count $2^{o(k)}$ means that for every prescribed positive exponential loss we can bound the count by $2^{\delta k}$ with that loss $\delta$, for large $k$. We first choose a block length, then tolerances and finite meshes, then let $k$ grow. All lengths are $O_\lambda(k)$ and a polynomial number of groups costs $2^{o(k)}$.}%
{长 $L$ 的前缀指长度为 $2^{-\lfloor L\rfloor}$ 的二进区间。计数使用闭区间，亦称格，端点可在两边计入。同阶大小的区间只需 $O(1)$ 格。指数计算中的实数长度用于格数和时刻时向下取整，在指数中只产生有界改动。计数中的 $2^{o(k)}$ 表示对任意预设的正指数损失 $\delta$，在 $k$ 充分大时可用 $2^{\delta k}$ 控制计数。先定块长，再定容差及有限网格，最后让 $k$ 增长。所用长度均为 $O_\lambda(k)$，多项式种分组只消耗 $2^{o(k)}$。}

\subsection{\Bi{Localizing the first phase}{定位第一项的相位}}
\Bi{Call an index $r>j$ large if}%
{若指标 $r>j$ 满足下式，就称它为大项指标}
\[
                q_r\le 2^{\lambda k/2},\qquad B_r\ge A/k^2 .
\]
\Bi{Let $i$ and $t$ be the first and second such indices when they exist. Write $v=q_i$, $w=q_t$. Fix a sufficiently small absolute $\rho_0>0$. Set $T=2^{\lambda k}$ if $i$ does not exist, and otherwise}%
{若存在，记前两个大项指标依次为 $i$ 和 $t$，记 $v=q_i$，$w=q_t$。固定充分小的绝对常数 $\rho_0>0$。若 $i$ 不存在则取 $T=2^{\lambda k}$，否则取}
\[
             T=\min(2^{\lambda k},\rho_0 A v^2).
\]

\Bi{For $k-3\le l\le\log T$, the terms other than $j$ in \eqref{d:expand}, including the error, cost}%
{当 $k-3\le l\le\log T$ 时，\eqref{d:expand} 中除第 $j$ 项以外的贡献连同误差至多为}
\[
             O(W/k)+O_\lambda(k+W/k^2)+O(1+\rho_0^{3/2}W).
\]
\Bi{Indeed there are $O_\lambda(k)$ intervening terms of weight below $W/k^3$, and the last estimate uses the tail starting at denominator $v$ or above $2^{\lambda k/2}$. At $l=k-3$ the kernel has a fixed positive lower bound. By \eqref{d:tests}, choosing $\rho_0$ small forces $s\epsilon_j=-1$. The same choice can ensure $\kerf(2^l d_j)\ge-1/2000$ throughout this range. Since $v\ge qA/2$ when $v$ is present, $T/2^k\to\infty$. Applying \eqref{d:finitephase} with $H=\lfloor\log T\rfloor-k$ gives}%
{事实上，中间至多有 $O_\lambda(k)$ 项权重低于 $W/k^3$，末项估计用了从分母 $v$ 起或超过 $2^{\lambda k/2}$ 的尾部。在 $l=k-3$ 处核有固定正下界。因此由 \eqref{d:tests}，取充分小的 $\rho_0$ 迫使 $s\epsilon_j=-1$。同一选择可保证上述范围内处处有 $\kerf(2^l d_j)\ge-1/2000$。因 $v$ 若存在即满足 $v\ge qA/2$，故 $T/2^k\to\infty$。以 $H=\lfloor\log T\rfloor-k$ 应用 \eqref{d:finitephase} 得到}
\begin{equation}\label{d:c}
 \abs{\alpha-c}\ll T^{-1},\qquad
 c=p/q+\epsilon_j H_*/D_0,\quad H_*\in\{19,20\},\quad D_0=14\cdot2^k.
\end{equation}
\Bi{If $T=2^{\lambda k}$ this gives a cover by $O(2^{2n})$ prefixes of length $\lambda k$ and we stop. Otherwise group $v$ by $V\le v<2V$ with $V$ a power of two. With $c$ fixed,}%
{若 $T=2^{\lambda k}$，即可用 $O(2^{2n})$ 个长 $\lambda k$ 的前缀覆盖，至此停止。否则把 $v$ 分入 $V\le v<2V$，其中 $V$ 为二幂。固定 $c$ 后有}
\[
 \abs{p_i/v-c}\le d_i+\abs{\alpha-c}\ll k^2\,2^{-x}V^{-2}
                                                      =o(V^{-2}).
\]
\Bi{Therefore for each such group there is at most one reduced fraction $p_i/v$ by spacing. A key distinction will be whether it equals $c$.}%
{故由间距，每组至多有一个既约分数 $p_i/v$。下文的关键区别在于它是否等于 $c$。}

\subsection{\Bi{Time-dependent arcs}{随时刻变化的弧}}

\Bi{For background on doubling orbits in a fixed semicircle see Bullett and Sentenac \cite{BS}. Brown \cite[Theorem~2.7]{Brown} studies finite itinerary complexity for a fixed flower of an expanding map. Here we use a direct estimate allowing different arcs at different steps. The circle $\T=\R/\Z$ has length one.}%
{关于固定半圆中的倍角轨道，参见 Bullett 与 Sentenac \cite{BS}。Brown \cite[Theorem~2.7]{Brown} 研究扩张映射的固定花集上的有限行程复杂度。这里用一个直接估计，允许每一步的弧都不同。圆 $\T=\R/\Z$ 的长度取为一。}

\begin{lem}\label{d:arcs}
\Bi{Let $B\ge1$ be an integer. At times $0\le h<B$ prescribe arcs $I_h\subset\T$ of lengths at most $1/2+2^{-B-1}$. The points $\beta\in\T$ satisfying $2^h\beta\in I_h$ at all these times meet at most $2B$ closed binary cells of length $2^{-B}$. With one specified test omitted the bound is $4B$.}%
{设 $B\ge1$ 为整数。对时刻 $0\le h<B$ 指定长至多为 $1/2+2^{-B-1}$ 的弧 $I_h\subset\T$。在所有这些时刻都满足 $2^h\beta\in I_h$ 的点 $\beta\in\T$ 至多遇到 $2B$ 个长 $2^{-B}$ 的闭二进格。若略去指定的一次检验，则上界为 $4B$。}
\end{lem}
\begin{prf}
\Bi{Count backwards, starting with one cell for an empty suffix. If a suffix meets $a$ of its $M$ cells, the preceding step has $2M$ cells and can retain only the $a$ classes modulo $M$ allowed by the suffix. Measured in these cells the current arc has length strictly below $M+1$. The left endpoints of closed cells it meets lift to at most $M+2$ consecutive integers, hence at most $\min(2a,a+2)$ cells survive. The first step costs at most two and each later one adds at most two. At an omitted step simply double the count. This proves both estimates and includes arcs crossing zero.}%
{从后往前计数，空后缀从一个格开始。若后缀在其 $M$ 个格中遇到 $a$ 格，则前一步有 $2M$ 格，只有后缀容许的模 $M$ 的 $a$ 类可保留。以这时的格为单位，当前弧长严格小于 $M+1$。与弧相交的闭格左端点可提升到至多 $M+2$ 个连续整数中，故至多保留 $\min(2a,a+2)$ 格。首次至多两个，此后每步至多增加两个。略去检验的步骤直接将个数加倍。两个估计均得证，也包含跨过零点的弧。}
\end{prf}

\Bi{For large arguments the sign in \eqref{d:expand} enters the constant phase shift. With}%
{对大自变量，\eqref{d:expand} 的符号进入常相移。记}
\begin{equation}\label{d:phases}
 z_{r,l}=e(-2^lp_r/q_r-3\epsilon_r/8),\qquad
 \epsilon_r\sin(2\pi(2^l d_r-3/8))
                        =\Im\{e(2^l\alpha)z_{r,l}\}.
\end{equation}

\Bi{Suppose on a block of times $l_0\le l<l_0+B$ we have fixed complex numbers $Z_l$ with $\abs{Z_l}\ge\delta>0$, except possibly at one specified time. A test}%
{设在时刻块 $l_0\le l<l_0+B$ 上，有一组固定的复数 $Z_l$ 满足 $\abs{Z_l}\ge\delta>0$，至多有一个指定的例外时刻。检验}
\begin{equation}\label{d:arctest}
              s\Im(e(2^l\alpha) Z_l)\le 2^{-B-2}\delta
\end{equation}
\Bi{at each nonexceptional time confines $2^l\alpha$ to an arc as in Lemma~\ref{d:arcs}, since the excess over a semicircle is at most $\arcsin(2^{-B-2})/\pi$. Thus in each prefix of length $l_0$ we have at most $4B$ extensions over the block. Even allowing all choices of a single omission costs at most $4B(B+1)$. Over $O_\lambda(k)$ positions any fixed polynomial cost per block is $2^{o(k)}$ in our convention, by taking $B$ large first.}%
{在各非例外时刻将 $2^l\alpha$ 限制在引理~\ref{d:arcs} 的弧上，弧长超出半圈至多 $\arcsin(2^{-B-2})/\pi$。所以每个长 $l_0$ 的前缀在该块上至多有 $4B$ 个延拓。即使允许任选一次略去的位置，代价至多为 $4B(B+1)$。按我们的约定，在 $O_\lambda(k)$ 个位置中，每块关于块长的任一固定多项式代价总计为 $2^{o(k)}$，只需先取充分大的 $B$。}

\subsection{\Bi{The second term and the next denominator}{第二项与下一个分母}}

\begin{lem}\label{d:twoextend}
\Bi{Fix $p/q,p_i/v$ and a target length $k\le M\le\lambda k$. If $t$ exists, group $w$ by $D_w\le w<2D_w$ with $D_w$ a power of two and put $J=2\log D_w+x$. Otherwise put $J=\infty$. In each group $2^{o(k)}$ prefixes suffice up to length $\min(M,J)$. If $J<M$, each such prefix determines at most one fraction $p_t/w$. The cases $k_t\ge M$ can then be covered through $M$ at the same cost.}%
{固定 $p/q,p_i/v$ 和目标长度 $k\le M\le\lambda k$。若 $t$ 存在，按 $D_w\le w<2D_w$ 对 $w$ 分组，$D_w$ 为二幂，置 $J=2\log D_w+x$。否则取 $J=\infty$。对每组，长至 $\min(M,J)$ 的前缀只需 $2^{o(k)}$ 个。若 $J<M$，每个这样的前缀至多确定一个分数 $p_t/w$。此时若 $k_t\ge M$，则可以同样的代价覆盖至 $M$。}
\end{lem}

\begin{prf}
\Bi{Put $M'=\min(M,J)$ and $M_0=2\log V+x$. We have precision $M_0$ from \eqref{d:c} and precision $k_i$ around $p_i/v$. If either reaches $M'$, stop at $M'$. Otherwise group by $k_i=O_\lambda(k)$ and the signs. We use the tests on}%
{置 $M'=\min(M,J)$，$M_0=2\log V+x$。由 \eqref{d:c} 已有精度 $M_0$，围绕 $p_i/v$ 还有精度 $k_i$。两者之一达到 $M'$ 即可在 $M'$ 停止。否则按 $k_i=O_\lambda(k)$ 和符号分组。检验范围为}
\[
       \max(M_0,k_i)+L_0\le l\le M'-10\log k ,
\]
\Bi{where $L_0$ will be fixed after $B$. Unused positions at the ends, including a possible incomplete block, cost $O_B(1+\log k)$ free bits. The tail starting at $t$ if present, or above the denominator cutoff otherwise, is $O(Wk^{-15}+1)$ by Lemma~\ref{d:expansion}. The terms other than $j,i$ before the tail and the logarithmic error together are $o(W)$ by \eqref{d:tests} and the definition of the large indices. Using \eqref{d:kernelbounds} and \eqref{d:phases} gives}%
{其中 $L_0$ 在 $B$ 之后固定。两端不用的位置连同可能的不完整块共花费 $O_B(1+\log k)$ 个自由位。由引理~\ref{d:expansion}，若存在第三个分数则从 $t$ 起的尾部，否则为超过分母截止的尾部，均为 $O(Wk^{-15}+1)$。尾部之前除 $j,i$ 外的各项和对数误差，由 \eqref{d:tests} 与大项指标的定义合计为 $o(W)$。用 \eqref{d:kernelbounds} 及 \eqref{d:phases} 得}
\[
 s\Im\{e(2^l\alpha)(a_1z_{j,l}+(1-a_1)z_{i,l})\}
                      \le O(2^{-L_0})+o(1),\qquad
                       a_1=W/(W+W_i).
\]
\Bi{Round $a_1$ once for the whole segment to a finite mesh in $[0,1]$. For any mesh weight $a_1'$ for which the rounded modulus is below $\delta$, we have $\abs{2a_1'-1}<\delta$ and the two directions are within $O(\delta)$ of being opposite. This follows by squaring the modulus, or by subtracting the equal-weight sum. Hence modulo one}%
{在整个区段上只将 $a_1$ 舍入一次，取 $[0,1]$ 内的有限网格。对任何使舍入后模长低于 $\delta$ 的网格权 $a_1'$，有 $\abs{2a_1'-1}<\delta$，两个方向与反向相差 $O(\delta)$。这可由模长平方或减去等权和得到。故模一有}
\[
      2^l(p/q-p_i/v)=1/2+3(\epsilon_i-\epsilon_j)/8+O(\delta).
\]

\Bi{The fixed target is one of $1/2,1/4,3/4$. None returns to itself after a positive number of doublings, so taking $\delta$ small in terms of $B$ permits at most one such position per block. Its location depends only on the fixed fractions, signs and mesh weight. Choose the mesh fine enough and $L_0$ large enough, after $\delta$, so that the other positions satisfy \eqref{d:arctest} for the rounded vector when $k$ is large. The arc estimate proves the prefix count. Finally if $J<M$, then $d_t\ll k^22^{-J}=o(D_w^{-2})$. By rational spacing each prefix allows at most one $p_t/w$. If $k_t\ge M$, its $O(2^{-M})$ neighbourhood suffices.}%
{固定的目标是 $1/2,1/4,3/4$ 之一。三者均不能经正步数倍角回到自身，所以按 $B$ 取充分小的 $\delta$ 后每块至多有一个这样的位置。位置只依赖固定的分数、符号和网格权。在 $\delta$ 之后取充分细的网格和充分大的 $L_0$，则当 $k$ 充分大时，其余位置对于舍入后的向量均满足 \eqref{d:arctest}。弧估计给出前缀数。最后若 $J<M$，则 $d_t\ll k^22^{-J}=o(D_w^{-2})$。由有理间距，每个前缀至多容许一个 $p_t/w$。若 $k_t\ge M$，则取其 $O(2^{-M})$ 邻域即可。}
\end{prf}

\Bi{In using this lemma we stop whenever possible. Otherwise $t$ exists and $k_t<M$. A fixed pair $p/q,p_i/v$ has only $2^{o(k)}$ possibilities for $p_t/w$, each with at most two finite continued-fraction expansions. Group further by the expansion, the signs and the integers $k_i,k_t$. The distance ratio in \eqref{d:cf} and denominator growth give}%
{使用该引理时，凡能结束即停止。否则 $t$ 存在且 $k_t<M$。固定一对 $p/q,p_i/v$ 后，$p_t/w$ 只有 $2^{o(k)}$ 种可能，每个至多有两种有限连分数展开。再按展开、符号和整数 $k_i,k_t$ 分组。由 \eqref{d:cf} 中的距离比及分母增长可得}
\begin{equation}\label{d:kt}
 \begin{gathered}
 k_i-k,\ k_t-k_i\ \ge 2x-O(\log k),\\
 k_t\ge2\log v+2\log B_i+\log B_t-O(1)
                 \ge2\log V+3x-O(\log k).
 \end{gathered}
\end{equation}
\Bi{One further estimate will be useful. Since $q_{t+1}\ge w B_t/2\ge v A^2/(4k^4)$, the absolute sum after $t$ in \eqref{d:expand} satisfies}%
{还需一个估计。因 $q_{t+1}\ge w B_t/2\ge v A^2/(4k^4)$，\eqref{d:expand} 中 $t$ 之后的绝对和满足}
\begin{equation}\label{d:tripletail}
 O(2^{3l/2}q_{t+1}^{-3})=O(Wk^{-3})
              \qquad(l\le2\log V+5x-10\log k).
\end{equation}

\section{\Bi{When the next fraction equals the phase centre}{下一分数恰为相位中心的情形}}\label{d:same}

\begin{prop}\label{d:samecover}
\Bi{Suppose $p_i/v=c$ in \eqref{d:c}. For fixed first and second fractions the angles satisfying the preceding conditions can be covered by $2^{o(k)}$ prefixes of length}%
{设在 \eqref{d:c} 中 $p_i/v=c$。固定第一与第二个分数后，满足前述条件的角可用 $2^{o(k)}$ 个如下长度的前缀覆盖}
\begin{equation}\label{d:samelength}
              M=\min(\lambda k,2\log V+5x).
\end{equation}
\Bi{Moreover $v\asymp 2^k U_0$ where $U_0$ is the odd part of $q$.}%
{此外 $v\asymp 2^k U_0$，其中 $U_0$ 为 $q$ 的奇数部分。}
\end{prop}

\Bi{Apply Lemma~\ref{d:twoextend}. We only have to handle $k_t<M$ in \eqref{d:kt}. By reflection we can work with $\epsilon_j=+1$, $s=-1$. Indeed, negating the angle and all fractions changes the signed formula by an overall minus sign and preserves every distance and denominator estimate. We use the already selected terms after reflection, so do not need a statement about their indices in a new continued fraction.}%
{应用引理~\ref{d:twoextend} 后，只需处理 \eqref{d:kt} 中 $k_t<M$ 的情形。通过反射可设 $\epsilon_j=+1$，$s=-1$。事实上，将角与所有分数取负使带符号的公式整体变号，且保留所有距离和分母估计。反射后仍使用已选出的项，从而无需断言它们在新连分数中的下标。}

\subsection{\Bi{Rigidity when two weights are comparable}{两权可比时的刚性}}
\begin{lem}\label{d:rigid}
\Bi{Along any sequence of the remaining parameters with $k\to\infty$ and $W_i/W\to r\in(0,\infty)$, eventually $\epsilon_i=+1$, and}%
{在剩余参数中任取一列，若 $k\to\infty$ 且 $W_i/W\to r\in(0,\infty)$，则最终 $\epsilon_i=+1$，且}
\[
                          r>49/10,\qquad r^{2/3}\in\Q .
\]
\end{lem}
\begin{prf}
\Bi{Pass to a subsequence with $y_i=2^{k_i}d_i\to Y\in[1,2]$, keeping $\epsilon_i,H_*$ and $k_i-k\bmod 3$ fixed. For each fixed integer $a$,}%
{取子列使 $y_i=2^{k_i}d_i\to Y\in[1,2]$，并固定 $\epsilon_i,H_*$ 和 $k_i-k\bmod 3$。对每个固定整数 $a$，}
\[
              h_a=\fr{2^{k_i+a}(c-p/q)}
                  =\fr{H_*2^{k_i+a-k-1}/7}
\]
\Bi{is eventually fixed, and these values cycle through $3/7,6/7,5/7$ as $a$ increases. By \eqref{d:kt} the time $l=k_i+a$ lies eventually in the test window and before $k_t$. The tail from $t$ divided by $W$ is}%
{最终固定，且这些值随 $a$ 增大按 $3/7,6/7,5/7$ 循环。由 \eqref{d:kt}，时刻 $l=k_i+a$ 最终落在检验窗内并早于 $k_t$。从 $t$ 起的尾部除以 $W$ 后为}
\[
        O_a(2^{3k_i/2}w^{-3}/W)=O_a(B_i^{-3/2}/W)=o(1)
\]

\Bi{by $w\ge vB_i/2$ and $2^{k_i}\asymp v^2 B_i$. All other terms except $j,i$ are negligible on this scale. Use the large-argument formula for $j$ but retain the exact kernel for $i$. The lower estimate for $S$ in \eqref{d:tests} then gives in the limit}%
{这里用了 $w\ge vB_i/2$ 和 $2^{k_i}\asymp v^2 B_i$。在这一尺度上除 $j,i$ 外的其余各项均可忽略。对 $j$ 用大参数公式，对 $i$ 保留精确的核。由 \eqref{d:tests} 中对 $S$ 的下界，取极限得}
\begin{equation}\label{d:rigidtests}
 \cstar\sin\big(2\pi(h_a+\epsilon_i t_a-3/8)\big)
                 +\epsilon_i r\kerf(t_a)\ge0,\qquad t_a=2^a Y.
\end{equation}
\Bi{The same limit data satisfy these tests for every integer $a$, since the subsequence is independent of that fixed integer.}%
{因为子列的选取与所固定的整数无关，同一组极限数据对所有整数 $a$ 同时满足这些检验。}

\Bi{If $\epsilon_i=-1$, choose $a$ with $h_a=3/7$ and $3/50\le t_a\le12/25$. This is possible because the ratio in this subsequence is eight. Then $3/56-t_a\in(-1/2,0)$ and $\kerf(t_a)>0$, a contradiction. Thus $\epsilon_i=+1$. With $h_a=6/7$ choose $3/160\le t=t_a\le3/20$ in the same way. Now the first term of \eqref{d:rigidtests} is $-\cstar\sin(2\pi(t-1/56))$. By \eqref{d:kernelbounds}, $r>49/10$ will follow from}%
{若 $\epsilon_i=-1$，选取 $a$ 满足 $h_a=3/7$ 且 $3/50\le t_a\le12/25$。该子列的公比为八，故可以选到。此时 $3/56-t_a\in(-1/2,0)$ 且 $\kerf(t_a)>0$，矛盾。故 $\epsilon_i=+1$。同理在 $h_a=6/7$ 时取 $3/160\le t=t_a\le3/20$。此时 \eqref{d:rigidtests} 的第一项为 $-\cstar\sin(2\pi(t-1/56))$。由 \eqref{d:kernelbounds}，要证 $r>49/10$ 只须证}
\[
           \cstar\sin(2\pi(t-1/56))-\frac{49}{10}\frac{32\pi}{105}t^{5/2}>0 .
\]
\Bi{The left side is concave on this interval. At the endpoints use $p_-=3.14159$, $p_+=3.14160$, $v_\pm=2p_\pm(t-1/56)$ and the respective upper bounds $u_*=0.137,0.388$ for $\sqrt t$. Rational lower bounds there are}%
{左端在此区间为凹函数。在两端点取 $p_-=3.14159$，$p_+=3.14160$，$v_\pm=2p_\pm(t-1/56)$，并分别取 $u_*=0.137,0.388$ 作为 $\sqrt t$ 的上界。两处的有理下界为}
\[
 \frac{v_--v_+^3/6}{4p_+\cdot1.415}
            -\frac{49}{10}\frac{32p_+}{105}t^2u_*
         >\begin{cases}
            89/10^6 & (t=3/160),\\
            372/10^6 & (t=3/20).
           \end{cases}
\]

\Bi{For $h\in\{3/7,6/7,5/7\}$ put $a_h=3/8-\arg(r+e(h))/(2\pi)$ with principal argument. We have}%
{对 $h\in\{3/7,6/7,5/7\}$，用主辐角定义 $a_h=3/8-\arg(r+e(h))/(2\pi)$。有}
\[
                         5/14<a_h<3/7.
\]
\Bi{Indeed the real part exceeds $3.9$. For $h=3/7$, $\sin(\pi/7)<0.435$ by the fifth-degree Taylor upper bound, so the positive argument is below $0.435/3.9<\pi/28$. The other arguments are negative with magnitude below $1/3.9<3\pi/28$. Replacing the second term of \eqref{d:rigidtests} by its asymptotic formula as $a\to+\infty$ now gives}%
{事实上实部大于 $3.9$。当 $h=3/7$ 时，由五次 Taylor 上界得 $\sin(\pi/7)<0.435$，故正辐角小于 $0.435/3.9<\pi/28$。其余辐角为负，绝对值小于 $1/3.9<3\pi/28$。令 $a\to+\infty$，把 \eqref{d:rigidtests} 的第二项换为渐近式，得到}
\[
                  \fr{2^aY}\in[a_{h_a}-o(1),a_{h_a}+1/2+o(1)] .
\]
\Bi{Three steps later the arc is the same. A binary prefix $010$ would give a value then at least $8a_{h_a}-2-o(1)>a_{h_a}+1/2+o(1)$. A prefix $111$ would give at most $8a_{h_a}-3+o(1)<a_{h_a}-o(1)$. The prefix $00$ is already impossible. The gaps are uniform among the three arcs. Thus in the tail exactly two ones separate successive zeros. This proves rationality of the limit $Y$.}%
{三步后弧相同。若二进前缀为 $010$，则三步后的值至少为 $8a_{h_a}-2-o(1)>a_{h_a}+1/2+o(1)$。若前缀为 $111$，则至多为 $8a_{h_a}-3+o(1)<a_{h_a}-o(1)$。前缀 $00$ 已经不可能。三条弧上的余量可取一致。故尾部相邻两个零之间恰有两个一。这证明了极限 $Y$ 为有理数。}

\Bi{Write $q=2^d U_0$ with $U_0$ odd. Before reduction,}%
{写 $q=2^d U_0$，其中 $U_0$ 为奇数。约分前有}
\[
          c=\frac{7\cdot 2^{k+1-d}p+H_*U_0}
                           {7\cdot2^{k+1}U_0}.
\]
\Bi{The only possible odd common prime is seven. If $7\nmid U_0$ it does not cancel. If $7^2\mid U_0$ the numerator contains exactly one seven, and if $7\parallel U_0$ at most two sevens can cancel. The power of two in the numerator is exactly that in $H_*$ for large $k$. These calculations work without the assumption on the weights. Hence}%
{可能的奇公素因子只有七。若 $7\nmid U_0$，则七不约去。若 $7^2\mid U_0$，则分子恰含一个七。若 $7\parallel U_0$，则至多约去两个七。当 $k$ 充分大时，分子的二因子阶数恰为 $H_*$ 的二因子阶数。这些计算不需要对权重的假设。故}
\[
          v\asymp 2^k U_0,\qquad v/q=2^{e_k}\sigma,\qquad
               e_k\in\Z,\qquad \sigma\in\{1/7,1,7\}.
\]

\Bi{Pass to a further subsequence with $\sigma$ fixed. Since $d_i/d_j\to0$ and $p_i/v=c$,}%
{再取子列固定 $\sigma$。由于 $d_i/d_j\to0$ 且 $p_i/v=c$，}
\[
             r^{2/3}=\lim\frac{B_i}{B_j}
                 =\lim 2^{k_i-k-2e_k}\frac{H_*/14+o(1)}{\sigma^2 y_i}.
\]
\Bi{The power of two must converge to a finite positive number and hence eventually be constant. This proves $r^{2/3}\in\Q$. The argument applies to any subsequence fixing the signs, so in particular $\epsilon_i=-1$ cannot occur infinitely often.}%
{二幂因子必须趋于有限正数，因而最终固定。由此得 $r^{2/3}\in\Q$。此论证适用于任何固定符号的子列，故 $\epsilon_i=-1$ 不能无穷多次出现。}
\end{prf}

\subsection{\Bi{Two cancellations in a block}{一块内的两次相消}}
\begin{prf}[\Bi{Proof of Proposition~\ref{d:samecover}}{命题~\ref{d:samecover} 的证明}]
\Bi{Fix a block length $B\ge2$. For $l\ge k_t$ put}%
{固定块长 $B\ge2$。对 $l\ge k_t$ 置}
\begin{equation}\label{d:threeweights}
        Z_l=\sum_{r'\in\{j,i,t\}}u_{r'}z_{r',l},\qquad
                       u_{r'}=\frac{W_{r'}}{W+W_i+W_t}.
\end{equation}
\Bi{We claim that for some $\delta_B>0$ and all large $k$, at most one position in each block has $\abs{Z_l}<\delta_B$. Suppose otherwise. There are sequences with $k\to\infty$ and two moduli tending to zero at positions a fixed distance $d\in[1,B-1]$ apart. Take convergent subsequences for the weights and the relative phases at the first position, with fixed signs. Each relative phase with its constant shift removed is raised to the $2^d$th power at the second position. In the limit, one nonzero weight is impossible, and two would require opposite phases twice, excluded by the fixed targets in the proof of Lemma~\ref{d:twoextend}.}%
{断言存在 $\delta_B>0$，使得当 $k$ 充分大时每块至多有一个位置满足 $\abs{Z_l}<\delta_B$。否则可取 $k\to\infty$ 的一列，在相距固定 $d\in[1,B-1]$ 的两个位置模长都趋于零。取子列使权重和第一位置的相对相位收敛，且符号固定。每个相对相位去掉常相移后，在第二位置变为其 $2^d$ 次幂。极限中只有一个非零权显然不可能。若只有两个非零权，则相位必须两次反向，这由引理~\ref{d:twoextend} 证明中的固定目标排除。}

\Bi{Hence all three limiting weights are positive. Lemma~\ref{d:rigid} applies with $r=\lim W_i/W$ and gives $\epsilon_i=\epsilon_j$. Dividing by the first term, at both positions the limiting equation is of the form}%
{故三个极限权均为正。以 $r=\lim W_i/W$ 应用引理~\ref{d:rigid} 得 $\epsilon_i=\epsilon_j$。除以第一项，两个位置上的极限方程都形如}
\[
          1+r Z+u_* V_*=0,\quad u_*=\lim W_t/W>0,\quad
       Z=e(-h),\quad h\in\{3/7,6/7,5/7\},\quad |V_*|=1 .
\]

\Bi{Here the three values of $Z$ follow directly from $p_i/v=c$ and $l-k\to\infty$. They have distinct real parts. Since $\Re Z=(u_*^2-1-r^2)/(2r)$, both $Z$ and $V_*$ must be the same at the two positions. For $\chi=e(-3(\epsilon_t-\epsilon_j)/8)$ we have $(V_*/\chi)^{2^d-1}=1$, so $V_*$ is a root of unity. Write $Z=\exp(\ii\theta)$, $V_*=\exp(\ii\phi)$. Projecting perpendicular to $V_*$ yields}%
{这里 $Z$ 的三个可能值直接来自 $p_i/v=c$ 和 $l-k\to\infty$，它们的实部互异。因 $\Re Z=(u_*^2-1-r^2)/(2r)$，故 $Z$ 和 $V_*$ 在两个位置分别相同。令 $\chi=e(-3(\epsilon_t-\epsilon_j)/8)$，则 $(V_*/\chi)^{2^d-1}=1$，所以 $V_*$ 是单位根。写 $Z=\exp(\ii\theta)$，$V_*=\exp(\ii\phi)$。沿垂直于 $V_*$ 的方向投影得}
\[
             r^2=\frac{4\sin^2\phi}{4\sin^2(\theta-\phi)} .
\]
\Bi{Neither sine vanishes, since otherwise both vanish and $Z$ is real. The numerator and denominator are algebraic integers in a common cyclotomic field, with every conjugate of modulus at most four. By Lemma~\ref{d:rigid}, $r^2=a_0/b_0$ for coprime positive integers. By Bézout's identity the numerator is $a_0$ times a nonzero algebraic integer. Taking absolute norms gives $a_0\le4$. This contradicts $r>49/10$ and proves the claim.}%
{两个正弦均非零，否则两者同为零而 $Z$ 为实数。分子分母是同一分圆域中的代数整数，其每个共轭的模均至多为四。由引理~\ref{d:rigid}，可写 $r^2=a_0/b_0$，其中分子分母为互素正整数。由 Bézout 恒等式，上式分子是 $a_0$ 乘以一个非零代数整数。取绝对范数得到 $a_0\le4$。这与 $r>49/10$ 矛盾，断言得证。}

\Bi{On $k_t+L_0\le l\le M-10\log k$ the three terms admit the sine approximation. By \eqref{d:tests} and \eqref{d:tripletail} all other contributions are $o(W)$, including the logarithmic error. Round the three normalized weights once within a sufficiently fine fixed mesh of the simplex. Omit tests where the rounded modulus is below $\delta_B/2$. With the mesh fine enough these omissions occur at most once per block and at fixed positions in each group. Taking the mesh error and $2^{-L_0}$ sufficiently small compared with $\delta_B2^{-B}$ gives \eqref{d:arctest} with $\delta=\delta_B/2$ elsewhere. Lemma~\ref{d:arcs} completes the extension from the $k_t$ neighbourhood of $p_t/w$ to $M$. The denominator assertion was established in the proof of Lemma~\ref{d:rigid}.}%
{在 $k_t+L_0\le l\le M-10\log k$ 上，三项均可用正弦近似。由 \eqref{d:tests} 和 \eqref{d:tripletail}，其余贡献连同对数误差合计为 $o(W)$。用单纯形中充分细的固定网格将三个归一权舍入一次。略去舍入后模长小于 $\delta_B/2$ 的检验。网格充分细时，每块至多略去一个，且每组内位置固定。把网格误差和 $2^{-L_0}$ 相对 $\delta_B2^{-B}$ 取得充分小，其余各处即满足 $\delta=\delta_B/2$ 的 \eqref{d:arctest}。由引理~\ref{d:arcs} 完成从 $p_t/w$ 的 $k_t$ 邻域至 $M$ 的延拓。分母的断言已在引理~\ref{d:rigid} 的证明中得到。}
\end{prf}

\section{\Bi{Distinct fractions and a common prefix estimate}{不同分数与统一的前缀估计}}\label{d:distinct}

\subsection{\Bi{Counting the rational parameters}{有理参数的计数}}
\Bi{Suppose now that $p_i/v\ne c$. We use $r$ for a signed nonzero integer in this case. Set}%
{以下设 $p_i/v\ne c$。在此情形用 $r$ 表示一个带符号的非零整数。置}
\begin{equation}\label{d:arith}
 \begin{gathered}
  a'=\epsilon_j(p_iq-pv),\qquad r=D_0a'-H_*qv\ne0,\qquad
  G_0=\gcd(q,v),\\
  a=a'/G_0,\qquad c_0=r/G_0,\qquad
  \frac{p_i}v-\frac pq=\epsilon_j\frac{H_*a}{D_0a-c_0}.
 \end{gathered}
\end{equation}
\Bi{Since $d_i/d_j\ll k^2/A^2$, the integer $a'$ is positive and $a'\asymp qv/2^k$. The distance from $p_i/v$ to $c$ is $O(k^2/(Av^2))$, so}%
{因 $d_i/d_j\ll k^2/A^2$，整数 $a'$ 为正且 $a'\asymp qv/2^k$。由 $p_i/v$ 到 $c$ 的距离为 $O(k^2/(Av^2))$，得}
\begin{equation}\label{d:product}
           |r|\ll k^2\,2^k q/(Av),\qquad a'|r|\ll k^2 2^z .
\end{equation}
\Bi{We group the data using the following integers. The notation $h_0$ refers to a divisor, never to a time.}%
{用以下整数对数据分组。记号 $h_0$ 表示公因子，始终不用来表示时刻。}
\begin{equation}\label{d:groups}
 \begin{gathered}
 \omega=\lfloor\log a'\rfloor,\qquad
 d=z-\omega-\lfloor\log|r|\rfloor,\qquad
 \gamma=\lfloor\log G_0\rfloor,\\
 a=2^\xi a_o,\quad a_o\equiv1\pmod2,\qquad
 j_0=\gamma+\xi,\qquad
 h_0=\gcd(a_o,|c_0|),\qquad
 \rho=\lfloor\log h_0\rfloor,\\
 J_0=j_0+\rho,\qquad N_c=2^{z-\omega-d-\gamma}\asymp|c_0|.
 \end{gathered}
\end{equation}
\Bi{Only the exponents are fixed in each group, along with $k,n,H_*$, the signs and the denominator bands. The number of groups is polynomial in $k$. We have}%
{每组只固定这些指数以及 $k,n,H_*$、符号和分母段。组数关于 $k$ 为多项式量级。有}
\begin{equation}\label{d:groupfacts}
 \begin{gathered}
 d\ge-O(\log k),\quad 0\le j_0\le\omega,\quad N_c\ge1,\quad
 a_o\asymp 2^{\omega-j_0},\quad v\asymp2^{n+x+\omega},\\
        2\log V+3x=F+2\omega+O(1).
 \end{gathered}
\end{equation}

\begin{lem}\label{d:rationalcount}
\Bi{In each group the number of tuples $(p,q,p_i,v)$ is at most $2^{z-d-J_0+o(k)}$. For fixed $a,c_0$ the cost of recovering these tuples is at most $2^{\gamma+o(k)}$.}%
{每组中四元组 $(p,q,p_i,v)$ 的个数至多为 $2^{z-d-J_0+o(k)}$。固定 $a,c_0$ 后恢复这些四元组的代价至多为 $2^{\gamma+o(k)}$。}
\end{lem}
\begin{prf}
\Bi{The integer $D_0a-c_0=H_*qv/G_0$ is positive and divisible by $G_0$. First select $G_0$ among its divisors, then factor the determined integer $qv$. Both integers are $2^{O_\lambda(k)}$ and hence have $2^{o(k)}$ divisors. For the elementary bound, given $\delta>0$ use $b+1\le 2^b\le p^{\delta b}$ for all sufficiently large primes $p$ to bound the factor from $p^b$, and absorb the finitely many other primes into $O_\delta(1)$ times the same power bound. Next $pv\equiv-\epsilon_j a'\pmod q$ has at most $G_0$ residue classes, so $O(G_0)$ possible $p$ in our bounded interval. Each determines $p_i$.}%
{正整数 $D_0a-c_0=H_*qv/G_0$ 是 $G_0$ 的倍数。先在其因子中选取 $G_0$，再分拆已经确定的整数 $qv$。两整数均为 $2^{O_\lambda(k)}$，因而因子数为 $2^{o(k)}$。这个初等界可如下得到。给定 $\delta>0$ 后，对所有充分大的素数 $p$，用 $b+1\le 2^b\le p^{\delta b}$ 控制 $p^b$ 对因子数的贡献。对其余有限个素数，用同一幂界乘上 $O_\delta(1)$ 即可。其次，$pv\equiv-\epsilon_j a'\pmod q$ 至多给出 $G_0$ 个剩余类，故在所取有界区间中有 $O(G_0)$ 个可能的 $p$。每个都确定了 $p_i$。}

\Bi{To count $a,c_0$ choose $h_0$ in $O(2^\rho)$ ways. There are $O(2^{\omega-j_0-\rho})$ choices for $a_o/h_0$ and $O(N_c2^{-\rho})$ choices for $c_0/h_0$, since both quotients are nonzero. Multiplication by the recovery cost proves the claim.}%
{为计数 $a,c_0$，先有 $O(2^\rho)$ 种方式选 $h_0$。因两个商均非零，$a_o/h_0$ 有 $O(2^{\omega-j_0-\rho})$ 种选择，$c_0/h_0$ 有 $O(N_c2^{-\rho})$ 种选择。乘上恢复代价即得结论。}
\end{prf}

\subsection{\Bi{The required length}{所需长度}}

\Bi{If $z\le0$ the count is $2^{o(k)}$ and the $O(2^{-k})$ neighbourhood of each $p/q$ suffices for dimension zero. Take $z>0$ and define}%
{若 $z\le0$，计数为 $2^{o(k)}$，对每个 $p/q$ 取 $O(2^{-k})$ 邻域足以得到零维。以下取 $z>0$ 并定义}
\begin{equation}\label{d:budget}
 \begin{gathered}
 D=D(u)=\max\left\{\frac{2}{\lambda u},\frac2{7u-8},
                                   \frac{4-u}{7u-12}\right\},\\
                   M=z/D,\qquad P=M-F .
 \end{gathered}
\end{equation}
\Bi{Our aim for each group is a cover by at most $2^{D l+o(k)}$ prefixes at some length $l\gg k$. Polynomially many such covers with different lengths are also allowed. In particular $2^{z+o(k)}$ prefixes at $M$ suffice when $M\ge k$. By \eqref{d:budget} and $z=(4-u)n$,}%
{对每组，我们的目标是在某个长度 $l\gg k$ 上用至多 $2^{D l+o(k)}$ 个前缀覆盖。也可使用多项式种不同长度的此类覆盖。特别地，当 $M\ge k$ 时，在 $M$ 处有 $2^{z+o(k)}$ 个前缀就足够。由 \eqref{d:budget} 和 $z=(4-u)n$，有}
\begin{equation}\label{d:budgetfacts}
 \begin{gathered}
 0<D<1,\qquad M\le\lambda k,\qquad M\le z+8x,\qquad P\le2x,\\
               g\le3xD/(4n),\qquad gM\le3xz/(4n).
 \end{gathered}
\end{equation}
\Bi{Indeed the first entry of the maximum gives $M\le\lambda k\, z/(2n)$ and the bound for $g$. The third gives $M\le(7u-12)n=z+8x$.}%
{事实上，最大值中第一项给出 $M\le\lambda k\, z/(2n)$ 和 $g$ 的界。第三项给出 $M\le(7u-12)n=z+8x$。}

\Bi{If $M\le k$ use length $k$. Otherwise use Lemma~\ref{d:twoextend} with target $M$ for each tuple counted by Lemma~\ref{d:rationalcount}. In the remaining cases}%
{若 $M\le k$ 就用长度 $k$。否则对引理~\ref{d:rationalcount} 计入的每个四元组，以 $M$ 为目标应用引理~\ref{d:twoextend}。在余下的情形有}
\begin{equation}\label{d:ktomega}
                M>k_t\ge F+2\omega-O(\log k)
\end{equation}
\Bi{by \eqref{d:kt} and \eqref{d:groupfacts}. If $P\le0$, the third fraction's $k_t$ neighbourhood leaves at most $O(\log k)$ bits, which can be taken freely. Thus suppose $P>0$. In addition to the groups above, fix the integers $k_i,k_t$ and the signs. The third fraction and its expansion may vary with the tuple and prefix.}%
{这里用了 \eqref{d:kt} 和 \eqref{d:groupfacts}。若 $P\le0$，第三分数的 $k_t$ 邻域只剩至多 $O(\log k)$ 位，可直接放开。因此设 $P>0$。除上述分组外，再固定整数 $k_i,k_t$ 和符号。第三分数及其展开可以随四元组和前缀变化。}

\subsection{\Bi{Extending the prefix by variation of the weights}{利用权重的变化延长前缀}}

\begin{lem}\label{d:uniform}
\Bi{Define}%
{定义}
\begin{equation}\label{d:L}
 U=\min\left(\frac x2,\frac{3x^2}{4n}\right),\qquad
 L=\min\{M,\max(k_t,F+2\omega)+U\},\qquad s_0=M-L .
\end{equation}
\Bi{For each fixed tuple $(p,q,p_i,v)$ the remaining angles are covered by $2^{o(k)}$ prefixes of length $L$. If $s_0>0$, put $T_0=(2k+\xi-L)_+$. Then}%
{对每个固定四元组 $(p,q,p_i,v)$，余下的角可用 $2^{o(k)}$ 个长 $L$ 的前缀覆盖。若 $s_0>0$，置 $T_0=(2k+\xi-L)_+$。则}
\begin{equation}\label{d:spare}
           s_0\le P-2\omega-U,\qquad (1+D)s_0-T_0\le P-2\omega.
\end{equation}
\end{lem}
\begin{prf}
\Bi{By \eqref{d:budgetfacts}, \eqref{d:ktomega} and \eqref{d:L},}%
{由 \eqref{d:budgetfacts}、\eqref{d:ktomega} 与 \eqref{d:L} 得}
\[
            gM+U\le3x/2,\qquad L-k_t\le U+O(\log k).
\]
\Bi{Fix one of the $2^{o(k)}$ possibilities for $p_t/w$ and its finite expansion. This fixes all earlier convergents. With the sign $\epsilon_t$ fixed, consider the whole interval}%
{固定 $p_t/w$ 及其有限展开的 $2^{o(k)}$ 种可能之一，先前的所有收敛分数即已固定。固定符号 $\epsilon_t$ 后，考虑整个区间}
\[
                 2^{-k_t}\le\epsilon_t(\alpha-p_t/w)\le2^{1-k_t}.
\]
\Bi{Discard it if there is no admissible angle there. Otherwise take an admissible reference point $\alpha_0$. For $r'<t$, \eqref{d:cf} gives $d_{r'}/d_t\ge B_{r'}B_t/4\gg2^x/k^2$ at this point. Thus each earlier distance and weight stays comparable to its reference value throughout the interval, and each sign stays fixed. We extend the distance and weight functions of the fixed fractions to this interval. We only apply the convergent expansion at admissible points.}%
{若其中没有符合条件的角，则舍去。否则取一个符合条件的参照点 $\alpha_0$。当 $r'<t$ 时，由 \eqref{d:cf} 在该点有 $d_{r'}/d_t\ge B_{r'}B_t/4\gg2^x/k^2$。故在整个区间上，每个较早的距离和权重均与参照点处同阶，且符号不变。我们把固定分数的距离和权重函数延拓到该区间上，只在符合条件的点应用收敛分数展开。}

\Bi{Set $W_*=W_t(\alpha_0)$ and, for each time $l$,}%
{置 $W_*=W_t(\alpha_0)$，并对每个时刻 $l$ 置}
\[
        \mathcal Z_l(\alpha)=\sum_{r'\le t} W_{r'}(\alpha)z_{r',l},
        \qquad |W_{r'}'|=\frac{3W_{r'}}{2d_{r'}} .
\]
\Bi{All $B_{r'}$ with $r'<t$ at $\alpha_0$ are at most $2^{2x+O(\log k)}$. For $i$ this follows from $2\log v+2\log B_i+\log B_t\le k_t+O(1)$, $k_t\le z+8x$ and \eqref{d:groupfacts}. For the others use \eqref{d:tests} and the choice of $i,t$. Since $t=O_\lambda(k)$, uniformly over the interval}%
{在 $\alpha_0$ 处，所有 $r'<t$ 对应的 $B_{r'}$ 至多为 $2^{2x+O(\log k)}$。对 $i$，这由 $2\log v+2\log B_i+\log B_t\le k_t+O(1)$、$k_t\le z+8x$ 与 \eqref{d:groupfacts} 得到。其余的用 \eqref{d:tests} 和 $i,t$ 的选取。因 $t=O_\lambda(k)$，在整个区间上一致有}
\begin{equation}\label{d:derivative}
 \frac{\sum_{r'<t}|W_{r'}'|}{|W_t'|}
      \ll B_t(\alpha_0)^{-5/2}\sum_{r'<t}\sqrt{B_{r'}(\alpha_0)}
                        \le 2^{-3x/2+O(\log k)} .
\end{equation}
\Bi{Indeed each derivative ratio is bounded by a constant times $(B_{r'}/B_t)^{3/2}d_t/d_{r'}$, to which we apply \eqref{d:cf} at $\alpha_0$. Thus $|\mathcal Z_l'|\ll W_*2^{k_t}$, and the derivative of $\Re(\overline{z_{t,l}}\mathcal Z_l)$ has constant sign and magnitude $\gg W_*2^{k_t}$. In particular, for any block starting at $l_0$ and any $H_B\ge1$, the set}%
{事实上，每个导数比至多为 $(B_{r'}/B_t)^{3/2}d_t/d_{r'}$ 的常数倍，在 $\alpha_0$ 处用 \eqref{d:cf} 即可。因此 $|\mathcal Z_l'|\ll W_*2^{k_t}$，且 $\Re(\overline{z_{t,l}}\mathcal Z_l)$ 的导数具有固定符号，绝对值 $\gg W_*2^{k_t}$。特别地，对以 $l_0$ 起始的任意块和任意 $H_B\ge1$，集合}
\[
           \{\alpha:\ |\mathcal Z_l(\alpha)|
                                    \le H_B W_*2^{k_t-l_0}\}
\]
\Bi{within this interval lies in a single interval of length $O(H_B2^{-l_0})$. Only the real projection is required to be monotone.}%
{在所考察区间内的部分可被同一个长 $O(H_B2^{-l_0})$ 的区间包含。这里只需要实投影单调。}

\Bi{For a sufficiently large constant $C_1$ and times $k_t\le l\le L-C_1\log k$, admissible points satisfy}%
{对充分大的常数 $C_1$，当 $k_t\le l\le L-C_1\log k$ 时，符合条件的点满足}
\begin{equation}\label{d:Zbound}
       s\Im(e(2^l\alpha)\mathcal Z_l(\alpha))
                                           \le C W_*2^{k_t-l}.
\end{equation}
\Bi{To check this one-sided bound, first the sine approximation costs $O(2^{-l}\sum_{r'\le t}W_{r'}/d_{r'})=O(W_*2^{k_t-l})$ by \eqref{d:derivative}. All its arguments are at least one. We have $\log W_*\ge3x/2-O(\log k)$, and $l-k_t\le x/2+O(\log k)$, so the logarithmic error is harmless. The tail after $t$, divided by $W_*$, is}%
{为验证这个单侧上界，首先由 \eqref{d:derivative}，用正弦近似的代价为 $O(2^{-l}\sum_{r'\le t}W_{r'}/d_{r'})=O(W_*2^{k_t-l})$。所有自变量均至少为一。有 $\log W_*\ge3x/2-O(\log k)$，且 $l-k_t\le x/2+O(\log k)$，故对数误差可吸收。将 $t$ 之后的尾部除以 $W_*$ 得}
\[
              O\big(2^{3(l-k_t)/2}B_t^{-3}\big)=O(2^{k_t-l}),
\]
\Bi{by $q_{t+1}\ge wB_t/2$, $2^{k_t}\asymp w^2 B_t$ and $5(l-k_t)/2\le3\log B_t$. Finally $g l+l-k_t\le gM+U-(C_1-O(1))\log k\le\log W_*$ for a suitable $C_1$. Thus the first bound in the minimum in \eqref{d:tests} gives \eqref{d:Zbound}.}%
{这里用了 $q_{t+1}\ge wB_t/2$、$2^{k_t}\asymp w^2 B_t$ 与 $5(l-k_t)/2\le3\log B_t$。最后，取合适的 $C_1$ 则 $g l+l-k_t\le gM+U-(C_1-O(1))\log k\le\log W_*$。故用 \eqref{d:tests} 中最小值的第一项即得 \eqref{d:Zbound}。}

\Bi{In a complete block $l_0\le l<l_0+B$ mark every length-$l_0$ prefix meeting the small-modulus set above at some time of the block. The projection argument bounds the number of marked cells by $O(BH_B)$ over the entire interval. In each unmarked cell take a representative within the interval. The change in every vector from the representative is $O(W_*2^{k_t-l_0})$. By \eqref{d:Zbound}, taking $H_B$ large in terms of $B$ therefore gives an arc test as in \eqref{d:arctest} with $\delta=H_B W_*2^{k_t-l_0}$.}%
{在完整块 $l_0\le l<l_0+B$ 中，标记所有在块内某时刻与上述小模集合相交的长 $l_0$ 的前缀。由投影论证，在整个区间内被标记的格只有 $O(BH_B)$ 个。在每个未标记格中选取区间内的代表点。每个向量相对代表点的改变量为 $O(W_*2^{k_t-l_0})$。由 \eqref{d:Zbound}，按 $B$ 取充分大的 $H_B$ 就得到 \eqref{d:arctest} 中 $\delta=H_B W_*2^{k_t-l_0}$ 的弧检验。}

\Bi{Consequently the numbers $N_{l_0}$ of admissible prefixes satisfy}%
{因此符合条件的前缀数 $N_{l_0}$ 满足}
\[
          N_{l_0+B}\le 2B N_{l_0}+O(BH_B2^B),\qquad N_{k_t}=O(1).
\]
\Bi{The second term is added only once per block. Iterating and allowing $O_B(1+\log k)$ free bits at the end gives the required $2^{o(k)}$ count, also if there was no complete block.}%
{第二项每块只加一次。迭代后在末尾放开 $O_B(1+\log k)$ 位即可得到所需的 $2^{o(k)}$ 计数，没有完整块时也成立。}

\Bi{To prove \eqref{d:spare}, suppose $s_0>0$. The first inequality is immediate. Since $s_0-T_0\le M-2k=P-z+2x$ and $D<1$,}%
{为证 \eqref{d:spare}，设 $s_0>0$。第一式直接成立。因 $s_0-T_0\le M-2k=P-z+2x$ 且 $D<1$，}
\[
       Ds_0-T_0\le D(P-z+2x)=\frac{z(P-z+2x)}{F+P}.
\]
\Bi{The last expression increases with $P$, since $F+z-2x=2z+4x>0$. Substituting $P\le2x$ gives}%
{因 $F+z-2x=2z+4x>0$，末式随 $P$ 递增。代入 $P\le2x$ 得}
\[
      \frac{Ds_0-T_0}{n}\le\frac{(2-y)(5y-2)}{2+7y}
                         \le\min(y/2,3y^2/4)=U/n.
\]
\Bi{After clearing denominators, the two comparisons follow from}%
{清除分母后，两个比较分别来自}
\[
 \begin{aligned}
      17y^2-22y+8&>0,\\
      21y^3+26y^2-48y+16
       &=21(y-\tfrac12)^2(y+1)+26(y-\tfrac12)^2\\
       &\quad-\tfrac{25}{4}(y-\tfrac12)+\tfrac98>0.
 \end{aligned}
\]
\Bi{Both the first quadratic and the last three terms viewed as a quadratic have negative discriminant. Adding $s_0\le P-2\omega-U$ proves \eqref{d:spare}.}%
{第一行的二次式和最后三项组成的二次式判别式均为负。加上 $s_0\le P-2\omega-U$ 即得 \eqref{d:spare}。}
\end{prf}

\Bi{If $s_0=0$ this proves the required count at $M$. If $d+J_0\ge Ds_0$, Lemma~\ref{d:rationalcount} gives it at $L$, since $z-d-J_0\le DL$. Hence we may assume}%
{若 $s_0=0$，在 $M$ 处已有所需计数。若 $d+J_0\ge Ds_0$，则由 $z-d-J_0\le DL$ 及引理~\ref{d:rationalcount}，可在 $L$ 处得到所需计数。因此可设}
\begin{equation}\label{d:remains}
                  s_0>0,\qquad d+J_0<Ds_0,\qquad d<s_0 .
\end{equation}

\Bi{We distinguish $P\le z+2\omega$ from $P>z+2\omega$. We record here a restriction relevant to both. If $P>z$, then the third and second entries in \eqref{d:budget} give respectively}%
{下面区分 $P\le z+2\omega$ 与 $P>z+2\omega$。先记下一条两处都会用到的限制。若 $P>z$，则由 \eqref{d:budget} 中第三项和第二项分别得到}
\[
            0<P-z\le n\min(3y-2,\,2-7y^2/2)\le x/4 .
\]
\Bi{For the second expression use $M\le z(6+7y)/2$. The last inequality follows from the first expression for $y\le8/11$, and from the second for $y\ge8/11$. In particular}%
{第二个表达式用了 $M\le z(6+7y)/2$。最后一个不等式在 $y\le8/11$ 时用第一个表达式，在 $y\ge8/11$ 时用第二个表达式。特别地，}
\begin{equation}\label{d:window}
 P>z\quad\Longrightarrow\quad
       2/3<y<2/\sqrt7<4/5,\quad z>3x/2,\quad U=x/2,\quad P-z\le x/4 .
\end{equation}

\section{\Bi{Counting phase differences over varying denominators}{跨分母计数相位差}}\label{d:words}

\Bi{Assume \eqref{d:remains} and}%
{设 \eqref{d:remains} 成立，且}
\begin{equation}\label{d:ordinary}
                              P\le z+2\omega .
\end{equation}
\Bi{Use integer times $\lfloor L\rfloor,\lfloor M\rfloor$ for $L,M$ in the word counts and their difference for $s_0$. The displayed exponent inequalities involving these lengths are then used up to an additive $O(1)$. Define}%
{在字的计数中，用整数时刻 $\lfloor L\rfloor,\lfloor M\rfloor$ 代替 $L,M$，两者之差代替 $s_0$。涉及这些长度的指数不等式均容许加性 $O(1)$。定义}
\[
                  h_l=\fr{2^l(p_i/v-p/q)} .
\]
\Bi{The phase word is the word of the first $s_0$ binary digits of $h_L$. Use half-open cells for encoding, with the terminating expansion for dyadic values, and closed cells for upper bounds.}%
{相差字指 $h_L$ 的前 $s_0$ 个二进位组成的字。编码时用左闭右开格，对二进有理数取有限展开，估计上界时可用闭格。}

\begin{lem}\label{d:wordcount}
\Bi{For each fixed phase word, the number of tuples $(p,q,p_i,v)$ in the group is at most $2^{z-s_0+o(k)}$.}%
{对每个固定的相差字，本组中四元组 $(p,q,p_i,v)$ 的个数至多为 $2^{z-s_0+o(k)}$。}
\end{lem}

\begin{prf}
\Bi{Reflect the target interval according to the fixed sign $\epsilon_j$. By \eqref{d:arith}, prescribing the word requires}%
{按固定的符号 $\epsilon_j$ 反射目标区间。由 \eqref{d:arith}，指定此字就要求}
\begin{equation}\label{d:split}
 \frac{H_*2^M a}{D_0 a-c_0}
   =\frac{H_*2^M}{D_0}
     +\frac{H_*2^M c_0}{D_0^2a}
     +\frac{H_*2^M c_0^2}{D_0^2a(D_0a-c_0)}
\end{equation}
\Bi{to lie modulo $2^{s_0}$ in a specified interval of length one. The constant term on the right is common to the group. For fixed $a$ the last term is strictly monotone on each of the two signed bands $|c_0|\asymp N_c$. Its size is $O(V_c)$ and its derivative in absolute value is $\asymp V_c/N_c$, where}%
{模 $2^{s_0}$ 落在指定的长为一的区间。右边的常数项为整组共用。对固定的 $a$，末项在 $|c_0|\asymp N_c$ 的正负两段上分别严格单调。其大小为 $O(V_c)$，导数绝对值为 $\asymp V_c/N_c$，其中}
\[
                    V_c=2^{P-4\omega-2d},\qquad V_+=\max(1,V_c).
\]
\Bi{Indeed $|c_0|/(D_0a)\ll k^22^{-2x-2\omega}=o(1)$ by \eqref{d:product}. The size follows by inserting $|c_0|\asymp 2^{z-\omega-d-\gamma}$ and $a\asymp2^{\omega-\gamma}$, using $M+2z-3k=P$. Differentiating $c_0^2/(D_0a-c_0)$ gives $c_0(2D_0a-c_0)/(D_0a-c_0)^2$.}%
{事实上由 \eqref{d:product} 有 $|c_0|/(D_0a)\ll k^22^{-2x-2\omega}=o(1)$。代入 $|c_0|\asymp 2^{z-\omega-d-\gamma}$ 与 $a\asymp2^{\omega-\gamma}$ 并用 $M+2z-3k=P$ 即得大小。对 $c_0^2/(D_0a-c_0)$ 求导得到 $c_0(2D_0a-c_0)/(D_0a-c_0)^2$。}

\Bi{The linear term divided by $2^{s_0}$ has coefficient $H_*2^{L-2k-\xi}/(196a_o)$. Modulo one, its least positive period in integer $c_0$ is}%
{将线性项除以 $2^{s_0}$ 后，系数为 $H_*2^{L-2k-\xi}/(196a_o)$。在模一意义下对整数 $c_0$ 的最小正周期为}
\[
                       B_c\asymp 2^{T_0+\omega-j_0}.
\]
\Bi{Only bounded factors arise from $H_*$ and $196$, since $a_o$ is odd. We need}%
{因 $a_o$ 为奇数，$H_*$ 和 $196$ 只产生有界因子。所需的估计为}
\begin{equation}\label{d:period}
                          B_c V_+/N_c\le k^{O(1)} .
\end{equation}

\Bi{In fact $T_0-\xi\le(2k-L)_+$ gives}%
{事实上由 $T_0-\xi\le(2k-L)_+$ 得}
\[
 \begin{aligned}
 \log(B_c/N_c)&\le2\omega+d-z+(2k-L)_++O(1),\\
 \log(B_cV_c/N_c)&\le P-z-2\omega-d+(2k-L)_++O(1).
 \end{aligned}
\]
\Bi{When $L<2k$ the two upper bounds are at most $d-2x-U+O(1)$ and $s_0-2x-2\omega-d+O(1)$, using $L\ge F+2\omega+U$ and $M-L=s_0$. These suffice by $-O(\log k)\le d<s_0\le2x+O(1)$. When $L\ge2k$, the first is at most $P-z-U+O(1)$ by \eqref{d:spare} and $d<s_0$. If $P>z$, apply \eqref{d:window}. The second is $O(\log k)$ from above by \eqref{d:ordinary}. This proves \eqref{d:period}.}%
{当 $L<2k$ 时，利用 $L\ge F+2\omega+U$ 与 $M-L=s_0$，上述两个上界分别至多为 $d-2x-U+O(1)$ 和 $s_0-2x-2\omega-d+O(1)$。由 $-O(\log k)\le d<s_0\le2x+O(1)$ 即可。当 $L\ge2k$ 时，由 \eqref{d:spare} 和 $d<s_0$，第一个上界至多为 $P-z-U+O(1)$。若 $P>z$，则应用 \eqref{d:window}。由 \eqref{d:ordinary}，第二个上界至多为 $O(\log k)$。从而 \eqref{d:period} 得证。}

\Bi{We now count the possible values of the linear term jointly over different $a$. Put}%
{现在对不同的 $a$ 合并计算线性项的可能值。置}
\[
 \begin{gathered}
 Q'=a_o/h_0,\qquad C'=c_0/h_0,\qquad A'=2^{\omega-J_0}\asymp Q',
             \qquad \gcd(Q',C')=1,\\
        \theta=\frac{H_*2^{L-2k-\xi}}{196}\frac{C'}{Q'}\pmod1 .
 \end{gathered}
\]
\Bi{Two distinct values on the circle have distance at least $1/(196\cdot2^{T_0}Q'_1Q'_2)$. Furthermore a fixed value determines $Q'$ up to $O(1)$ choices. Indeed the odd part of its reduced denominator equals}%
{圆上两个不同值的距离至少为 $1/(196\cdot2^{T_0}Q'_1Q'_2)$。此外，一个固定的值只对应 $O(1)$ 个可能的 $Q'$。事实上，该值的既约分母的奇数部分等于}
\[
                           \frac{49Q'}{\gcd(H_* C',49Q')}.
\]
\Bi{The gcd divides $49H_*$ by coprimality. This also treats the value zero. For fixed $\theta,h_0,Q'$ the possible $C'$ form a subset of a single residue class of period $\asymp2^{T_0} A'$, by the same odd-denominator calculation. Thus in $c_0$ the spacing in this class is $\asymp B_c$. We will allow $O(2^\rho)$ choices for $h_0$.}%
{由互素性，此最大公因子整除 $49H_*$。这也包括零值。固定 $\theta,h_0,Q'$ 后，由同样的奇分母计算，所有可能的 $C'$ 都位于同一剩余类内，其周期为 $\asymp2^{T_0} A'$。故换到 $c_0$，该类的间距为 $\asymp B_c$。对 $h_0$ 则另计 $O(2^\rho)$ 种选择。}

\Bi{If $V_+\le2^{s_0}$, the common target for $\theta$ is enlarged by $O(V_+2^{-s_0})$ by the last term of \eqref{d:split}. Hence there are $O(1+2^{T_0} (A')^2 V_+2^{-s_0})$ possible values. For each fixed $\theta,h_0,Q'$ the last term has to hit one of a bounded number of real intervals of length one. Each preimage has length $O(N_c/V_+)$ by monotonicity and the derivative estimate, using the whole band if $V_c<1$. The class thus contributes}%
{若 $V_+\le2^{s_0}$，则 \eqref{d:split} 的末项使 $\theta$ 的共同目标放宽 $O(V_+2^{-s_0})$。故可能的值有 $O(1+2^{T_0} (A')^2 V_+2^{-s_0})$ 个。每当固定 $\theta,h_0,Q'$ 后，末项须命中有界个长为一的实区间之一。由单调性和导数估计，每个原像的长度为 $O(N_c/V_+)$，若 $V_c<1$ 则直接用整段长度。因此该类贡献为}
\[
 O(1+N_c/(B_cV_+))\ll k^{O(1)}N_c/(B_cV_+)
\]
\Bi{by \eqref{d:period}. If $V_+>2^{s_0}$, use all $O(2^{T_0} (A')^2)$ possible values on the circle. The last term now has to hit one of $O(V_+2^{-s_0})$ intervals, giving the same bound in total.}%
{末步用了 \eqref{d:period}。若 $V_+>2^{s_0}$，则使用圆上全部 $O(2^{T_0} (A')^2)$ 个可能值。此时末项须命中 $O(V_+2^{-s_0})$ 个区间之一，总计得到同样的上界。}

\Bi{Combining both cases, inserting the choices for $h_0$ and the recovery cost from Lemma~\ref{d:rationalcount}, the number of tuples per word is at most}%
{合并两种情形，计入 $h_0$ 的选择和引理~\ref{d:rationalcount} 的恢复代价，每个字对应的四元组数至多为}
\[
 \begin{aligned}
  &2^{\gamma+\rho+o(k)}
       (1+2^{T_0} (A')^2 V_+2^{-s_0})\frac{N_c}{B_cV_+}\\
  &\hspace{10mm}\ll 2^{z-d+o(k)}
             \left(2^{-s_0-J_0}+2^{-2\omega+J_0-T_0}/V_+\right).
 \end{aligned}
\]
\Bi{The first term suffices since $d\ge-O(\log k)$ and $J_0\ge0$. For the second, \eqref{d:spare} and \eqref{d:remains} give $s_0+J_0-T_0\le P-2\omega-d+O(1)$, hence}%
{因为 $d\ge-O(\log k)$ 且 $J_0\ge0$，第一项符合要求。对第二项，由 \eqref{d:spare} 与 \eqref{d:remains} 得 $s_0+J_0-T_0\le P-2\omega-d+O(1)$，从而}
\[
 s_0+J_0-T_0-2\omega-d-\log V_+
            \le P-4\omega-2d-(P-4\omega-2d)_++O(1)\le O(1).
\]
\Bi{This proves the required multiplicity estimate.}%
{这就证明了所需的重数估计。}
\end{prf}

\subsection{\Bi{Combining the angle words with the phase words}{角度字和相差字的合计}}

\begin{prop}\label{d:wordcover}
\Bi{Under \eqref{d:ordinary}, at most $2^{z+o(k)}$ prefixes of length $M$ suffice for each group satisfying \eqref{d:remains}.}%
{在 \eqref{d:ordinary} 下，对满足 \eqref{d:remains} 的每组，长 $M$ 的前缀至多需要 $2^{z+o(k)}$ 个。}
\end{prop}

\begin{prf}
\Bi{For each tuple we have $2^{o(k)}$ choices of the third fraction, its expansion, and an angle prefix through $L$. We extend from $L$ to $M$ by blocks of length $B$. As in the proof of Proposition~\ref{d:samecover}, for $k_t+L_0\le l\le M-11\log k$,}%
{每个四元组对应 $2^{o(k)}$ 种第三分数、其展开以及长至 $L$ 的角度前缀的选择。从 $L$ 到 $M$ 按长度为 $B$ 的块延拓。同命题~\ref{d:samecover} 的证明，当 $k_t+L_0\le l\le M-11\log k$ 时，}
\[
            s\Im(e(2^l\alpha) Z_l)\le O(2^{-L_0})+o(1)
\]
\Bi{with $Z_l$ as in \eqref{d:threeweights}. Indeed $M\le F+2x\le2\log V+5x+O(1)$, so \eqref{d:tripletail} applies. Outside this range or in incomplete blocks we may leave $O_B(1+\log k)$ bits free.}%
{这里 $Z_l$ 按 \eqref{d:threeweights} 定义。事实上 $M\le F+2x\le2\log V+5x+O(1)$，故可用 \eqref{d:tripletail}。在此范围外或不完整块中可放开 $O_B(1+\log k)$ 位。}

\Bi{First suppose one or more of the three weights is below a small $\eta_B>0$. Drop all such weights and renormalize, changing the vector by $O(\eta_B)$. For the one or two remaining terms use the argument of Lemma~\ref{d:twoextend}, whose nonreturn test depends only on the signs. Choose $\eta_B$ after its tolerance so that this error is absorbed, then round the retained weights once for the entire segment and take $L_0$ large. Thus these cases give $2^{o(k)}$ extensions per tuple, enough by Lemma~\ref{d:rationalcount}.}%
{先设三个权重中有一个或多个小于充分小的 $\eta_B>0$。删去所有这样的权重后重新归一，向量改变 $O(\eta_B)$。对剩下的一至两项应用引理~\ref{d:twoextend} 的论证，其中不自返检验只依赖符号。先定该检验的容差，再取 $\eta_B$ 使此误差可吸收。之后对整个区段只舍入一次保留的权重，并取充分大的 $L_0$。因此这些情形每个四元组只需 $2^{o(k)}$ 个延拓，由引理~\ref{d:rationalcount} 已足够。}

\Bi{Otherwise round the three weights once within the simplex to $u_1,u_2,u_3\ge\eta_B/2$. Fix a mesh value and the signs for the entire group. Choose $\xi_B>0$ sufficiently small after $\eta_B$, then the mesh error and $2^{-L_0}$ sufficiently small relative to $\xi_B2^{-B}$. When the rounded vector has modulus at least $\xi_B$, \eqref{d:arctest} applies. When it has smaller modulus, the first two vectors have sum of modulus within $\xi_B$ of $u_3$. Squaring gives}%
{否则在单纯形内将三权舍入一次得到 $u_1,u_2,u_3\ge\eta_B/2$。对整组固定网格值和符号。先在 $\eta_B$ 之后取充分小的 $\xi_B>0$，再把网格误差及 $2^{-L_0}$ 相对 $\xi_B2^{-B}$ 取得充分小。若舍入后向量的模至少为 $\xi_B$，则可用 \eqref{d:arctest}。若模小于此值，则前两个向量之和的模与 $u_3$ 相差至多 $\xi_B$。平方后得}
\[
 \left|\cos 2\pi(h_l+\Delta)
       -\frac{u_3^2-u_1^2-u_2^2}{2u_1u_2}\right|
                 \ll \xi_B/\eta_B^2,\qquad
                      \Delta=3(\epsilon_i-\epsilon_j)/8 .
\]
\Bi{Each monotone branch of the cosine gives an arc of length $O(\sqrt{\xi_B}/\eta_B)$, also at the extrema. This follows by writing the difference of cosines as a product of sines and using the chord lower bound on $[0,\pi/2]$. We can make both lengths at most $2^{-B}$. These two arcs for the phase difference depend only on the rounded weights and signs, and are common to all rational tuples in the group.}%
{余弦的每个单调支给出一条长 $O(\sqrt{\xi_B}/\eta_B)$ 的弧，极值处也成立。将两余弦之差写成两个正弦的积，并用 $[0,\pi/2]$ 上的弦下界即可。可使两条弧长均至多为 $2^{-B}$。这两条相差弧只依赖舍入权和符号，由本组全部有理四元组共用。}

\Bi{For a block word $w_0$ of $B$ phase digits let $j(w_0)$ be the earliest time $0\le j<B$ at which any point of its closed cell can reach either of the two arcs after $j$ doublings. Put $j(w_0)=B$ if there is no such time. For fixed $j<B$ the first $j$ digits are unrestricted, but the cell for the remaining $B-j$ digits must meet one of the short arcs, so at most $O(2^j)$ words have this earliest time. The same upper bound holds for $j=B$.}%
{对相差字中长 $B$ 的子块 $w_0$，令 $j(w_0)$ 为其闭格内有点经 $j$ 次倍角可到达上述两弧之一的最早时刻 $0\le j<B$。若无则置 $j(w_0)=B$。给定 $j<B$，前 $j$ 位任意，但余下 $B-j$ 位的格必须与某条短弧相交，故此类字至多有 $O(2^j)$ 个。当 $j=B$ 时同一上界也成立。}

\Bi{For each actual tuple the first $j(w_0)$ angle tests are valid on the block. Their arcs may depend on that tuple. By Lemma~\ref{d:arcs} the number of angle extensions of any existing prefix on this block is bounded uniformly by}%
{对每个实际四元组，块内前 $j(w_0)$ 个角度检验均有效。它们的弧可以依赖于该四元组。由引理~\ref{d:arcs}，此块上任一已有角度前缀的延拓数有一致上界}
\[
  A(w_0)=C_0(B+1)2^{B-j(w_0)},\qquad
             \sum_{w_0}A(w_0)\le C_2(B+1)^2 2^B.
\]
\Bi{Fix the complete phase word first. For each tuple with that word, multiply the extension bounds across the blocks. Use Lemma~\ref{d:wordcount} to sum over these tuples. Only now sum over all complete phase words. The sum of the products factors into the product of the block sums. Leaving the end bits free in both kinds of words, the total number of angle prefixes at $M$ is bounded by}%
{先固定完整相差字。对具有这个字的每个四元组，把各块的延拓数上界相乘。用引理~\ref{d:wordcount} 对这些四元组求和，最后再对所有完整相差字求和。此时各块乘积的和分解为各块之和的乘积。两类字在两端的位均放开，在 $M$ 处的角度前缀总数上界为}
\[
   2^{z-s_0+o(k)}
   \,2^{s_0+\lambda k\log(C_2(B+1)^2)/B+O_{B,\lambda}(1+\log k)}
                                      =2^{z+o(k)}
\]
\Bi{in the convention of Section~\ref{d:two}.}%
{上式采用第~\ref{d:two} 节的约定。}
\end{prf}

\section{\Bi{Stopping at a block with two near cancellations}{在两次近乎相消的块上停止}}\label{d:stop}

\Bi{There remains the case}%
{只剩下情形}
\begin{equation}\label{d:rare}
                          P>z+2\omega
\end{equation}
\Bi{under \eqref{d:remains}. By \eqref{d:window}, $\omega<x/8$, $z>3x/2$, $U=x/2$ and $y>2/3$. Moreover}%
{且 \eqref{d:remains} 成立。由 \eqref{d:window}，有 $\omega<x/8$，$z>3x/2$，$U=x/2$，$y>2/3$。此外}
\begin{equation}\label{d:rareparams}
 \begin{gathered}
 D=z/M<z/(F+z)=(2-y)/(4+4y)\le1/5,\qquad gM\le x,\\
 L\ge k_t+x/2,\qquad s_0\le P-2\omega-x/2\le3x/2-2\omega .
 \end{gathered}
\end{equation}
\Bi{Here $gM\le x$ follows from \eqref{d:budgetfacts} and $z/n=2-y<4/3$. We shall cover some of the angles at shorter lengths than $M$.}%
{这里 $gM\le x$ 由 \eqref{d:budgetfacts} 和 $z/n=2-y<4/3$ 得到。我们将在比 $M$ 短的长度上覆盖部分角度。}

\subsection{\Bi{A tolerance depending on the remaining length}{随剩余长度变化的容差}}

\Bi{Start with the prefixes at $L$ from Lemma~\ref{d:uniform}. As before use integer lengths in the counts, and fix a sufficiently large block length $B$. For a complete block starting at $l$ put}%
{从引理~\ref{d:uniform} 在 $L$ 处所得的前缀开始。仍在计数时取整数长度，并固定充分大的块长 $B$。对起点为 $l$ 的完整块置}
\[
            s'=M-l,\qquad a_*=\lfloor s'/5\rfloor\le 3x/10+O(1).
\]
\Bi{Only check blocks with $s'>C_3\log k$, with $C_3$ large. Fix a rational tuple, the third fraction and expansion, the signs, the distance interval from the proof of Lemma~\ref{d:uniform}, and an angle prefix of length $l$. Take any admissible point of this prefix as a representative if there is one. Use its three normalized weights in \eqref{d:threeweights} for the whole block, writing $Z_h^*$ for the resulting vector at time $h$.}%
{只检验满足 $s'>C_3\log k$ 的块，其中 $C_3$ 充分大。固定有理四元组、第三分数及其展开、符号、引理~\ref{d:uniform} 证明中的距离区间和长 $l$ 的角度前缀。若前缀中有符合条件的点，任取一个作为代表。将它在 \eqref{d:threeweights} 中的三个归一权用于整块，记时刻 $h$ 的相应向量为 $Z_h^*$。}

\begin{lem}\label{d:precision}
\Bi{There is a constant $C_4$ such that throughout the block, for every admissible point of that prefix,}%
{存在常数 $C_4$，使得对该前缀中每个符合条件的点，在整个块内有}
\[
        s\Im(e(2^h\alpha) Z_h^*)\le k^{C_4}2^{-a_*}\qquad
                                   (l\le h<l+B).
\]
\end{lem}

\begin{prf}
\Bi{We verify the errors relative to the sum of the three weights, which is at least $W\asymp2^{3x/2}$. By \eqref{d:tests}, $2^{g h}/W\ll2^{-x/2}$, and the earlier terms with index below $j$ satisfy the same bound after division by $W$, by \eqref{d:paststrong}. The logarithmic error is $O_\lambda(k)$ before division. Each of the three distances is at least $2^{-k_t}$, so the sine approximation costs $O(2^{k_t-l})$. The same bound applies to the change in normalized weights within the prefix, by $|W_{r'}'|/W_{r'}\ll2^{k_t}$ on the distance interval for $r'=j,i,t$. Here $l\ge k_t+x/2-O(1)$.}%
{相对三个权重之和逐项核查误差。该和至少为 $W\asymp2^{3x/2}$。由 \eqref{d:tests}，有 $2^{g h}/W\ll2^{-x/2}$。由 \eqref{d:paststrong}，下标小于 $j$ 的早项在除以 $W$ 后满足相同上界。对数误差在除法前为 $O_\lambda(k)$。三个距离均至少为 $2^{-k_t}$，故正弦近似的代价为 $O(2^{k_t-l})$。由在距离区间上对 $r'=j,i,t$ 有 $|W_{r'}'|/W_{r'}\ll2^{k_t}$，前缀内归一权的变化也满足同一上界。这里 $l\ge k_t+x/2-O(1)$。}

\Bi{For the tail after $t$ use $q_{t+1}\ge wB_t/2$, $2\log w=k_t-\log B_t+O(1)$ and \eqref{d:ktomega}. Since $h\le M-s'+B$ and $M\le F+2x$,}%
{对 $t$ 之后的尾部用 $q_{t+1}\ge wB_t/2$，$2\log w=k_t-\log B_t+O(1)$ 与 \eqref{d:ktomega}。因 $h\le M-s'+B$ 且 $M\le F+2x$，有}
\[
       \frac{2^{3h/2}}{q_{t+1}^3 W}
         \ll 2^{\frac32(h-k_t-\log B_t-x)}
                        \le 2^{-\frac32s'-3\omega+O_B(\log k)}.
\]
\Bi{For $j<r'<i$ we have $B_{r'}\le2v/q_{j+1}\ll2^\omega$. For $i<r'<t$, use $q_{i+1}\gg v2^x/k^2$, $w\le2^{(k_t-x)/2+O(\log k)}$ and $k_t\le M-x/2+O(1)$ to obtain}%
{对 $j<r'<i$，有 $B_{r'}\le2v/q_{j+1}\ll2^\omega$。对 $i<r'<t$，用 $q_{i+1}\gg v2^x/k^2$、$w\le2^{(k_t-x)/2+O(\log k)}$ 和 $k_t\le M-x/2+O(1)$ 得}
\[
 B_{r'}\le 2w/q_{i+1}\le 2^{(k_t-F-2\omega)/2+O(\log k)}
                           \le 2^{3x/4-\omega+O(\log k)}.
\]
\Bi{Thus all intervening terms after normalization cost at most $2^{-3x/8+O(\log k)}$. Combining the estimates with $a_*\le3x/10+O(1)$ proves the lemma.}%
{故中间各项归一后合计至多为 $2^{-3x/8+O(\log k)}$。结合 $a_*\le3x/10+O(1)$ 即得结论。}
\end{prf}

\Bi{Choose $C_5>C_4$ and $C_3>5(C_5+1)$, and put $\delta_l=k^{C_5}2^{-a_*}$. This tends to zero uniformly over the checked blocks. Omit the times with $|Z_h^*|<\delta_l$. The others satisfy \eqref{d:arctest} with $\delta=\delta_l$ for large $k$. If there is at most one omission, each prefix has at most $4B$ successors by Lemma~\ref{d:arcs}. We may take a new representative for each successor at the next block. These choices require no extra coding, since a single representative controls all admissible points within the fixed prefix and group.}%
{取 $C_5>C_4$ 与 $C_3>5(C_5+1)$，置 $\delta_l=k^{C_5}2^{-a_*}$。它在所检验的块上一致趋于零。略去满足 $|Z_h^*|<\delta_l$ 的时刻。对充分大的 $k$，其余时刻满足 $\delta=\delta_l$ 的 \eqref{d:arctest}。若至多略去一次，则由引理~\ref{d:arcs}，每个前缀至多有 $4B$ 个后继。下一块可对每个后继重新选取代表。这些选取无需额外编码，因为在固定的前缀和分组内一个代表即可控制所有符合条件的点。}

\subsection{\Bi{Short arcs forced by two omissions}{两次略去所迫的短弧}}

\begin{lem}\label{d:double}
\Bi{If two tests are omitted in the same block, then with $\Delta=p_i/v-p/q$, the point $2^l\Delta\bmod1$ lies in one of $O_B(1)$ arcs of length $O_B(\delta_l)$. Their centres are independent of the weights, fractions and angle prefixes.}%
{若同一块内略去两个检验，则记 $\Delta=p_i/v-p/q$，点 $2^l\Delta\bmod1$ 落在 $O_B(1)$ 条长 $O_B(\delta_l)$ 的弧之一。这些弧的中心与权重、分数及角度前缀无关。}
\end{lem}
\begin{prf}
\Bi{Let the positions be $h,h+d'$ with $1\le d'<B$. Divide the vectors by the first unit direction, and write the second relative direction as}%
{记两个位置为 $h,h+d'$，其中 $1\le d'<B$。将向量除以第一项的单位方向，记第二项的相对方向为}
\[
          Z(h)=\chi e(-2^h\Delta),\qquad
                \chi=e(-3(\epsilon_i-\epsilon_j)/8).
\]
\Bi{The third relative direction has the same form with $i$ replaced by $t$. In this situation the three normalized weights $a_1,a_2,a_3$ and $|\Im Z(h)|$ all have positive lower bounds depending only on $B$ for large $k$. To see this, take a contrary sequence and pass to limits of the weights and relative phases with the signs and $d'$ fixed. Since $\delta_l\to0$, both sums vanish exactly in the limit.}%
{第三项的相对方向同形，只需把 $i$ 换成 $t$。在此情形下，当 $k$ 充分大时，三个归一权 $a_1,a_2,a_3$ 以及 $|\Im Z(h)|$ 均有只依赖 $B$ 的正下界。否则取一列反例，固定符号和 $d'$ 后取权和相对相位的极限。由于 $\delta_l\to0$，两个和在极限中都精确为零。}

\Bi{A zero weight would require two opposite directions at both times, impossible by the fixed-target nonreturn argument of Lemma~\ref{d:twoextend}. If all weights are positive and $Z(h)$ is real in the limit, the three directions are collinear. Then the unique largest weight equals the sum of the other two. Equality in the triangle inequality forces the same pairs of opposite directions at the second time, again impossible. This proves the lower bounds by compactness.}%
{若有零权，两个时刻都须有两个方向相反，这由引理~\ref{d:twoextend} 的固定目标不自返论证排除。若三个权重均为正而 $Z(h)$ 的极限为实数，则三方向共线。此时唯一最大权等于其余两权之和。三角不等式取等迫使第二时刻也有同样的反向对，仍不可能。紧性即给出所需下界。}

\Bi{At both times we have $\big||a_1+a_2Z(h)|^2-a_3^2\big|\ll\delta_l$, using the same weights. Subtracting gives $\Re Z(h+d')-\Re Z(h)=O_B(\delta_l)$. The lower bound for the imaginary part implies $Z(h+d')=Z(h)^{\pm1}+O_B(\delta_l)$. Thus for $\chi=e(\theta)$, one of the following holds modulo one,}%
{两个时刻均有 $\big||a_1+a_2Z(h)|^2-a_3^2\big|\ll\delta_l$，其中用同一套权重。相减得 $\Re Z(h+d')-\Re Z(h)=O_B(\delta_l)$。由虚部下界得 $Z(h+d')=Z(h)^{\pm1}+O_B(\delta_l)$。所以写 $\chi=e(\theta)$ 后，模一有下列两式之一成立}
\[
 \begin{aligned}
       (2^{d'}-1)2^{h-l}(2^l\Delta)&=O_B(\delta_l),\\
       (2^{d'}+1)2^{h-l}(2^l\Delta)&=2\theta+O_B(\delta_l).
 \end{aligned}
\]
\Bi{The integer coefficients, $h-l$, $d'$ and $\chi$ have only a bounded number of possibilities depending on $B$. This proves the lemma.}%
{其中整数系数、$h-l$、$d'$ 和 $\chi$ 的可能数目都只依赖 $B$。引理得证。}
\end{prf}

\subsection{\Bi{A second derivative estimate and the stopping count}{二阶导数估计与停止时的计数}}
\begin{prop}\label{d:stopcover}
\Bi{In the case \eqref{d:rare} under \eqref{d:remains}, each group has a cover by prefixes of lengths $L\le l\le M$ with at most $2^{Dl+o(k)}$ prefixes at each length.}%
{在满足 \eqref{d:remains} 的情形 \eqref{d:rare} 中，每组有一个由长度 $L\le l\le M$ 的前缀组成的覆盖，每种长度的前缀数至多为 $2^{Dl+o(k)}$。}
\end{prop}

\begin{prf}
\Bi{Stop at the start $l$ of the first block with two or more omissions. For each fixed integer $a$ of \eqref{d:arith}, Lemma~\ref{d:double} requires the value of}%
{在首次略去至少两次的块的起点 $l$ 停止。固定 \eqref{d:arith} 中的整数 $a$ 后，引理~\ref{d:double} 要求}
\[
                     f(c_0)=\frac{H_*2^l a}{D_0a-c_0}\pmod 1
\]
\Bi{to fall in the indicated arcs, reflected if necessary. We allow the entire integer band $|c_0|\asymp N_c$ of the chosen sign, dropping divisibility restrictions. On the corresponding real interval}%
{落入上述弧内，必要时将弧反射。放开整除限制，容许所选符号下的整个整数段 $|c_0|\asymp N_c$。在相应的实区间上，}
\begin{equation}\label{d:second}
 \begin{gathered}
 f''(c)=\frac{2H_*2^l a}{(D_0a-c)^3}\asymp 2^{-T_*},\\
 T_*=3k-l+2\omega-2\gamma
                    =2z-P+s'+2\omega-2\gamma+O(1).
 \end{gathered}
\end{equation}
\Bi{Here we used $|c|/(D_0a)=o(1)$ throughout the band. Since $\gamma\le\omega$ and $z>3x/2$, we have $T_*\ge2z-P-O(1)\ge x-O(1)$.}%
{这里用了整段上 $|c|/(D_0a)=o(1)$。因 $\gamma\le\omega$ 且 $z>3x/2$，故 $T_*\ge2z-P-O(1)\ge x-O(1)$。}

\Bi{Subdivide each target arc into polynomially many arcs of length at most $1/J$, with $J=2^{a_*}$. On such an arc centred at $\theta_0$, use the normalized Fejér kernel}%
{取 $J=2^{a_*}$，将每条目标弧分成多项式条长至多为 $1/J$ 的弧。对中心为 $\theta_0$ 的这样一条弧，使用归一化的 Fejér 核}
\[
                \frac1{J^2}\left|\sum_{r'=0}^{J-1}e(r'(\beta-\theta_0))\right|^2 .
\]
\Bi{It is at least $4/\pi^2$ on the arc by the sine quotient formula and has Fourier coefficients of modulus at most $1/J$, all zero for frequencies of magnitude at least $J$. For an integer $1\le j'<J$ put $\lambda_0=j'2^{-T_*}=o(1)$. The classical van der Corput second derivative estimate here reads}%
{由正弦商公式，它在弧上至少为 $4/\pi^2$，且 Fourier 系数的模至多为 $1/J$，绝对值至少为 $J$ 的频率处系数均为零。对整数 $1\le j'<J$，置 $\lambda_0=j'2^{-T_*}=o(1)$。经典的 van der Corput 二阶导数估计在此给出}
\begin{equation}\label{d:vdc}
          \left|\sum_{c} e(j'f(c))\right|
                         \ll N_c\sqrt{\lambda_0}+\lambda_0^{-1/2}.
\end{equation}

\Bi{For completeness, by \eqref{d:second} the derivative $j'f'$ increases at a rate comparable to $\lambda_0$ and has total change $O(N_c\lambda_0)$. Remove the intervals where it is within $\sqrt{\lambda_0}$ of an integer. There are $O(1+N_c\lambda_0)$ of them, each of length $O(\lambda_0^{-1/2})$. Also discard integer steps meeting these intervals and the end steps, within the same cost. On each remaining run the differences $t_c=j'(f(c+1)-f(c))$ increase in a single unit interval at distance at least $\sqrt{\lambda_0}$ from its endpoints. Both the supremum and total variation of $1/(e(t)-1)$ there are $O(\lambda_0^{-1/2})$, by the cotangent formula. Summing}%
{为完整起见，由 \eqref{d:second}，导数 $j'f'$ 以与 $\lambda_0$ 同阶的速率递增，总变化量为 $O(N_c\lambda_0)$。删去该导数距某整数不超过 $\sqrt{\lambda_0}$ 的区间。共有 $O(1+N_c\lambda_0)$ 段，每段长 $O(\lambda_0^{-1/2})$。再删去与它们相交的整数步及端点步，代价同阶。对每个剩余的连续段，差 $t_c=j'(f(c+1)-f(c))$ 在两个相邻整数之间递增，距两端至少为 $\sqrt{\lambda_0}$。由余切公式，$1/(e(t)-1)$ 在此的模长上界与总变差均为 $O(\lambda_0^{-1/2})$。将}
\[
            e(j'f(c))=\frac{e(j'f(c+1))-e(j'f(c))}{e(t_c)-1}
\]
\Bi{by parts therefore costs $O(\lambda_0^{-1/2})$ per run, proving \eqref{d:vdc}. Summing the Fourier bounds with the zero frequency included gives at most a constant times}%
{分部求和，每段代价为 $O(\lambda_0^{-1/2})$，即得 \eqref{d:vdc}。对 Fourier 估计求和并计入零频，落入每条小弧的整数个数至多为下式的常数倍}
\begin{equation}\label{d:arccost}
         N_c 2^{-a_*}+N_c2^{(a_*-T_*)/2}+2^{(T_*-a_*)/2}
\end{equation}
\Bi{integers per small arc. In fact $\sum_{1\le j'<J}\sqrt{j'}\ll J^{3/2}$ and $\sum_{1\le j'<J}1/\sqrt{j'}\ll\sqrt J$.}%
{因为 $\sum_{1\le j'<J}\sqrt{j'}\ll J^{3/2}$，且 $\sum_{1\le j'<J}1/\sqrt{j'}\ll\sqrt J$。}

\Bi{The second term of \eqref{d:arccost} is dominated by the first because $3a_*\le9x/10+O(1)$. For the third,}%
{因 $3a_*\le9x/10+O(1)$，\eqref{d:arccost} 中第一项可控制第二项。对第三项有}
\[
             2(\log N_c+d)-T_*-a_*
                               =P-s'-4\omega-a_*+O(1).
\]
\Bi{As $s'\le P-2\omega-x/2+O(1)\le3x/2-2\omega+O(1)$ and $\omega<x/8$, we have}%
{由 $s'\le P-2\omega-x/2+O(1)\le3x/2-2\omega+O(1)$ 和 $\omega<x/8$ 得}
\[
        P-s'-4\omega+O(1)\ \ge\ x/2-2\omega
          \ \ge\ 3x/10-2\omega/5\ \ge\ a_*-O(1).
\]
\Bi{Thus the third term is at most $O(2^d)$ times the first. Allowing the subdivisions, the $O(2^{\omega-j_0})$ choices of $a$ and the recovery cost of Lemma~\ref{d:rationalcount}, we obtain at most}%
{所以第三项至多为第一项的 $O(2^d)$ 倍。计入弧的细分、$a$ 的 $O(2^{\omega-j_0})$ 种选择和引理~\ref{d:rationalcount} 的恢复代价，得到在此块停止的四元组数至多为}
\[
       2^{\omega-j_0+\gamma+o(k)} N_c2^{-a_*}(1+2^d)
                                     \le 2^{z-a_*+o(k)}
\]
\Bi{tuples stopping at this block, since $d\ge-O(\log k)$. Before this block each prefix has had at most $4B$ successors per complete block, so the number of prefixes per tuple up to $l$ is $2^{o(k)}$. By \eqref{d:rareparams},}%
{这里用了 $d\ge-O(\log k)$。在此块之前，每个前缀在每个完整块中至多有 $4B$ 个后继，故到 $l$ 为止每个四元组的前缀数为 $2^{o(k)}$。由 \eqref{d:rareparams}，}
\[
                     z-a_*\le z-Ds'+O(1)=Dl+O(1).
\]
\Bi{This gives the required count at $l$. If we never stop early, the final $O_B(1+\log k)$ bits are free, giving $2^{z+o(k)}$ prefixes at $M$ by Lemma~\ref{d:rationalcount}.}%
{这给出 $l$ 处所需的计数。若始终未提前停止，最后 $O_B(1+\log k)$ 位可自由选取，由引理~\ref{d:rationalcount} 得到 $M$ 处的前缀至多为 $2^{z+o(k)}$ 个。}
\end{prf}

\section{\Bi{Summing the covers}{覆盖求和}}\label{d:summing}

\begin{prf}[\Bi{Proof of Theorem~\ref{d:upper}}{定理~\ref{d:upper} 的证明}]
\Bi{Extend \eqref{d:budget} to all $u>2$ by writing}%
{将 \eqref{d:budget} 延拓到所有 $u>2$，记}
\[
      D_\lambda(u)=\max\left\{\frac{2}{\lambda u},\frac2{7u-8},
                                       \frac{(4-u)_+}{7u-12}\right\}.
\]
\Bi{For fixed $k,n$ and signs, truncation at $\lambda k$ in Section~\ref{d:two} costs $O(2^{2n})$ prefixes of that length. The same cost up to $2^{o(k)}$ holds when \eqref{d:samelength} is truncated at $\lambda k$. The resulting ratio of exponents is $2/(\lambda u)$.}%
{固定 $k,n$ 和符号后，在第~\ref{d:two} 节截在 $\lambda k$ 时，长至此处的前缀为 $O(2^{2n})$ 个。当 \eqref{d:samelength} 截在 $\lambda k$ 时，代价也相同，至多多出 $2^{o(k)}$ 因子。所得指数比为 $2/(\lambda u)$。}

\Bi{In the untruncated case of Proposition~\ref{d:samecover} group the odd part $U_0$ of $q$ by $2^{h n}\le U_0<2^{h n+1}$ with $hn\in\{0,\ldots,n\}$. For each odd part at most one power of two gives $q$ in its dyadic band. There are thus at most $2^{(1+h)n+o(k)}$ prefixes, since $p$ has $O(2^n)$ choices per denominator. By the same proposition the length is}%
{在命题~\ref{d:samecover} 未截断的情形中，按 $2^{h n}\le U_0<2^{h n+1}$ 对 $q$ 的奇数部分 $U_0$ 分组，其中 $hn\in\{0,\ldots,n\}$。对每个奇数部分，至多有一个二幂因子使 $q$ 落在指定二进段内。又因每个分母有 $O(2^n)$ 种分子 $p$，故前缀至多有 $2^{(1+h)n+o(k)}$ 个。由同一命题，其长度为}
\[
              2\log V+5x=(7u-10+2h)n+O(1).
\]
\Bi{The ratio $(1+h)/(7u-10+2h)$ increases with $h$, so its maximum is $2/(7u-8)$. For the distinct fractions, Sections~\ref{d:distinct}--\ref{d:stop} give at most $2^{D_\lambda(u)l+o(k)}$ prefixes at each stopping length $l$, with $k-O(1)\le l\le\lambda k$. These estimates concern covers with variable diameters. They do not imply the analogous bound for box dimension.}%
{比值 $(1+h)/(7u-10+2h)$ 随 $h$ 递增，故最大值为 $2/(7u-8)$。对于不同分数，第~\ref{d:distinct} 至~\ref{d:stop} 节给出每个停止长度 $l$ 处至多 $2^{D_\lambda(u)l+o(k)}$ 个前缀，其中 $k-O(1)\le l\le\lambda k$。这些估计针对直径可变的覆盖，不能据此推出相同的盒维数上界。}

\Bi{All dyadic bands, signed cases, exponents in \eqref{d:groups}, retained distance scales and stopping lengths together have only polynomially many choices for fixed $k$. The function $D_\lambda$ is nonincreasing. Given $\sigma>D_\lambda(m-\eta)$, choose every exponential loss in the preceding counts so that their sum is less than $(\sigma-D_\lambda(m-\eta))/2$. Since $u\ge m-\eta$, the total $\sigma$ cost then decays exponentially in $k$, even with the polynomial factors. Each target angle of finite irrationality exponent is covered for infinitely many $k$ by \eqref{d:tests} and \eqref{d:paststrong}. Summing in $k$ gives dimension at most $D_\lambda(m-\eta)$. Let $\eta\downarrow0$ and $\lambda\uparrow1/b$, taking $\lambda\to\infty$ for $b=0$. Together with the zero-dimensional case of infinite irrationality exponent this proves the theorem.}%
{固定 $k$ 后，所有二进段、符号、\eqref{d:groups} 中的指数、所保留的距离尺度和停止长度合计只有多项式种选择。函数 $D_\lambda$ 非增。给定 $\sigma>D_\lambda(m-\eta)$，取前述计数的各指数损失，使其总和小于 $(\sigma-D_\lambda(m-\eta))/2$。由于 $u\ge m-\eta$，计入多项式因子后，总 $\sigma$ 费用仍随 $k$ 指数衰减。由 \eqref{d:tests} 和 \eqref{d:paststrong}，无理性指数有限的每个目标角都被无穷多个 $k$ 的覆盖包含。对 $k$ 求和得维数至多为 $D_\lambda(m-\eta)$。令 $\eta\downarrow0$ 和 $\lambda\uparrow1/b$，其中 $b=0$ 时令 $\lambda\to\infty$。结合无理性指数无穷的零维情形即得定理。}
\end{prf}

\appendix
\section{\Bi{Kernel estimates and the two exceptional phases}{核估计与两个例外相位}}\label{d:analytic}

\begin{prf}[\Bi{Proof of Lemma~\ref{d:phaselemma}}{引理~\ref{d:phaselemma} 的证明}]
\Bi{Write $z=2\pi t$ and $\theta=z-3\pi/4$. We first prove}%
{记 $z=2\pi t$，$\theta=z-3\pi/4$。先证}
\begin{equation}\label{d:vertical}
 \begin{gathered}
 \frac{\kerf(t)}{\cstar}=\sin\theta+\frac{3}{2z}\cos\theta+E(z),\\
 E(z)=\frac{2z^{3/2}}{\sqrt\pi}
       \int_0^\infty v\sqrt{\frac{\sqrt{1+v^2}-1}{2}}\,
                                 \exp(-zv)\dd v,\qquad
 0<E(z)\le\frac{2}{\sqrt\pi\,z^{3/2}}.
 \end{gathered}
\end{equation}
\Bi{Deform the path of $u\sqrt{1-u}\exp(\ii z u)$ from $[0,1]$ to the two upward vertical rays, subtracting the ray from $1$ and using the principal branch. The upper edge decays exponentially and a small arc about the endpoint $1$ contributes a quantity tending to zero. On the right ray $1-u=-\ii v$. Its contribution with the minus sign is}%
{将 $u\sqrt{1-u}\exp(\ii z u)$ 在 $[0,1]$ 上的积分路径变形到两条向上的竖射线，减去从 $1$ 出发的射线，并使用主值支。上边的贡献指数衰减，端点 $1$ 附近小圆弧的贡献趋于零。在右边射线上 $1-u=-\ii v$。计入负号，其贡献为}
\[
            \exp(\ii\theta)\Gamma(3/2)z^{-3/2}
                                      \left(1+\frac{3\ii}{2z}\right).
\]
\Bi{The left ray gives $-\int_0^\infty v\sqrt{1-\ii v}\exp(-zv)\dd v$. Its imaginary integrand is positive and bounded by $v^2\exp(-zv)/2$, since $\sqrt{1+v^2}-1\le v^2/2$. Taking imaginary parts and multiplying by $t^{3/2}$ gives \eqref{d:vertical}, using $\Gamma(3/2)=\sqrt\pi/2$. In particular this proves the asymptotic expansion in \eqref{d:kernelbounds}.}%
{左边射线给出 $-\int_0^\infty v\sqrt{1-\ii v}\exp(-zv)\dd v$。因 $\sqrt{1+v^2}-1\le v^2/2$，被积函数的虚部为正且至多为 $v^2\exp(-zv)/2$。取虚部并乘 $t^{3/2}$，用 $\Gamma(3/2)=\sqrt\pi/2$ 即得 \eqref{d:vertical}，特别地证明了 \eqref{d:kernelbounds} 中的渐近展开。}

\Bi{Directly in \eqref{d:kerneldef}, the moments of $u\sqrt{1-u}$ and $u^2\sqrt{1-u}$ are $4/15$ and $16/105$. Thus}%
{直接在 \eqref{d:kerneldef} 中，$u\sqrt{1-u}$ 和 $u^2\sqrt{1-u}$ 的积分为 $4/15$ 和 $16/105$。故}
\[
            |\kerf(t)|\le\min(4t^{3/2}/15,(32\pi/105)t^{5/2}).
\]
\Bi{This bounds $|\kerf(t)|$ by $0.095$ for $t\le1/2$, and differentiating under the original integral for $t\le1$ gives $|\kerf'(t)|\le2/5+32\pi/105<2$. For $t\ge1/2$ and $t\ge1$, respectively, \eqref{d:vertical} gives}%
{当 $t\le1/2$ 时这给出 $|\kerf(t)|$ 的上界 $0.095$。对原积分求导，当 $t\le1$ 时有 $|\kerf'(t)|\le2/5+32\pi/105<2$。分别对 $t\ge1/2$ 和 $t\ge1$，由 \eqref{d:vertical} 得}
\[
 \begin{aligned}
 |\kerf(t)|&\le\cstar
       \left(\sqrt{1+9/(4z^2)}+2/(\sqrt\pi\,z^{3/2})\right)<0.095,\\
 |\kerf'(t)|&\le 2\pi\cstar
      \left(1+\frac{3}{2z}+\frac{3}{2z^2}+
                              \frac{9}{\sqrt\pi\,z^{5/2}}\right)<2 .
 \end{aligned}
\]
\Bi{Indeed $|E'(z)|\le 9/(\sqrt\pi\,z^{5/2})$ by differentiating under exponential decay. Differentiating the prefactor gives at most $3/(\sqrt\pi\,z^{5/2})$ and differentiating the integrand costs at most the same bound with numerator six.}%
{事实上，利用指数衰减在积分号下求导得 $|E'(z)|\le 9/(\sqrt\pi\,z^{5/2})$。对前面的因子求导贡献至多为 $3/(\sqrt\pi\,z^{5/2})$，对被积函数求导得到的上界是把分子换成六。}

\say{Binary digits.}{二进位。}
\Bi{For the numerical comparisons we can use}%
{数值比较可用}
\begin{equation}\label{d:numbers}
 \begin{gathered}
        3.14159<\pi<3.14160,\qquad 1.414<\sqrt2<1.415,\\
       0.056<\cstar<0.057,\qquad
       0.238/t<3/(2z)<0.239/t,\qquad 0<E(z)<0.072/t^{3/2}.
 \end{gathered}
\end{equation}
\Bi{The first pair of bounds for $\pi$ follows, for instance, from the alternating arctangent series through the terms of degrees nine and eleven in $16\arctan(1/5)-4\arctan(1/239)$.}%
{例如，对 $16\arctan(1/5)-4\arctan(1/239)$ 用交错的反正切级数，分别截到九次和十一次项即可得到 $\pi$ 的上下界。}

\Bi{If $t\ge8$ and $\kerf(t)\ge-1/2000$, then \eqref{d:vertical} and \eqref{d:numbers} imply $\sin\theta>-0.043$. Since $\sin(\pi/64)>0.049$,}%
{若 $t\ge8$ 且 $\kerf(t)\ge-1/2000$，则 \eqref{d:vertical} 与 \eqref{d:numbers} 推出 $\sin\theta>-0.043$。因 $\sin(\pi/64)>0.049$，}
\[
                         47/128<\fr t<113/128 .
\]
\Bi{If this holds now and three doublings later, the current binary expansion cannot start with $010$ or $111$. These give a value above $15/16$ or below $1/16$, respectively, after three doublings. The start $00$ is ruled out directly. Under the hypothesis of \eqref{d:finitephase} apply these exclusions at $t=2^j y$ for $3\le j\le H-3$. Any zero must be followed by two ones, and no three ones occur successively in this range. Thus the first $H-5$ digits of $\fr{8y}$ agree with a shift of the periodic word $011$. Keeping the integer part of $8y$ gives a point $y'$ with}%
{若此限制在当前及三次倍角后均成立，则当前二进展开不能以 $010$ 或 $111$ 开始，因为三次倍角后将分别得到大于 $15/16$ 或小于 $1/16$ 的值。开头 $00$ 被直接排除。在 \eqref{d:finitephase} 的假设下，对 $3\le j\le H-3$ 的 $t=2^j y$ 使用这些排除条件。在此范围内，任一零后面必跟两个一，且不能连有三个一。因此 $\fr{8y}$ 的前 $H-5$ 位与周期字 $011$ 的某个平移一致。保留 $8y$ 的整数部分，得到点 $y'$ 满足}
\[
       1\le y'<2,\qquad \fr{8y'}\in\{3/7,6/7,5/7\},\qquad
                                 |y-y'|\le 8\cdot2^{-H}.
\]
\Bi{Here $y=2$ was already excluded by the first fractional-part test.}%
{这里第一个小数部分检验已经排除了 $y=2$。}

\say{Backward steps.}{逆向倍角。}
\Bi{Starting from $8y'$ and halving, let $t$ be the first value whose fractional part is off this three-cycle. It exists because the values tend to zero. We have $t\le4y'<8$ and $\fr t\in\{3/14,13/14,5/14\}$ by taking the noncyclic preimages. The following table gives upper bounds at the adverse tests. In the first three rows $n$ is an integer and the bounds apply for the entire indicated range.}%
{从 $8y'$ 开始反复减半，令 $t$ 为小数部分首次离开该三循环的值。因这些值趋于零，故这样的值存在。有 $t\le4y'<8$，取不在循环内的原像得 $\fr t\in\{3/14,13/14,5/14\}$。下表给出反面检验处的上界。前三行中 $n$ 为整数，界对所列整个范围成立。}

\[
 \begin{array}{cccc}
 \toprule
 t &\sin\theta &\cos\theta &\kerf(t)/\cstar\\
 \midrule
 3/14+n,\ n\ge1  &-0.84& 1&-0.02\\
 13/14+n,\ n\ge0 &-0.33& 0&-0.02\\
 5/14+n,\ n\ge3  &-0.111&1&-0.02\\
 6/7             & 0.113&-0.99&-0.02\\
 33/28           &-0.94&1&-0.02\\
 \bottomrule
 \end{array}
\]
\Bi{For the last column use \eqref{d:numbers} at the smallest $t$ in each row, using $0.238$ for the negative cosine bound. All the trigonometric comparisons here and below follow by reducing to $[0,\pi/2]$ and bracketing sine by its alternating series through degrees nine and eleven, cosine through degrees eight and ten. Use the lower and upper bounds for $\pi$ in \eqref{d:numbers} term by term according to sign. The remaining square-root comparisons can be squared. In particular each row gives $\kerf(t)<-0.001$.}%
{最后一列在每行最小的 $t$ 处用 \eqref{d:numbers}，当余弦上界为负时用 $0.238$。这里和下文的三角比较均可通过归约到 $[0,\pi/2]$ 后使用交错级数的上、下界得到，正弦截到九次和十一次，余弦截到八次和十次。各项按符号使用 \eqref{d:numbers} 中 $\pi$ 的上下界。余下的平方根比较可通过平方完成。特别地，各行均给出 $\kerf(t)<-0.001$。}

\Bi{An exit at $3/14$ leads after two doublings to $6/7$. An exit at $33/14$ can be tested one step earlier at $33/28$. All adverse tests actually used are at times $-1\le j\le3$, since their arguments are at least $6/7$ and below eight. The change from $y'$ to $y$ costs at most $128\cdot2^{-H}<0.0005$ by the derivative bound, contradicting the hypothesis whenever an adverse test is reached. The only exits remaining are $5/14$ and $19/14$. Normalizing them to $[1,2)$ by powers of two yields $y'=10/7$ or $19/14$, proving \eqref{d:finitephase}.}%
{若在 $3/14$ 退出，则两次倍角后为 $6/7$。若在 $33/14$ 退出，则可在前一步 $33/28$ 检验。实际使用的反面检验都在时刻 $-1\le j\le3$ 内，因为其自变量至少为 $6/7$ 且小于八。由导数界，从 $y'$ 换成 $y$ 的误差至多为 $128\cdot2^{-H}<0.0005$，故遇到反面检验时均与假设矛盾。只剩在 $5/14$ 或 $19/14$ 退出。用二幂将它们归一到 $[1,2)$，得到 $y'=10/7$ 或 $19/14$，即证 \eqref{d:finitephase}。}

\say{Positive tests.}{正值检验。}
\Bi{The original integral is strictly positive for $0<t\le1/2$. For the two exceptional values and their dyadic multiples above $1/2$, the following lower bounds suffice. In the last three rows $n$ is a nonnegative integer.}%
{当 $0<t\le1/2$ 时原积分严格为正。对两个例外值及其大于 $1/2$ 的二幂倍数，使用以下下界即可。末三行中 $n$ 为非负整数。}
\[
 \begin{array}{cccc}
 \toprule
 t &\sin\theta &\cos\theta &\kerf(t)/\cstar\\
 \midrule
 19/28 &0.93&-1&0.02\\
 19/14 &-0.113&0.99&0.02\\
 5/7+n &0.84&-1&0.02\\
 10/7+n &0.32&0&0.02\\
 20/7+n &0.111&-1&0.02\\
 \bottomrule
 \end{array}
\]
\Bi{Indeed after $19/28,19/14$ the orbit goes to $19/7=5/7+2$. Starting at $5/7$ the three fractional parts recur in the order $5/7,3/7,6/7$. The positive remainder in \eqref{d:vertical} and \eqref{d:numbers} give the last column, hence $\kerf(t)>0.001$ at all of these arguments.}%
{事实上，经过 $19/28,19/14$ 后轨道到达 $19/7=5/7+2$。从 $5/7$ 开始的三个小数部分按 $5/7,3/7,6/7$ 循环。利用 \eqref{d:vertical} 的正余项和 \eqref{d:numbers} 得到末列，故在这些自变量处均有 $\kerf(t)>0.001$。}
\end{prf}


\section{\Bi{Rational checks and finite examples}{有理数核验与有限算例}}\label{d:cert}

\say{Endpoint ratios.}{端点比。}
\Bi{The analytic proof of Theorem~\ref{d:sharpgrid} uses only \eqref{d:separate}. The following tighter enclosures quantify the two thresholds. All endpoints are exact decimals.}%
{定理~\ref{d:sharpgrid} 的解析证明只用到 \eqref{d:separate}。以下更细的包围给出两个阈值的大小。所有端点均为精确小数。}
\[
 \begin{aligned}
 1.58606025506084615057901&< A <1.58606025506084615057902,\\
 1.38755934116526759392797&< C <1.38755934116526759392799.
 \end{aligned}
\]
\Bi{For each row of the table the root is strictly between $p/10^{24}$ and $(p+1)/10^{24}$. The two right columns are integer lower bounds, accurate to less than one unit, for $10^{30}\psi$ at the left and right endpoints respectively, where $\psi(t)=t^{-3/2}\kerf(t)$.}%
{表中每行的根严格介于 $p/10^{24}$ 与 $(p+1)/10^{24}$ 之间。记 $\psi(t)=t^{-3/2}\kerf(t)$。右两列分别为左右端点处 $10^{30}\psi$ 的整数下界，误差均小于一。}
\[
 \begin{array}{crrr}
 \toprule
 & p & \Bi{\text{Left}}{\hbox{\zhabstract 左端}} & \Bi{\text{Right}}{\hbox{\zhabstract 右端}}\\
 \midrule
 a_0&844752211782168763140728&256743&-201830\\
 b_0&1339827908482440513200071&-63861&160961\\
 a_1&1859090729968733603280043&91840&-47698\\
 \bottomrule
 \end{array}
\]

\Bi{Here is one way to verify all six signs. Use $\pi/4=\arctan(1/2)+\arctan(1/3)$, bounding each arctangent by its first 96 and 97 terms. Round the resulting bounds for $\pi$ outwards to 50 places, obtaining $p_-,p_+$. For $z=(p_-+p_+)t$ replace $\sin(2\pi tu)$ by the degree 104 Taylor polynomial for $\sin(zu)$ about zero. The integrated error is bounded by}%
{六个符号可按下法验证。用 $\pi/4=\arctan(1/2)+\arctan(1/3)$，每个反正切用前 96 项和前 97 项夹住。将所得 $\pi$ 的界向外舍入到 50 位小数，得到 $p_-,p_+$。令 $z=(p_-+p_+)t$，把 $\sin(2\pi tu)$ 换成 $\sin(zu)$ 在零点的 104 阶 Taylor 多项式。积分误差至多为}
\[
 \frac{z^{105}}{105!}+(p_+-p_-)t,\qquad
 \int_0^1 u^n\sqrt{1-u}\dd u=2\sum_{h=0}^n\frac{(-1)^h\binom nh}{2h+3}.
\]
\Bi{The bound uses the Taylor remainder and the Lipschitz constant one of sine. The moment follows by $u=1-v^2$. Apply Lemma~\ref{d:lobes} and divide the root bounds outwards. The file \code{certificates/ratio.json} records these inequalities. The independent verifier \code{verification/ratio.py} implements this argument. The generator uses a different arctangent identity and a recurrence for the integrated terms, described in \code{docs/ratio.md}.}%
{误差界来自 Taylor 余项和正弦的 Lipschitz 常数一。矩公式由 $u=1-v^2$ 得到。应用引理~\ref{d:lobes} 并将根区间向外相除即可。\code{certificates/ratio.json} 记录这些不等式。独立验证程序 \code{verification/ratio.py} 实现上述论证。生成程序采用另一反正切恒等式和积分项递推，见 \code{docs/ratio.md}。}

\say{Five closed intervals.}{五个闭区间。}
\Bi{Here is a finite version of the sign phenomenon. In \eqref{d:scales} take $n=1278$, $q=2^{1279}-1$, $p=\lfloor q(\sqrt5-1)/2\rfloor$ and the pairs $M,U$ in the table. Use \eqref{d:theta} with}%
{下面给出符号现象的有限实例。在 \eqref{d:scales} 中取 $n=1278$，$q=2^{1279}-1$，$p=\lfloor q(\sqrt5-1)/2\rfloor$，$M,U$ 见下表。在 \eqref{d:theta} 中取}
\[
 \theta_0=\tfrac98-\fr{(5/7)2^{K-k_L}},\qquad
            \theta_0+1/256\le\theta\le\theta_0+1/128 .
\]
\Bi{At every real point of each closed interval, the signs of $S_\alpha(2^l)$ for $l_0\le l\le K-14$ are positive. The last column gives the signs for $K-13\le l\le K$ in order, using 1 for positive and 0 for negative.}%
{在各闭区间的每个实点上，$l_0\le l\le K-14$ 时 $S_\alpha(2^l)$ 均为正。末列按次序给出 $K-13\le l\le K$ 时的符号，1 表正，0 表负。}
\[
 \begin{array}{rrrrc}
 \toprule
 M&U&l_0&K&\Bi{\text{Last fourteen}}{\hbox{\zhabstract 末十四步}}\\
 \midrule
 3& 6&3075& 7668&11111111101100\\
 3&15&3075&19170&11111111011000\\
 3&30&3075&38340&11111111011000\\
 3&75&3075&95850&11111111110110\\
 4&42&3586&53676&11111111011000\\
 \bottomrule
 \end{array}
\]
\Bi{This is a computer-assisted assertion. The complete finite proof accompanies \code{certificates/signs.json} in \code{docs/signs.md} and its Chinese version. Both programs compute the common continued-fraction prefix from the rational endpoints. One checks cylinder containment and the other uses simultaneous Euclidean division. They bound the nonconvergents in \eqref{d:expand}, the unprescribed weights and the unknown tail separately. Concentrating the final fourteen tests on $C_L$ gives an explicit margin for each sign. The margins hold uniformly for all irrationals in an interval, hence extend to the rationals and endpoints by continuity of the finite sum. These examples require no primality assumption on $q$ and imply no asymptotic assertion.}%
{这是计算机辅助结论。配套证书为 \code{certificates/signs.json}，完整有限证明见 \code{docs/signs.zh-CN.md} 及其英文版。两个程序均从有理端点计算共同连分数前缀，一个检验柱包含，另一个同时执行欧几里得除法。它们分别控制 \eqref{d:expand} 中的非收敛分数、未指定权重和未知尾部。最后十四步集中检验 $C_L$，给出每个符号的显式余量。这些余量对区间内所有无理点一致，故由有限和的连续性延伸到有理点及端点。算例无需假设 $q$ 为素数，也不推出渐近结论。}

\section{\Bi{Finite estimates and the Lean proofs}{有限估计与 Lean 证明}}\label{d:lean}

\Bi{The proof of Theorem~\ref{d:larger} checked in Lean starts at the finite sum. We outline the alternative estimates to make the correspondence explicit. For $1\le q\le N$ put $r_q=\operatorname{round}(q\alpha)/q$, $x_q=q(\alpha-r_q)$ and}%
{Lean 核验的定理~\ref{d:larger} 的证明从有限和出发。下面概述这条证明所用的另一组估计，以便逐项对应。对 $1\le q\le N$ 置 $r_q=\operatorname{round}(q\alpha)/q$，$x_q=q(\alpha-r_q)$，并记}
\[
 \begin{aligned}
 f(m)&=qm\sqrt{(N-qm)_+},&
 T_q&=\frac1{Nq^2}\sum_{m=0}^N f(m)\sin(2\pi m x_q),\\
 U_q&=\frac1{q^2\max(1/N,|\alpha-r_q|)},&
 S_\alpha(N)&=\sum_{q=1}^N T_q .
 \end{aligned}
\]
\Bi{The last equality interchanges two finite sums. We have $\abs{T_q}\le N^{3/2}/q^3$. For the oscillatory bound, put $h=\lceil1/(4|x_q|)\rceil$. Then $1/4\le h|x_q|\le3/4$ and $|1-e(hx_q)|\ge1$. Multiply the corresponding complex sum by $(1-e(hx_q))^2$. Its new coefficients}%
{末式交换两个有限和即得。直接有 $\abs{T_q}\le N^{3/2}/q^3$。为利用振荡，取 $h=\lceil1/(4|x_q|)\rceil$，则 $1/4\le h|x_q|\le3/4$ 且 $|1-e(hx_q)|\ge1$。把相应复数和乘以 $(1-e(hx_q))^2$，所得系数}
\[
                    f(m)-2f(m-h)+f(m-2h)
\]
\Bi{sum to zero, extending $f$ by zero. They are nonpositive for $m\ge2h$, $qm\le N$ by concavity. Positive contributions can come only from the two ends, each with at most $2h$ terms bounded by $N\sqrt{2qh}$. Thus the sum of absolute coefficients is at most $8hN\sqrt{2qh}$. Since $h\le1/|x_q|$, combining the estimates gives $\abs{T_q}\le12U_q^{3/2}$.}%
{之和为零，其中 $f$ 在范围外补零。由凹性，在 $m\ge2h$、$qm\le N$ 时系数非正。正贡献只可能来自两端，每端至多 $2h$ 项，每项不超过 $N\sqrt{2qh}$。故系数绝对值之和至多为 $8hN\sqrt{2qh}$。利用 $h\le1/|x_q|$ 并合并两界，得 $\abs{T_q}\le12U_q^{3/2}$。}

\Bi{Write $d$ for the reduced denominator of $r_q$, $k=q/d$, $D=2^{\lfloor\log d\rfloor}$ and $j=\lfloor4D^2|\alpha-r_q|\rfloor$. On any subset of $1\le q\le N\le2^l$ with $k^2U_q\le V$, $V\ge1$, we have}%
{记 $d$ 为 $r_q$ 的既约分母，$k=q/d$，$D=2^{\lfloor\log d\rfloor}$，$j=\lfloor4D^2|\alpha-r_q|\rfloor$。在 $1\le q\le N\le2^l$ 中任取满足 $k^2U_q\le V$ 的子集，$V\ge1$，则}
\begin{equation}\label{d:bins}
                  \sum\abs{T_q}\le480(l+1)^3V^{3/2}.
\end{equation}
\Bi{Indeed $(D,k,j,\operatorname{sgn} x_q)$ determines $q$. Two candidate fractions on the same side in the same bin are closer than $1/(4D^2)$, forcing equality. Also $j<8N^2$ and $(j+1)kU_q^{3/2}\le5V^{3/2}$ by $k^2U_q d^2|\alpha-r_q|\le1$. Sum over the two signs, $l+1$ sizes and the harmonic sums in $k$ and $j+1$, bounded by $l+1$ and $2l+4$. This is the estimate of \code{BlockSum.subset_bound}.}%
{事实上 $(D,k,j,\operatorname{sgn} x_q)$ 确定 $q$。同侧同格的两个候选分数相距严格小于 $1/(4D^2)$，故必须相等。又有 $j<8N^2$，由 $k^2U_q d^2|\alpha-r_q|\le1$ 得 $(j+1)kU_q^{3/2}\le5V^{3/2}$。对两个符号、$l+1$ 种大小以及 $k$ 与 $j+1$ 的调和和求和，后两者分别至多为 $l+1$ 与 $2l+4$。这就是 \code{BlockSum.subset_bound} 的估计。}

\Bi{For $v>\mu$ finite, $\abs{\alpha-r_q}\gg_{\alpha,v}d^{-v}$ gives $V\ll_{\alpha,v} N^{1-2/v}$ by splitting at $d=N^{1/v}$. The lower bound is automatic for $\mu=2$. Assume $\mu>2$. Take $2<t<\mu$ close to $\mu$ and $v>\mu$ so that $\gamma=(v-2)/(v-1)<t-2$. When $\mu=\infty$ take $V=N$ for the upper bound and use $t>3$, $\gamma=1$ below. For unbounded $q$ choose $|\alpha-p/q|<q^{-t}$ and a dyadic $N$ with $1/8\le N|\alpha-p/q|\le1/4$. For large $q$ we have $8q\le N$ and $r_q=p/q$. All blocks with $r_h=p/q$ are nonnegative after multiplication by $\operatorname{sgn}(\alpha-p/q)$. The $q$th block contributes at least $N^{3/2}/(512q^3)$ in modulus by restricting to $\lfloor N/(4q)\rfloor<m\le2\lfloor N/(4q)\rfloor$. For the other fractions $r_h$ of reduced denominator $d$,}%
{若 $v>\mu$ 有限，则由 $\abs{\alpha-r_q}\gg_{\alpha,v}d^{-v}$ 在 $d=N^{1/v}$ 处分开，得 $V\ll_{\alpha,v} N^{1-2/v}$。$\mu=2$ 时下界由非负性给出。以下设 $\mu>2$。取充分接近 $\mu$ 的 $2<t<\mu$ 及 $v>\mu$，使 $\gamma=(v-2)/(v-1)<t-2$。若 $\mu=\infty$，上界取 $V=N$，下文用 $t>3$、$\gamma=1$。取无界的 $q$ 使 $|\alpha-p/q|<q^{-t}$，选二幂 $N$ 使 $1/8\le N|\alpha-p/q|\le1/4$。当 $q$ 足够大时有 $8q\le N$ 且 $r_q=p/q$。满足 $r_h=p/q$ 的各块乘以 $\operatorname{sgn}(\alpha-p/q)$ 后均非负。第 $q$ 块仅取 $\lfloor N/(4q)\rfloor<m\le2\lfloor N/(4q)\rfloor$ 即知绝对贡献至少为 $N^{3/2}/(512q^3)$。对既约分母为 $d$ 的其他分数 $r_h$，}
\[
             1/(dq)\le |r_h-p/q|\le2\max(1/N,|\alpha-r_h|).
\]
\Bi{This permits $V\ll q^\gamma$ in \eqref{d:bins}, by balancing $d^{v-2}$ and $q/d$ in the finite case. The resulting power $3\gamma/(2t)$ is below $R(t)$. Letting $t\uparrow\mu$ proves the lower bound. The Lean theorem \code{DirectionalGrowth.larger_exponent} takes the maximum of two actual limsups. Its parameter \code{rho} is $1/\mu$, defined as zero for unbounded approximation orders. The zero term at $n=N$ and the value at logarithmic index zero do not change the stated sum or the limsup.}%
{有限情形平衡 $d^{v-2}$ 和 $q/d$ 即可在 \eqref{d:bins} 中取 $V\ll q^\gamma$。所得幂次 $3\gamma/(2t)$ 小于 $R(t)$。令 $t\uparrow\mu$ 得下界。Lean 定理 \code{DirectionalGrowth.larger_exponent} 取两个实际的上极限之最大值。参数 \code{rho} 为 $1/\mu$，逼近阶无界时定义为零。$n=N$ 的零项和对数指标为零处的取值不影响所述有限和及上极限。}

\Bi{For general samples write $\Delta=|\alpha-p/q|$ and take $N\Delta\le C'$, $C'\ge1$. The preceding spacing argument now uses $V\ll(qC')^\gamma$. For a block with $r_h=p/q$, the left endpoint integral approximation for $\psi(N\Delta)$ has mesh $h/N$. The variation of the square root telescopes, and the remaining factors vary by at most $(1+8N\Delta)h/N$ per cell. The last cell may extend past 1, with the square root set to zero. This gives}%
{对一般取样记 $\Delta=|\alpha-p/q|$，设 $N\Delta\le C'$ 且 $C'\ge1$。前述间距论证改用 $V\ll(qC')^\gamma$。对 $r_h=p/q$ 的块，用步长 $h/N$ 的左端点和逼近 $\psi(N\Delta)$。根号项的变化量可望远镜求和，其他因子每格变化至多 $(1+8N\Delta)h/N$。末格可越过一，根号在该处取零。由此得到}
\[
 \left|T_h-\operatorname{sgn}(\alpha-p/q)\frac{N^{3/2}}{h^3}\psi(N\Delta)\right|
                          \le (3+16N\Delta)\frac{\sqrt N}{h^2}.
\]
\Bi{For the reduced denominator $d$ of $p/q$, summing over all such $h\le N$ costs at most $38C'\sqrt N/d^2$. If also $76(C')^2q\le N$, then $d\le q\le N$ and $q\Delta\le1/(76C')<1/2$, so $r_q=r_d=p/q$. Hence $s\,\operatorname{sgn}(\alpha-p/q)\psi(N\Delta)\ge1/C'$ gives $s\sum_{r_h=p/q}T_h\ge N^{3/2}/(2C'd^3)$. For the absolute value test we can choose $s$ after evaluating the sign. The tests allow $C'=N^\eta$ for arbitrarily small $\eta>0$. The strict separation of powers absorbs this loss.}%
{设 $p/q$ 的既约分母为 $d$。对所有这样的 $h\le N$ 求和，误差至多为 $38C'\sqrt N/d^2$。若再有 $76(C')^2q\le N$，则 $d\le q\le N$ 且 $q\Delta\le1/(76C')<1/2$，故 $r_q=r_d=p/q$。于是当 $s\,\operatorname{sgn}(\alpha-p/q)\psi(N\Delta)\ge1/C'$ 时，有 $s\sum_{r_h=p/q}T_h\ge N^{3/2}/(2C'd^3)$。对绝对值检验，可依符号选择 $s$。检验允许取 $C'=N^\eta$，其中 $\eta>0$ 任意小。严格的幂次间隔可以吸收这一损失。}

\Bi{In Lean, \code{LogDense.larger_of_dense} and \code{PowerWindows.growth_of_negative} prove the sufficiency directions of Theorem~\ref{d:criterion}(i) and (ii) with the displayed tests. The latter uses \code{PowerWindows.detects_iff_negative} to convert (T) to two tests of the unscaled integral. The implications from negative intervals, including the two-interval step at equality, are \code{RatioCriterion.below_ratio} and \code{TwoIntervals.growth_next}. The location of these intervals is supplied by the paper.}%
{Lean 中 \code{LogDense.larger_of_dense} 和 \code{PowerWindows.growth_of_negative} 按正文条件证明定理~\ref{d:criterion}(i)、(ii) 的充分性。后者用 \code{PowerWindows.detects_iff_negative} 把 (T) 转换为对未缩放积分的两种检验。由负区间推出的结论，包括临界处的双区间步骤，见 \code{RatioCriterion.below_ratio} 和 \code{TwoIntervals.growth_next}。区间位置由本文的解析证明给出。}

\Bi{The Lean component \code{ExactResults.ArcWindows} proves a general closed-cell bound for a sequence of real arc tests. The results \code{actual_count}, \code{binary_sharp} and \code{one_omission} give the counting step in Lemma~\ref{d:arcs}. In that notation the radix is two and the retained count is one, or two for an omitted test. With $r$ steps left including the current one, multiplying the normalized arc width by $2^r$ gives at most $2^{r-1}+1/2<2^{r-1}+1$. The omitted test can use a full period. These are the required width hypotheses.}%
{Lean 组件 \code{ExactResults.ArcWindows} 对一列实坐标弧检验证明了一般的闭格上界。其中 \code{actual_count}、\code{binary_sharp} 和 \code{one_omission} 给出引理~\ref{d:arcs} 中的计数步骤。在该记号下，基数取二，保留数取一，略去检验时取二。若含当前步在内余下 $r$ 步，将归一弧宽乘以 $2^r$ 后至多为 $2^{r-1}+1/2<2^{r-1}+1$。略去检验的步骤可以取整个周期。这些正是所需的宽度条件。}

\Bi{The converse sampling results, the amplitude formula, the endpoint constructions, the dimension theorems and the rational certificate calculations have not been verified in Lean. The range below \eqref{d:bcrit} and the dimensions for prescribed weak exponents on the grid of Theorem~\ref{d:fullgrid} remain open here.}%
{取样判据的逆向、幅值公式、临界构造、维数定理及有理数证书计算尚未经 Lean 核验。本文仍未确定 \eqref{d:bcrit} 以下的精确维数，也未确定定理~\ref{d:fullgrid} 的网格上指定弱侧指数时的维数。}

\Disclosure
\begin{sources}

\bibitem{DJ} Arnaud Durand and Stéphane Jaffard. Multivariate Davenport series.
In Julien Barral and Stéphane Seuret (eds.), \emph{Further Developments in Fractals and Related Fields}, Birkhäuser (2013), 63–113. \RefArxiv{1205.2343v1}.
\bibitem{BH} Frédéric Bayart and Yanick Heurteaux. Multifractal analysis of the divergence of Fourier series.
\emph{Annales scientifiques de l'École normale supérieure} \textbf{45} (2012), 927–946. \DOI{10.24033/asens.2180}. \RefArxiv{1103.3027v1}.
\bibitem{BHP} Frédéric Bayart and Yanick Heurteaux. Multifractal phenomena and packing dimension.
\emph{Revista Matemática Iberoamericana} \textbf{35} (2019), 767–804. \DOI{10.4171/RMI/1069}. \RefArxiv{1610.00981v1}.
\bibitem{Petry} Izabela Petrykiewicz. Hölder regularity of arithmetic Fourier series arising from modular forms.
Preprint (2014). \RefArxiv{1311.0655v3}.
\bibitem{RSV} Arindam Roy, Jagannath Sahoo and Akshaa Vatwani. Improved Omega results for Riesz sums of a class of $L$-functions.
Preprint (2026). \RefArxiv{2611.28981v1}.
\bibitem{FH} Lorenz Frühwirth and Manuel Hauke. On the metric upper density of Birkhoff sums for irrational rotations.
\emph{Nonlinearity} \textbf{36} (2023), 7065–7104. \DOI{10.1088/1361-6544/ad086f}. \RefArxiv{2303.15992v2}.
\bibitem{AG} Gaurav Aggarwal and Alexander Gorodnik. Lattice points in polygons: discrepancy spectrum and Hausdorff dimension.
Preprint (2026). \RefArxiv{2612.14661v1}.
\bibitem{JCZ} Lirui Jia, Tianxin Cai and Wenguang Zhai. On the sign changes of a weighted divisor problem.
Preprint (2016). \RefArxiv{1603.04977v2}.
\bibitem{Schl} Johannes Schleischitz. Metric results on sumsets and Cartesian products of classes of Diophantine sets.
\emph{Results in Mathematics} \textbf{78} (2023), Paper No.~215. \DOI{10.1007/s00025-023-02000-7}. \RefArxiv{2002.08228v5}.
\bibitem{Bad} Johannes Schleischitz. The set of $\Phi$ badly approximable matrices has full Hausdorff dimension.
\emph{Mathematische Zeitschrift} \textbf{309} (2025), Paper No.~73. \DOI{10.1007/s00209-025-03714-w}.
\bibitem{vP} Alfred J. van der Poorten. Symmetry and folding of continued fractions.
\emph{Journal de théorie des nombres de Bordeaux} \textbf{14} (2002), 603–611. \DOI{10.5802/jtnb.377}.
\bibitem{BS} Shaun Bullett and Pierrette Sentenac. Ordered orbits of the shift, square roots, and the devil's staircase.
\emph{Mathematical Proceedings of the Cambridge Philosophical Society} \textbf{115} (1994), 451–481. \DOI{10.1017/S0305004100072236}.
\bibitem{Brown} Margaret Brown. Expanding maps on flowers, interval exchange transformations, and ergodic optimization.
\emph{Dynamical Systems} online first (2026). \DOI{10.1080/14689367.2026.2739214}. \RefArxiv{2605.06962v1}.
\end{sources}
\end{document}
