\def\VersionDate{2026-12-27}
\def\PaperName{\Bi{Restricted denominators and a prescribed irrationality exponent}{受限分母逼近与给定的无理性指数}}
\def\DisplayTitle{\Bi{Restricted denominators and\\a prescribed irrationality exponent}{受限分母逼近与给定的无理性指数}}
\def\ShortName{\Bi{Restricted denominators and a prescribed irrationality exponent}{受限分母逼近与给定的无理性指数}}
\def\FieldName{\Bi{METRIC DIOPHANTINE APPROXIMATION}{度量丢番图逼近}}
\newcommand{\Hf}{\mathcal H^f}
\newcommand{\Dset}{\mathcal D}
\newcommand{\Qset}{\mathcal Q}
\newcommand{\Wlim}{\mathcal W}
\newcommand{\Eset}{\mathcal E}
\newcommand{\mob}{\mu_{\mathrm M}}
\begin{document}
\Front{\Bi{Fix an irrationality exponent $\tau\ge2$. We give a zero--infinity law for the Hausdorff measure of the points of exponent exactly $\tau$ that satisfy each of countably many rational approximation conditions infinitely often. Each condition allows an arbitrary radius at each denominator and uses all reduced numerators. For finite $\tau$ the test discards radii below $q^{-\tau-\eps}$ for each fixed $\eps>0$. Its sufficiency rests on counting pairs of nearby reduced fractions while excluding excessively accurate ordinary approximations. For denominators $3^n$ and error strictly below $q^{-s}$, imposing ordinary exponent $s$ leaves dimension $1/s$ and infinite critical measure for every finite $s\ge2$. We also compute the measure of a set defined using convergent denominators and obtain a lower bound for a single Hölder level of a generalized Riemann function.}%
{给定无理性指数 $\tau\ge2$，要求一个点的通常无理性指数恰为 $\tau$，并且对可数个有理逼近条件分别有无穷多次命中。每个条件在各分母上任意指定半径，保留所有既约分子。我们给出此交集的豪斯多夫测度为零或无穷的充要判据。对有限的 $\tau$，需要对每个固定的 $\eps>0$ 舍去小于 $q^{-\tau-\eps}$ 的半径。证明充分性时，我们通过计数相邻的既约分数对，排除过于精确的通常有理逼近。若分母限于 $3^n$，误差严格小于 $q^{-s}$，再要求通常无理性指数为 $s$，则对每个有限的 $s\ge2$，维数仍为 $1/s$，临界测度无穷。我们还计算了由渐近分母确定的一类集合的测度，得到广义黎曼函数的单个霍尔德指数等值集的维数下界。}}%
{\Bi{irrationality exponent, restricted denominators, Hausdorff measure, mass transference, Hölder spectrum}%
{无理性指数，受限分母，豪斯多夫测度，质量转移，霍尔德谱}}

\section{\Bi{The approximation problem}{逼近问题}}\label{s:problem}

\Bi{Suppose that $s\ge2$ is finite. How large is the set of irrational $x\in(0,1)$ for which}%
{固定有限实数 $s\ge2$。在区间 $(0,1)$ 内，考虑满足下列条件的无理数 $x$，}
\begin{equation}\label{e:ternary}
  \left|x-\frac p{3^n}\right|<3^{-ns},\qquad 3\nmid p,\qquad p,n\in\N
\end{equation}
\Bi{holds for infinitely many $n$, while the ordinary irrationality exponent of $x$ is exactly $s$? Eceizabarrena posed this question in \cite{MO}. The restricted approximation condition alone gives dimension $1/s$. The points with ordinary exponent greater than $s$ form a set of dimension $2/s$. A comparison of these dimensions gives no lower bound after the latter points are removed. We prove that the dimension stays at $1/s$ and the critical measure remains infinite.}%
{要求上式对无穷多个 $n$ 成立，而且 $x$ 的通常无理性指数恰为 $s$。这样的点集有多大？这是 Eceizabarrena 在 \cite{MO} 提出的问题。仅要求受限分母逼近时，维数为 $1/s$。通常无理性指数大于 $s$ 的点集维数为 $2/s$。单从这两个维数无法推出删去后者后还剩多大。我们将证明，维数仍为 $1/s$，临界测度仍为无穷。}

\Bi{Let $\N=\{1,2,\ldots\}$. For $r\colon\N\to[0,\infty)$ write}%
{记 $\N=\{1,2,\ldots\}$。对任意函数 $r\colon\N\to[0,\infty)$ 定义}
\[
 \Wlim(r)=\limsup_{q\to\infty}
     \bigcup_{\substack{p\in\Z\\(p,q)=1}}
       \left(\frac pq-r(q),\frac pq+r(q)\right).
\]
\Bi{A zero radius contributes the empty set. Write $\Wlim_t=\Wlim(q\mapsto q^{-t})$ and define $\mu(x)=\sup\{t>0:x\in\Wlim_t\}$ for $x\in\R\setminus\Q$. In particular $\mu(x)\ge2$ by Dirichlet's theorem. Fix a finite or countably infinite family $(r_i)_{i\in I}$, possibly empty. The witnesses for different $i$ may use different denominators. Let $F$ be a countable union of closed Lebesgue null sets. Our object is}%
{零半径给出空集。记 $\Wlim_t=\Wlim(q\mapsto q^{-t})$，对 $x\in\R\setminus\Q$ 取 $\mu(x)=\sup\{t>0:x\in\Wlim_t\}$。由狄利克雷逼近定理，$\mu(x)\ge2$。固定有限或可数无穷的函数族 $(r_i)_{i\in I}$，允许空族。不同的 $i$ 可以使用不同的分母。设 $F$ 为可数个勒贝格零测闭集的并。本文考察}
\begin{equation}\label{e:target}
 \Eset_\tau=
 \left(\{x\in\R\setminus\Q:\mu(x)=\tau\}
      \cap\bigcap_{i\in I}\Wlim(r_i)\right)\setminus F,
 \qquad 2\le\tau\le\infty.
\end{equation}
\Bi{The empty intersection is $\R$. A gauge $f:[0,\infty)\to[0,\infty)$ is continuous and nondecreasing, with $f(0)=0$ and $f(l)>0$ for $l>0$. For $E\subset\R$ write $|J|$ for interval length and use countable covers by bounded intervals to define}%
{空交取 $\R$。量规 $f:[0,\infty)\to[0,\infty)$ 连续非降，满足 $f(0)=0$，并在 $l>0$ 时有 $f(l)>0$。对 $E\subset\R$ 的可数有界区间覆盖取下确界，用 $|J|$ 表示区间长度，定义}
\[
 \mathcal H^f_\rho(E)=\inf\left\{\sum_m f(|J_m|):
     E\subset\bigcup_m J_m,\quad |J_m|\le\rho\right\},\qquad
 \Hf(E)=\lim_{\rho\downarrow0}\mathcal H^f_\rho(E).
\]
\Bi{On the line this agrees with charging each covering set by its diameter. The content $\mathcal H^f_\infty$ omits the length restriction. For $f(l)=l^u$ write $\mathcal H^u$, and set $\dH E=\inf\{u>0:\mathcal H^u(E)=0\}$. Unless otherwise specified we assume}%
{在实线上，这等价于按每个覆盖集的直径计费。去掉长度限制得到豪斯多夫内容 $\mathcal H^f_\infty$。当 $f(l)=l^u$ 时记作 $\mathcal H^u$，并令 $\dH E=\inf\{u>0:\mathcal H^u(E)=0\}$。无另行说明时，假定}
\begin{equation}\label{e:gauge}
 \frac{f(l)}{l}\ge\frac{f(L)}{L}
 \quad (0<l\le L\le l_0),\qquad
 \lim_{l\downarrow0}\frac{f(l)}l=\infty
\end{equation}
\Bi{for some $l_0>0$. In particular $f(2l)\le2f(l)$ for sufficiently small $l$.}%
{对某个 $l_0>0$ 成立。特别地，$l$ 充分小时 $f(2l)\le2f(l)$。}

\begin{thm}\label{t:main}
\Bi{Let $2\le\tau<\infty$, and let $\varphi$ denote Euler's totient. Consider the two tests}%
{设 $2\le\tau<\infty$，$\varphi$ 为欧拉函数。考虑两个条件}
\begin{align}
 \sum_{\substack{q\ge1\\ r_i(q)\ge q^{-\tau-\eps}}}
       \varphi(q) f(r_i(q))&=\infty
       &&(i\in I,\ \eps>0), \label{e:test1}\\
 \sum_{q\ge1} q f(q^{-t})&=\infty
       &&(2<t<\tau). \label{e:test2}
\end{align}
\Bi{For every nonempty open interval $U$, $\Hf(\Eset_\tau\cap U)$ is infinite if both tests hold for all indicated parameters, and zero otherwise. The second test is vacuous at $\tau=2$.}%
{对每个非空开区间 $U$，若以上两式对标明的所有参数都成立，则 $\Hf(\Eset_\tau\cap U)$ 为无穷，否则为零。当 $\tau=2$ 时，无须检验第二式。}

\Bi{The same conclusion holds at $\tau=\infty$ if \eqref{e:test1} uses all denominators for each $i$ and \eqref{e:test2} runs over every finite $t>2$. This last case also follows from existing large intersection results.}%
{当 $\tau=\infty$ 时，若在 \eqref{e:test1} 中对每个 $i$ 取全部分母，并在 \eqref{e:test2} 中遍取有限的 $t>2$，则结论仍成立。这一情形也可直接由已有的大交集理论推出。}
\end{thm}

\Bi{The radii may vary arbitrarily with the denominator and need not tend to zero. The positive supports can be disjoint. In \eqref{e:test1} it suffices to take any sequence of positive $\eps$ decreasing to zero. The ordinary exponent caps the quality of all sufficiently late hits but need not rule out errors slightly smaller than $q^{-\tau}$. The examples in Section~\ref{s:examples} distinguish these two effects.}%
{函数 $r_i$ 没有单调性、支集或衰减要求。它们可以分别只在互不相交的分母集上为正。在 \eqref{e:test1} 中，只需令 $\eps$ 取一列任意递减到零的正数。通常指数限制了所有充分大的分母上所能达到的逼近精度，却未必排除略小于 $q^{-\tau}$ 的误差。第~\ref{s:examples} 节的例子区分这两种情形。}

\subsection{\Bi{Relation to previous work}{与已有工作的关系}}

\Bi{For power laws with restricted denominators, see the theorem of Borosh and Fraenkel in the form recalled by Fischler \cite[Theorem 4]{Fis}. That statement allows arbitrary numerators. The Duffin--Schaeffer theorem of Koukoulopoulos and Maynard \cite[Theorem 1]{KM} gives the Lebesgue measure criterion with reduced numerators. The mass transference principle of Beresnevich and Velani \cite[Theorem 2]{BV} then gives the Hausdorff measure criterion for a single $\Wlim(r)$ without a prescribed exponent. Our use of several successive batches of intervals builds on their proof.}%
{对于受限分母的幂次逼近，可参见 Fischler \cite[Theorem 4]{Fis} 转述的 Borosh 与 Fraenkel 定理，其中分子任取。Koukoulopoulos 与 Maynard 证明的 Duffin--Schaeffer 定理 \cite[Theorem 1]{KM} 给出了既约分子情形的勒贝格测度判据。Beresnevich 与 Velani 的质量转移原理 \cite[Theorem 2]{BV} 给出未指定指数时单个 $\Wlim(r)$ 的豪斯多夫测度判据。我们逐批选取区间的做法沿用了他们证明中的构造。}

\Bi{Durand \cite[Theorems 1--2]{Dur} relates ubiquity to classes stable under countable intersection. The content criterion of He \cite[Definition 2.3 and Theorems 2.4--2.5]{He} retains the same gauge under countable intersections. We give the deduction for infinite exponent in Section~\ref{s:he}. Barral and Seuret \cite[Theorem 1.2]{BS} study exact local exponents for systems with covering and additional regularity hypotheses. Beresnevich, Dickinson and Velani \cite[Section 12.8]{BDV} discuss sets of exact order obtained by taking differences of limsup sets. Tan, Tian, Wang and Wu \cite[Theorem 1.1]{TTWW} treat exactness under multiplicative changes of radius for well-distributed systems. For an example of finer gauge laws within a given exponent level, see Dan \cite[Theorem 7.5]{Dan} on generalized Flint Hills series. Numbered citations to papers with a listed arXiv version refer to that version.}%
{Durand \cite[Theorems 1--2]{Dur} 将普遍覆盖性质与对可数交封闭的集合类联系起来。He 的豪斯多夫内容判据 \cite[Definition 2.3 and Theorems 2.4--2.5]{He} 在可数交下保留同一个量规。第~\ref{s:he} 节将据此推出无穷指数情形。Barral 与 Seuret \cite[Theorem 1.2]{BS} 研究了满足覆盖性及附加正则条件的系统中的精确局部指数。Beresnevich、Dickinson 与 Velani \cite[Section 12.8]{BDV} 讨论了通过上极限集之差得到的精确阶集合。Tan、Tian、Wang 与 Wu \cite[Theorem 1.1]{TTWW} 在具有分布条件的系统中研究将半径乘以常数后的精确逼近。关于给定指数集上更细的量规判据，可参见 Dan 对广义 Flint Hills 级数的研究 \cite[Theorem 7.5]{Dan}。下文凡列有 arXiv 版本的文献，定理等编号均以所列版本为准。}

\Bi{For finite $\tau$ the difficulty is to prevent all sufficiently accurate ordinary approximations while keeping the required hits for each family. A better ordinary approximation may have a denominator absent from every prescribed support. We tie the range of denominators checked at each step to the actual length of each chosen interval. A determinant count then bounds the cost of removing unwanted approximations even when the next generation uses very few denominators.}%
{在有限 $\tau$ 情形，困难在于既要排除所有过强的通常逼近，又要保留每一族所需的命中。一次更精确的通常逼近所用的分母，可能不属于任何指定支集。我们根据每个选中区间的实际长度，确定这一步要检查的分母范围。即使下一代可用的分母很少，仍能通过行列式计数控制排除过强逼近所损失的覆盖量。}
%
\section{\Bi{Preparing a full measure cover at each stage}{逐代准备满测度覆盖}}\label{s:prepare}

\say{Necessity.}{必要性。}%
\Bi{If $\mu(x)=\tau<\infty$ and $\eps>0$, then $|x-p/q|<q^{-\tau-\eps}$ is possible for only finitely many reduced fractions. Thus only the denominators retained in \eqref{e:test1} can matter for infinitely many hits of family $i$. At $\tau=\infty$ we retain all denominators. If the relevant series converges, its radii tend to zero on this set of denominators. A fixed unit interval then requires at most $O(\varphi(q))$ balls at each large $q$, by periodicity of the reduced residue classes. Their total $f$-cost over a tail tends to zero since $f(2r)\le2f(r)$ for small $r$. Similarly $\mu(x)=\tau$ implies $x\in\Wlim_t$ whenever $2<t<\tau$. Convergence in \eqref{e:test2} forces $\Hf(\Wlim_t)=0$ by the same cover with $O(q)$ balls. Taking countably many unit intervals proves both zero assertions.}%
{若 $\mu(x)=\tau<\infty$ 且 $\eps>0$，则只有有限个既约分数能满足 $|x-p/q|<q^{-\tau-\eps}$。所以第 $i$ 族的无穷多次命中只能靠 \eqref{e:test1} 保留的分母实现。当 $\tau=\infty$ 时保留全部分母。若相应级数收敛，半径沿这些分母趋于零。由既约剩余类的周期性，在任一固定单位区间内，每个大分母 $q$ 至多需要 $O(\varphi(q))$ 个球。小半径时 $f(2r)\le2f(r)$，故尾部的总费用趋于零。同样，$\mu(x)=\tau$ 蕴含对每个 $2<t<\tau$ 都有 $x\in\Wlim_t$。若 \eqref{e:test2} 收敛，每个分母使用 $O(q)$ 个球即得 $\Hf(\Wlim_t)=0$。对可数个单位区间取并便证得两个零测结论。}

\subsection{\Bi{A sequence of approximation conditions}{安排各代逼近条件}}

\Bi{Assume both divergence tests from now on. To prove the lower bound in $U$, we may work in a closed interval $I_0\subset(0,1)$ of positive length at most $l_0$, translating a subinterval of $U$ and the set $F$ by the same integer. Add all rational singletons to the list of closed null sets and let $F_j$ be the union of the first $j$ sets in that list.}%
{以下假定两项发散条件均成立。为证明 $U$ 内的下界，取其一个子区间，必要时与 $F$ 一起平移同一个整数，从而在正长度不超过 $l_0$ 的闭区间 $I_0\subset(0,1)$ 内工作。把全部有理数的单点集加入零测闭集的序列，记 $F_j$ 为前 $j$ 个集合的并。}

\Bi{Index the stages by integers $j\ge j_0$, where $j_0$ can be taken arbitrarily large. Schedule each $i$ infinitely often, for instance by listing successively longer initial segments of an enumeration. For an empty family, insert $r(q)=1$ for all $q$. This is harmless since at each large prime denominator there is a reduced fraction within $2/q$ of any real number. If $\tau>2$, interleave infinitely many stages for ordinary approximation. At a stage suppress $j$ from the notation for the chosen radius $R$ and set of denominators $A$.}%
{用整数 $j\ge j_0$ 标记各代，起始代号 $j_0$ 可任取充分大。给指标集排序，反复列出越来越长的初段，使每个 $i$ 都出现无穷多次。若指标集为空，补入恒等于 1 的半径函数。这样做不增加限制，因为对每个大素数分母 $q$，任一实数附近距离小于 $2/q$ 处都有既约分数。当 $\tau>2$ 时，穿插无穷多代通常有理逼近。在每一代内，半径 $R$ 和分母集 $A$ 的记号略去代号 $j$。}

\Bi{At a stage for $i$, take $R=r_i$ and set}%
{若本代处理指标 $i$，取 $R=r_i$，并令}
\[
 A=\begin{cases}
 \{q:R(q)\ge q^{-\tau-j^{-3}}\},&\tau<\infty,\\
 \{q:R(q)>0\},&\tau=\infty.
 \end{cases}
\]
\Bi{At an ordinary stage let $A=\N$ and $R(q)=q^{-t_j}$, with $t_j=\tau-1/j>2$ for finite $\tau$ and $t_j=j>2$ for $\tau=\infty$. At every stage we have}%
{若本代处理通常逼近，取 $A=\N$，$R(q)=q^{-t_j}$。在 $\tau$ 有限时令 $t_j=\tau-1/j>2$，在 $\tau=\infty$ 时令 $t_j=j>2$。每一代均有}
\begin{equation}\label{e:stage}
             \sum_{q\in A}\varphi(q) f(R(q))=\infty .
\end{equation}
\Bi{For ordinary stages this change of weight in \eqref{e:test2} uses monotonicity of $f(q^{-t_j})$. Indeed, with $\mob$ the Möbius function, summing $\varphi(q)=q\sum_{d\mid q}\mob(d)/d$ gives}%
{对通常逼近代，将 \eqref{e:test2} 的权换成欧拉函数用到了 $f(q^{-t_j})$ 的单调性。记 $\mob$ 为莫比乌斯函数，将 $\varphi(q)=q\sum_{d\mid q}\mob(d)/d$ 求和得到}
\[
 \sum_{q\le X}\varphi(q)
  =\frac{X^2}{2\zeta(2)}+O(X\log(2X)).
\]
\Bi{Hence the sum with weight $\varphi(q)$ over $[Q,2Q)$ dominates a constant times the sum with weight $q$ over $[2Q,4Q)$ for each large dyadic $Q$. This comparison is used only for ordinary stages.}%
{因此，对每个充分大的二幂 $Q$，区间 $[Q,2Q)$ 上以 $\varphi(q)$ 为权的和，至少是区间 $[2Q,4Q)$ 上以 $q$ 为权的和的一个固定正倍数。只在通常逼近代使用这一比较。}

\subsection{\Bi{Choosing the two lengths}{选取原长与放大长}}

\Bi{We use the Duffin--Schaeffer theorem \cite[Theorem 1]{KM} in the following form. If $a_q\ge0$ and $\sum_q\varphi(q)a_q=\infty$, then $\Wlim(a)$ has full Lebesgue measure. The theorem uses $\psi(q)/q$ for the radius, so put $\psi(q)=qa_q$ on the positive support. A strictly positive version suffices by assigning $\psi(q)=q^{-3}$ elsewhere. The extra intervals have summable lengths in $(0,1)$, and the endpoints of all intervals form a countable set. These observations justify both zero radii and strict inequalities.}%
{我们以下述形式使用 Duffin--Schaeffer 定理 \cite[Theorem 1]{KM}。若 $a_q\ge0$ 且 $\sum_q\varphi(q)a_q=\infty$，则 $\Wlim(a)$ 为勒贝格满测集。原定理的半径为 $\psi(q)/q$，故当 $a_q>0$ 时取 $\psi(q)=qa_q$。即使定理只对严格正的函数表述，也可在其余分母上令 $\psi(q)=q^{-3}$。额外区间在 $(0,1)$ 中的总长度有限，全部区间的端点又构成可数集。因此可以使用零半径与严格不等式。}

\begin{lem}\label{l:lengths}
\Bi{At any fixed stage there is a subset $B\subset A$ with lengths $L_q,s_q$ for $q\in B$ such that}%
{任一固定代都有子集 $B\subset A$，并可为 $q\in B$ 指定长度 $L_q,s_q$，满足}
\begin{align}
 0<L_q\le R(q),\qquad s_q&\le f(L_q),\qquad
  L_q<s_q\le q^{-1/2},\qquad s_q/L_q\longrightarrow\infty,
      \label{e:lengths}\\
 \sum_{q\in B}\varphi(q)s_q&=\infty,\qquad
 \sum_{q\in B}q^{1-c}s_q<\infty\quad(c>0). \label{e:sums}
\end{align}
\Bi{For finite $\tau$ we can also impose $L_q\ge q^{-\tau-j^{-3}}$. The closed intervals of length $s_q$ centred at $p/q$ with $0<p<q$ and $(p,q)=1$ cover almost every point of $(0,1)$ infinitely often.}%
{若 $\tau$ 有限，还可要求 $L_q\ge q^{-\tau-j^{-3}}$。以 $p/q$ 为中心、长度为 $s_q$ 的闭区间在 $0<p<q$、$(p,q)=1$ 的范围内，能无穷多次覆盖 $(0,1)$ 中几乎每个点。}
\end{lem}

\begin{prf}
\Bi{First put $s_q=\min\{f(R(q)),1/\varphi(q)\}$ for $q\in A$. Capping each summand of \eqref{e:stage} at one preserves divergence. Within every block $2^h\le q<2^{h+1}$ keep the terms $\varphi(q)s_q$ in increasing order of $q$ until the first partial sum at least one. Keep the entire block if no such sum occurs. The resulting set $B$ satisfies}%
{先对 $q\in A$ 取 $s_q=\min\{f(R(q)),1/\varphi(q)\}$。将 \eqref{e:stage} 的每个加数截到至多 1 仍保持发散。在每一段 $2^h\le q<2^{h+1}$ 内，按分母递增的顺序保留 $\varphi(q)s_q$，直至部分和首次达到或超过 1。若始终未达到 1，则整段保留。所得集合 $B$ 满足}
\[
 \sum_{\substack{q\in B\\2^h\le q<2^{h+1}}}\varphi(q)s_q\le2,\qquad
 \sum_{q\in B}\varphi(q)s_q=\infty .
\]
\Bi{Indeed, either infinitely many blocks contribute at least one, or all sufficiently late blocks are kept intact. For every $\eta>0$ we have $\varphi(q)\gg_\eta q^{1-\eta}$ since $1-1/p\ge p^{-\eta}$ for all sufficiently large primes $p$. The finitely many smaller primes affect only the implied constant. Taking $\eta=c/2$ and summing $O_c(2^{-hc/2})$ over the blocks proves the second assertion of \eqref{e:sums}.}%
{事实上，或者无穷多段各贡献至少 1，或者从某段开始全部保留。对每个 $\eta>0$，都有 $\varphi(q)\gg_\eta q^{1-\eta}$，因为充分大的素数 $p$ 满足 $1-1/p\ge p^{-\eta}$，小素数仅影响一个固定常数。取 $\eta=c/2$，逐段求和 $O_c(2^{-hc/2})$，即得 \eqref{e:sums} 的第二式。}

\Bi{Let $u_q$ be the least $u\ge0$ with $f(u)=s_q$. Continuity gives $0<u_q\le R(q)$ even if $f$ has flat intervals. Also $u_q\to0$ since $s_q\le1/\varphi(q)\to0$. Set}%
{令 $u_q$ 为满足 $f(u)=s_q$ 的最小非负实数 $u$。由连续性，即使 $f$ 有常值区间，也有 $0<u_q\le R(q)$。又因 $s_q\le1/\varphi(q)\to0$，故 $u_q\to0$。取}
\[
 L_q=\begin{cases}
   \max\{u_q,q^{-\tau-j^{-3}}\},&\tau<\infty,\\
   u_q,&\tau=\infty .
 \end{cases}
\]
\Bi{In the finite case the lower cutoff is at most $R(q)$ at either kind of stage. We always have $s_q\le f(L_q)$. When $L_q=u_q$, condition \eqref{e:gauge} gives $s_q/L_q\to\infty$. Otherwise either $s_q=f(R(q))\ge f(L_q)$ or $s_q/L_q=q^{\tau+j^{-3}}/\varphi(q)$. Both alternatives give the same limit. Deleting finitely many terms gives all of \eqref{e:lengths}. Finally apply Duffin--Schaeffer with radii $s_q/2$ on $B$ and zero elsewhere. Since $s_q\to0$, almost every interior point is covered infinitely often with centres in $(0,1)$.}%
{在有限指数的两类代中，长度下限都不超过 $R(q)$。始终有 $s_q\le f(L_q)$。若 $L_q=u_q$，则由 \eqref{e:gauge} 得 $s_q/L_q\to\infty$。否则，或有 $s_q=f(R(q))\ge f(L_q)$，或有 $s_q/L_q=q^{\tau+j^{-3}}/\varphi(q)$，两种情形都给出相同的极限。删去有限多项即得 \eqref{e:lengths}。最后在 $B$ 上取半径 $s_q/2$，其余分母上取零，应用 Duffin--Schaeffer 定理。由于 $s_q\to0$，几乎每个内点都被中心在 $(0,1)$ 内的区间无穷多次覆盖。}
\end{prf}

\Bi{Write $I(p,q)$ and $I^+(p,q)$ for the concentric closed intervals of lengths $L_q$ and $s_q$. All their centres are reduced. Every $x\in I(p,q)$ satisfies $|x-p/q|\le L_q/2<R(q)$. In all subsequent choices we may impose any finite lower bound on $q$ without changing the full measure conclusion for $I^+$.}%
{将长度分别为 $L_q$ 与 $s_q$ 的同心闭区间记作 $I(p,q)$ 和 $I^+(p,q)$，中心都用既约分数表示。每个 $x\in I(p,q)$ 都满足 $|x-p/q|\le L_q/2<R(q)$。以后每次选择都可对 $q$ 追加任意有限下限，不影响 $I^+$ 的满测度结论。}
%
\section{\Bi{Excluding better approximations}{排除过强的逼近}}\label{s:screen}

\Bi{Throughout this section $2\le\tau<\infty$. Even at fixed $j$ the selected lengths need not be comparable. Define}%
{本节设 $2\le\tau<\infty$。即使在同一代 $j$，各个选中区间的长度也未必相近。定义}
\begin{equation}\label{e:scale}
 m_j=\tau+\frac1j,\qquad
 D_q=-\frac{\log L_q}{\log q},\qquad
 \theta_q=\frac{D_q}{\tau},\qquad
 Y_q=q^{\theta_q-j^{-2}} .
\end{equation}
\Bi{The symbols $D_q,\theta_q,Y_q$ refer to stage $j$. By Lemma~\ref{l:lengths}, after increasing $j_0$ in terms of $\tau$ and taking $q$ sufficiently large at each stage,}%
{这里的 $D_q,\theta_q,Y_q$ 均指第 $j$ 代。由引理~\ref{l:lengths}，只要根据 $\tau$ 增大 $j_0$，再在各代取充分大的 $q$，就有}
\begin{equation}\label{e:threshold}
 \frac12\le D_q\le\tau+j^{-3},\qquad
 \frac1{2\tau}\le\theta_q\le1+\frac1{\tau j^3},\qquad
 q^{1/(3\tau)}\le Y_q<q .
\end{equation}
\Bi{We also have}%
{此外还有}
\begin{equation}\label{e:gap}
     m_{j+1}(\theta_q-j^{-2})\ge D_q+\frac{\theta_q}{2(j+1)} .
\end{equation}
\Bi{Indeed, subtracting $D_q$ from the left gives $\theta_q/(j+1)-m_{j+1}/j^2$. It suffices that $(\tau+1)/j^2\le1/(4\tau(j+1))$. The strict upper bound $Y_q<q$ prevents a zero determinant at this stage. Inequality \eqref{e:gap} keeps the cost of starting at $Y_q$ small at the next stage.}%
{从左边减去 $D_q$ 后，得到 $\theta_q/(j+1)-m_{j+1}/j^2$，故只需 $(\tau+1)/j^2\le1/(4\tau(j+1))$。严格上界 $Y_q<q$ 排除了本代行列式为零的可能。\eqref{e:gap} 则使得下一代从 $Y_q$ 开始检查时损失的覆盖量足够小。}

\begin{lem}\label{l:screen}
\Bi{Let $I$ be a chosen interval from stage $j-1$ of length $L'$ with denominator $q'$ and threshold $Y'$ as in \eqref{e:scale}. Assume $q'$ exceeds a bound depending only on $j$ and $\tau$. Among the candidates at stage $j$ with $q>q'$ and $Y_q>Y'$, retain a pair $(p,q)$ exactly when $I(p,q)$ misses all the intervals}%
{设 $I$ 为第 $j-1$ 代选出的原区间，长度为 $L'$，分母为 $q'$，按 \eqref{e:scale} 所定的阈值为 $Y'$。假定 $q'$ 超过仅依赖 $j,\tau$ 的某个下限。在第 $j$ 代满足 $q>q'$ 和 $Y_q>Y'$ 的候选中，只保留原区间 $I(p,q)$ 与下列区间全部不相交的 $(p,q)$，}
\begin{equation}\label{e:bad}
 \left(\frac ab-b^{-m_j},\frac ab+b^{-m_j}\right),
 \qquad a\in\Z,\quad b\in\N,\quad (a,b)=1,\quad Y'\le b<Y_q .
\end{equation}
\Bi{Within the middle half of $I$, the limsup of the retained $I^+(p,q)$ has length at least $L'/3$. We may require $I^+(p,q)\subset I$, $I^+(p,q)\cap F_j=\varnothing$, and $q$ above any further fixed bound.}%
{则在 $I$ 的中间一半内，保留的 $I^+(p,q)$ 的上极限集长度至少为 $L'/3$。还可要求 $I^+(p,q)\subset I$，$I^+(p,q)\cap F_j=\varnothing$，并对 $q$ 追加任意固定下限。}
\end{lem}

\begin{prf}
\Bi{Fix $j$. The unscreened cover from Lemma~\ref{l:lengths} has full measure even with the displayed lower bounds on $q$ and $Y_q$, by \eqref{e:threshold}. Split \eqref{e:bad} at $b=q^\delta$, where $\delta=1/(8(\tau+1))$.}%
{固定 $j$。由 \eqref{e:threshold}，即使对 $q$ 及 $Y_q$ 加入上述下限，引理~\ref{l:lengths} 中尚未筛选的覆盖仍有满测度。取 $\delta=1/(8(\tau+1))$，以 $b=q^\delta$ 为界将 \eqref{e:bad} 分成两部分。}

\say{Small denominators.}{小分母。}%
\Bi{If $b\le q^\delta$ and $I(p,q)$ meets the interval about $a/b$, all of $I^+(p,q)$ lies in the concentric interval of twice its radius. Indeed $b^{-m_j}\ge q^{-1/8}$, whereas $s_q+L_q\le2q^{-1/2}$. We may therefore delete once and for all the doubled intervals for every $b\ge Y'$ from the parent.}%
{当 $b\le q^\delta$ 时，若 $I(p,q)$ 与 $a/b$ 周围的坏区间相交，则整个 $I^+(p,q)$ 都落在该坏区间的同心二倍区间内。事实上，$b^{-m_j}\ge q^{-1/8}$，而 $s_q+L_q\le2q^{-1/2}$。因此可以从父区间中一次性删去所有 $b\ge Y'$ 对应的二倍坏区间。}

\Bi{For $Z\le b<2Z$ the relevant reduced fractions have mutual distance at least $1/(4Z^2)$ and are within $2Z^{-m_j}$ of $I$. There are $O(1+L'Z^2)$ of them since $m_j>2$. Summing for $Z=2^hY'$, $h\ge0$, bounds the length lost by}%
{在 $Z\le b<2Z$ 内，有关既约分数两两间距至少为 $1/(4Z^2)$，到 $I$ 的距离不超过 $2Z^{-m_j}$。因 $m_j>2$，这样的分数只有 $O(1+L'Z^2)$ 个。取 $Z=2^hY'$，对 $h\ge0$ 求和，损失的长度至多为}
\begin{equation}\label{e:small}
 O_\tau\big((Y')^{-m_j}+jL'(Y')^{2-m_j}\big).
\end{equation}
\Bi{The factor $j$ covers $(1-2^{2-m_j})^{-1}$ even at $\tau=2$. By \eqref{e:gap} at stage $j-1$, the first term divided by $L'$ is at most $(q')^{-1/(4\tau j)}$. By \eqref{e:threshold} the corresponding bound for the second term is $j(q')^{-1/(3\tau j)}$. Thus \eqref{e:small} costs less than $L'/20$ if the parent denominator was chosen sufficiently large.}%
{即使 $\tau=2$，因子 $j$ 也足以控制 $(1-2^{2-m_j})^{-1}$。由第 $j-1$ 代的 \eqref{e:gap}，括号中第一项除以 $L'$ 至多为 $(q')^{-1/(4\tau j)}$。由 \eqref{e:threshold}，第二项除以 $L'$ 至多为 $j(q')^{-1/(3\tau j)}$。故只要选父区间时已将分母取得充分大，\eqref{e:small} 的损失便小于 $L'/20$。}

\say{Larger denominators.}{较大分母。}%
\Bi{Let $q^\delta<b<Y_q$. If an intersection as in \eqref{e:bad} occurs, the two reduced fractions are distinct since $b<q$. Thus}%
{设 $q^\delta<b<Y_q$。若发生 \eqref{e:bad} 所要排除的相交，则因 $b<q$，两个既约分数互异。因此}
\[
    0<|pb-aq|\le qb(b^{-m_j}+L_q)=H_b .
\]
\Bi{For fixed $b,q$ put $g=\gcd(b,q)$. The signed determinant is a nonzero multiple of $g$, so there are at most $2\lfloor H_b/g\rfloor$ possible values. Each value determines at most $g$ residue classes for $p$ modulo $q$ through the congruence for $pb$. Since $0<p<q$, at most $2H_b$ numerators are lost at this $b$. In particular there is no additive error of one per denominator.}%
{固定 $b,q$，令 $g=\gcd(b,q)$。这个带符号的行列式只能取 $g$ 的非零倍数，至多有 $2\lfloor H_b/g\rfloor$ 个可能值。对每个值，由 $pb$ 模 $q$ 的同余式，$p$ 至多落在 $g$ 个剩余类中。因 $0<p<q$，这个 $b$ 所淘汰的分子至多有 $2H_b$ 个。特别地，无须为每个分母增加一个单位的误差。}

\Bi{Summing over $b$ gives the following bound on the number of discarded numerators for fixed $q$, with $c_j=\min(\delta/j,2/j^2)>0$,}%
{对 $b$ 求和，记 $c_j=\min(\delta/j,2/j^2)>0$，便得到固定 $q$ 时淘汰分子数的上界}
\begin{equation}\label{e:large}
 \begin{aligned}
  \sum_{q^\delta<b<Y_q} 2H_b
   &\ll_\tau q\big(jq^{-\delta/j}+L_qY_q^2\big)
    \ll_{\tau,j} q^{1-c_j},\\
  L_qY_q^2
   &=q^{-D_q(1-2/\tau)-2/j^2}\le q^{-2/j^2}.
 \end{aligned}
\end{equation}
\Bi{Here $\sum_{b>q^\delta}b^{1-m_j}\ll_\tau j q^{-\delta/j}$ by integration. By \eqref{e:sums} the corresponding enlarged intervals have finite total length over $q\in B$. Their limsup has measure zero. This argument takes the limit for one fixed stage and needs no uniform power saving in $j$.}%
{这里由积分比较得 $\sum_{b>q^\delta}b^{1-m_j}\ll_\tau j q^{-\delta/j}$。由 \eqref{e:sums}，对应放大区间的长度对 $q\in B$ 求和有限。因此它们的上极限集为零测集。此处固定一代取极限，幂次节省量无须对 $j$ 一致。}

\Bi{Outside the doubled intervals from the first part and the null limsup from the second part, almost every point of the middle half still has infinitely many admissible covers. The remaining length is at least $L'/2-L'/20>L'/3$. We may also omit $F_j$. Every remaining point is a positive distance from this closed set and from the complement of $I$. Thus all sufficiently small enlarged intervals containing the point meet the extra requirements.}%
{在第一部分的二倍区间和第二部分的零测上极限集之外，父区间中间一半的几乎每个点仍被无穷多个合格区间覆盖。余下长度至少为 $L'/2-L'/20>L'/3$。还可去掉 $F_j$。每个余点到该闭集以及 $I$ 的补集都有正距离，因此包含该点的充分小的放大区间自动满足附加要求。}
\end{prf}

\Bi{At the initial stage use $I_0$ with no lower threshold and no exclusions \eqref{e:bad}. When $\tau=\infty$, omit these exclusions at every stage. In both cases Lemma~\ref{l:lengths} and the closedness of $F_j$ give the same lower bound $L'/3$ with $L'$ the length of the parent.}%
{在起始代，从 $I_0$ 出发，不设前一阈值，也不作 \eqref{e:bad} 的排除。若 $\tau=\infty$，则每一代都省去这一排除步骤。这两种情形都可由引理~\ref{l:lengths} 及 $F_j$ 的闭性得到同样的覆盖下界 $L'/3$，其中 $L'$ 为父区间长度。}
%
\section{\Bi{A measure on the exact exponent set}{精确指数集上的测度}}\label{s:measure}

\subsection{\Bi{Selecting children in batches}{分批选取子区间}}

\Bi{Give the root $I_0$ mass one. For a parent $I$ of length $L'$ and mass $\nu(I)$ at the start of stage $j$, choose an integer}%
{赋予根区间 $I_0$ 单位质量。第 $j$ 代开始时，对长度为 $L'$、质量为 $\nu(I)$ 的父区间 $I$，取整数}
\begin{equation}\label{e:k}
           k\ge\max\{2,20j\nu(I)/L'\}.
\end{equation}
\Bi{Use the surviving pairs of Section~\ref{s:screen}. Require $q\ge 2^j$ and $q$ larger than the parent denominator whenever the parent is not the root. For finite $\tau$, also take $q$ large enough to serve as a parent denominator in Lemma~\ref{l:screen} at stage $j+1$. By \eqref{e:lengths} we can also require $s_q\ge1000k L_q$.}%
{使用第~\ref{s:screen} 节筛选后余下的分数对。要求 $q\ge2^j$。若父区间不是根区间，还要求 $q$ 严格大于父区间的分母。在 $\tau$ 有限时，还要求 $q$ 足够大，以便在第 $j+1$ 代用作引理~\ref{l:screen} 中的父分母。由 \eqref{e:lengths} 还可要求 $s_q\ge1000k L_q$。}

\Bi{Choose $k$ finite batches in order. Within a batch take pairwise disjoint enlarged intervals in $I$ of total length at least $L'/20$. At each subsequent batch choose enlarged intervals shorter than every original interval selected earlier at this parent. Also require them to miss the closed concentric triples of all those earlier original intervals.}%
{依次选取 $k$ 批，每批由有限个区间组成。同批的放大区间都在 $I$ 内，两两不交，总长至少为 $L'/20$。从第二批开始，每个放大区间都要短于这个父区间下此前各批的所有原区间，还须避开这些原区间的同心三倍闭区间。}

\Bi{To see that this is possible, each completed batch has total enlarged length at most $L'$. The earlier triples therefore have total length at most $3L'/1000$. These triples form a finite union of closed intervals. The limsup cover of length at least $L'/3$ in the middle half of $I$ still covers a set of length greater than $L'/4$ after this deletion, since each remaining point can be covered by arbitrarily short enlarged intervals missing the triples. Choose finitely many with union of length at least $L'/4$. Proceeding in decreasing order of length, retain an interval whenever it misses those retained so far. Each rejected interval lies in the concentric triple of a retained one, so the retained length is at least $L'/12$. This proves the required selection.}%
{下面验证选择可行。每个已完成批次的放大总长至多为 $L'$，所以先前各批原区间的三倍总长至多为 $3L'/1000$。这些三倍区间的并是有限个闭区间的并。父区间中间一半内至少有 $L'/3$ 的长度被无穷多次覆盖。删去上述闭集后，剩余的每个被无穷多次覆盖的点仍可用任意短且避开所有先前三倍区间的放大区间来覆盖。因此所余覆盖长度超过 $L'/4$。从中选取有限多个放大区间，使并集长度至少为 $L'/4$。按长度递减的顺序，保留与此前所留区间不相交的区间。每个未保留区间都包含在某个保留区间的同心三倍区间中，故保留的总长至少为 $L'/12$。这就说明了选择的可行性。}

\Bi{Take the original intervals as children $I_a$, of lengths $L_a$ and enlarged lengths $s_a$. Their concentric triples are pairwise disjoint both within and across batches. Distribute the mass in proportion to enlarged length, so that}%
{将各原区间作为子区间 $I_a$，原长记为 $L_a$，放大长记为 $s_a$。同批及跨批的原区间的同心三倍区间全都两两不交。按照放大长度的比例分配质量，得到}
\begin{equation}\label{e:mass}
  \nu(I_a)=\nu(I)\frac{s_a}{\sum_b s_b}
   \le\frac{20\nu(I)s_a}{kL'}\le \frac{f(L_a)}j .
\end{equation}
\Bi{Each generation is finite. Its maximum interval length tends to zero since $L_q<q^{-1/2}\le2^{-j/2}$. The nested intersections along paths are singletons. The consistent cylinder probabilities define a probability on infinite paths, whose image under this intersection map is a probability $\nu$ carried by the compact limit set $K$. Equivalently one can take a weak limit of the distributions placing each generation's masses at its centres. Positive gaps within every fixed generation preserve the cylinder masses. Bound \eqref{e:mass} rules out atoms.}%
{每一代都只有有限多个区间。由 $L_q<q^{-1/2}\le2^{-j/2}$，每代最长区间的长度趋于零。每条路径上的嵌套交为单点。相容的柱集概率给出无限路径上的概率测度，经取交点的映射得到集中在紧极限集 $K$ 上的概率测度 $\nu$。也可在每一代把各区间的质量放在其中心，再取弱收敛子列的极限。每个固定代的区间之间都有正间隔，故柱集质量保持不变。由 \eqref{e:mass} 可知 $\nu$ 没有原子。}

\subsection{\Bi{The exponent along every path}{每条路径的指数}}

\Bi{All points of $K$ avoid $F$ and the rationals. Each family appears infinitely often with increasing denominators, so that $K\subset\bigcap_i\Wlim(r_i)$. For $\tau>2$ the ordinary stages give $\mu(x)\ge\tau$, including when $t_j\to\infty$. For $\tau=2$ the same inequality follows from irrationality.}%
{$K$ 中的点都避开 $F$ 和有理数。每一族在无穷多代中出现，且所用分母严格递增，故 $K\subset\bigcap_i\Wlim(r_i)$。当 $\tau>2$ 时，通常逼近代给出 $\mu(x)\ge\tau$，其中包括 $t_j\to\infty$ 的情形。当 $\tau=2$ 时，由无理性即得同一不等式。}

\Bi{For finite $\tau$, let $Y_j$ denote the threshold on the path at stage $j$. The ranges $[Y_{j-1},Y_j)$ of \eqref{e:bad} join without gaps. They exhaust a tail since the thresholds increase strictly and $Y_j\ge 2^{j/(3\tau)}$. For any $\eps>0$, all sufficiently late stages have $m_j<\tau+\eps$. Thus for every sufficiently large $b$ and every reduced $a/b$ the limit point satisfies $|x-a/b|\ge b^{-\tau-\eps}$. A denominator larger than the threshold at the stage where it was used as a centre is checked at a later stage. This proves $\mu(x)\le\tau$ and hence $K\subset\Eset_\tau$.}%
{在有限 $\tau$ 情形，记路径上第 $j$ 代的阈值为 $Y_j$。\eqref{e:bad} 的各段 $[Y_{j-1},Y_j)$ 首尾相接。因 $Y_j$ 严格递增且 $Y_j\ge 2^{j/(3\tau)}$，这些区间覆盖一个完整的尾部。对于任意 $\eps>0$，充分大的代号都满足 $m_j<\tau+\eps$。于是对每个充分大的 $b$ 和每个既约分数 $a/b$，极限点都满足 $|x-a/b|\ge b^{-\tau-\eps}$。某个分母被用作中心的那一代中，即使它超过了当代阈值，以后的某一代也会检查到它。因此 $\mu(x)\le\tau$，从而 $K\subset\Eset_\tau$。}

\subsection{\Bi{Intervals of arbitrary length}{任意长度的测试区间}}

\Bi{We prove that $\nu(J)=o(f(l))$ uniformly over intervals $J$ of length $l\downarrow0$. If $J\cap K$ contains at most one point, this is immediate. Otherwise choose the deepest common ancestor $I$ of the points of $J\cap K$. Say $I$ has length $L'$ and its children are at stage $j$. The positive gaps in every finite generation imply $j\to\infty$ uniformly as $l\downarrow0$. In particular $I$ is eventually below the root. When $l\ge L'$ we have $\nu(J)\le\nu(I)\le f(l)/(j-1)$ by \eqref{e:mass}.}%
{我们证明，当区间 $J$ 的长度 $l\downarrow0$ 时，一致地有 $\nu(J)=o(f(l))$。若 $J\cap K$ 至多含一个点，结论显然。否则取 $J\cap K$ 中所有点的最深共同祖先 $I$，记其长度为 $L'$，其子区间属于第 $j$ 代。每个固定代都有正间隔，因此当 $l\downarrow0$ 时一致地有 $j\to\infty$。特别地，充分小时 $I$ 已在根区间以下。当 $l\ge L'$ 时，由 \eqref{e:mass} 有 $\nu(J)\le\nu(I)\le f(l)/(j-1)$。}

\Bi{Now let $l<L'$. The interval $J$ meets at least two children. Since their triples are disjoint, the gap between any two children is at least the sum of their lengths. Hence every child meeting $J$ has $L_a\le l$ and centre in the concentric double of $J$. In the first batch meeting $J$ the corresponding enlarged intervals have $s_a\le f(L_a)\le f(l)$. Their disjointness gives a total length at most $2l+f(l)$. Every subsequent batch consists of enlarged intervals shorter than an earlier child meeting $J$, and hence contributes at most $3l$. Consequently}%
{现设 $l<L'$。区间 $J$ 至少与两个子区间相交。由于各自的同心三倍区间互不相交，任意两个子区间的间距至少为它们的长度之和。因此与 $J$ 相交的每个子区间都满足 $L_a\le l$，且中心在 $J$ 的同心二倍区间内。对首次有子区间与 $J$ 相交的那一批，相应的放大区间满足 $s_a\le f(L_a)\le f(l)$。同批不交，故放大总长至多为 $2l+f(l)$。在以后的每一批中，放大区间都短于先前某个与 $J$ 相交的子区间，因此每批至多贡献 $3l$。于是}
\begin{equation}\label{e:local}
 \nu(J)\ll\frac{\nu(I)}{kL'}\big(f(l)+kl\big)
 \ll\frac{f(l)}j+\frac{l f(L')}{(j-1)L'}
 \ll\frac{f(l)}j .
\end{equation}
\Bi{The estimates use \eqref{e:mass}, \eqref{e:k} and the ratio inequality in \eqref{e:gauge}. This proves the uniform little-oh estimate. Any cover of $K$ can be replaced by its interval hulls without increasing diameters. For every $M>0$, any sufficiently fine cover therefore has total $f$-cost at least $M\nu(K)=M$. This proves Theorem~\ref{t:main}.}%
{这里依次用到 \eqref{e:mass}、\eqref{e:k} 和 \eqref{e:gauge} 的比值不等式，故所需的小量估计一致成立。将 $K$ 的任意覆盖中的各集合换成其区间凸包，并不增加直径。因此对任意 $M>0$，充分细的覆盖总费用至少为 $M\nu(K)=M$。定理~\ref{t:main} 得证。}

\subsection{\Bi{The infinite exponent case from large intersections}{由大交集理论推出无穷指数情形}}\label{s:he}

\Bi{To identify the role of the upper constraint, here is a separate deduction for $\tau=\infty$ from He \cite[Theorems 2.4--2.5]{He}. Take a closed interval $X\subset(0,1)$ of length $a\le l_0$, $a>0$. Extend $f$ constantly beyond $a$ for this argument and put $g(r)=\min(r,a)$. Then $g$ is doubling, $\mathcal H^g$ is length on $X$, and a ball of radius $r$ in $X$ has length comparable to $g(r)$ at every scale. The ratio $f/g$ is nonincreasing with limit infinity at zero.}%
{为了说明指数上限在证明中的作用，下面另用 He 的结果 \cite[Theorems 2.4--2.5]{He} 推出 $\tau=\infty$ 的情形。取长度为 $a$ 的闭区间 $X\subset(0,1)$，其中 $0<a\le l_0$。在这段论证中将 $f$ 在 $a$ 以后作常数延拓，令 $g(r)=\min(r,a)$。则 $g$ 满足倍增条件，$\mathcal H^g$ 在 $X$ 上为长度，$X$ 中半径为 $r$ 的球在每个尺度上都有与 $g(r)$ 同阶的长度。比值 $f/g$ 非增，在零点的极限为无穷。}

\Bi{For any one family use the intervals in Lemma~\ref{l:lengths}, or just its construction with $L_q=u_q$. Pass to interiors and keep only enlarged intervals contained in $X$. Almost every point of $X$ is still covered infinitely often. The Hausdorff $f$-content of an open interval of length $L_q$ is at least $f(L_q)$. Indeed, a covering set of diameter at least $L_q$ suffices for the bound, and otherwise \eqref{e:gauge} applies to each diameter and their sum is at least $L_q$. Since $f(L_q)\ge s_q$, He's Theorem 2.5 places the limsup of the original open intervals in the class $\mathcal G^f(X)$ of \cite[Definition 2.3]{He}.}%
{对任一族，使用引理~\ref{l:lengths} 的区间，或只用其中 $L_q=u_q$ 的构造。取区间内部，只保留放大区间含于 $X$ 的项，仍可无穷多次覆盖 $X$ 中几乎每个点。长度为 $L_q$ 的开区间的豪斯多夫 $f$ 内容至少为 $f(L_q)$。事实上，若有一个覆盖集的直径至少为 $L_q$，则已得到所需下界。否则对每个直径应用 \eqref{e:gauge}，再用直径总和至少为 $L_q$ 即可。由 $f(L_q)\ge s_q$ 以及 He 的定理 2.5，原开区间的上极限集属于该文定义 2.3 的 $\mathcal G^f(X)$ 类。}

\Bi{Use the same argument for every integer ordinary exponent $t\ge3$, by \eqref{e:test2} and the dyadic comparison. Complements in $X$ of closed null sets belong to the same class. In each relative ball of length $L$ they have full length and hence content at least $f(L)$ by the same covering argument. The content of the ball itself is at most $f(L)$. He's Theorem 2.4 now gives full $\Hf$ measure in $X$ for the countable intersection, which is contained in $\Eset_\infty$ after excluding the rationals. This measure is infinite by \eqref{e:gauge}. For finite $\tau$, the higher ordinary exponents to be excluded contain a dense $G_\delta$ set, namely the intersection of the $\Wlim_t$ for integers $t\ge3$. Each tail of the defining union is dense because the reduced centres with prime denominators form arbitrarily fine grids. By Baire's theorem no countable union of closed null sets contains this intersection.}%
{对通常逼近指数的每个整数 $t\ge3$，由 \eqref{e:test2} 和二幂分段比较可作同样处理。零测闭集在 $X$ 中的补集也属于这个类。它们在长度为 $L$ 的每个相对球内具有满长度，故由相同的覆盖论证，其内容至少为 $f(L)$，而该球自身的内容至多为 $f(L)$。由 He 的定理 2.4，可数交在 $X$ 中具有满 $\Hf$ 测度。把有理数的单点集也列入排除条件后，所得交集包含在 $\Eset_\infty$ 中。由 \eqref{e:gauge}，此测度为无穷。当 $\tau$ 有限时，需要排除的更高通常指数集合包含一个稠密的 $G_\delta$ 集，即全部整数 $t\ge3$ 所对应的 $\Wlim_t$ 的交。其定义中的每个尾部并集都是稠密的，因为素数分母上的既约中心形成任意细的网格。由贝尔纲定理，可数个零测闭集的并无法包含这个交集。}
%
\section{\Bi{Dimension, variants and boundary examples}{维数、变形和边界例子}}\label{s:examples}

\subsection{\Bi{Dimension and nonemptiness}{维数与非空性}}

\begin{cor}\label{c:dimension}
\Bi{For $2\le\tau<\infty$ put}%
{设 $2\le\tau<\infty$，令}
\[
 d_{i,\eps}=\inf\left\{u>0:
    \sum_{\substack{q\ge1\\ r_i(q)\ge q^{-\tau-\eps}}}
        \varphi(q)r_i(q)^u<\infty\right\}.
\]
\Bi{Use $\inf\varnothing=\infty$ and $\dH\varnothing=0$. For each nonempty open interval $U$,}%
{约定 $\inf\varnothing=\infty$，$\dH\varnothing=0$。对每个非空开区间 $U$，有}
\begin{equation}\label{e:dimension}
 \dH(\Eset_\tau\cap U)=
       \min\left\{\frac2\tau,\inf_{i\in I,\ \eps>0}d_{i,\eps}\right\}.
\end{equation}
\Bi{The set is nonempty exactly when every set $\{q:r_i(q)\ge q^{-\tau-\eps}\}$ is infinite for $i\in I$, $\eps>0$. In that case the dimension is at least $1/\tau$.}%
{该交集非空的充要条件是，对每个 $i\in I$ 和每个 $\eps>0$，集合 $\{q:r_i(q)\ge q^{-\tau-\eps}\}$ 均为无限集。此时维数至少为 $1/\tau$。}
\end{cor}

\begin{prf}
\Bi{If a series defining $d_{i,\eps}$ converges at one positive power, the retained radii tend to zero and it converges at all larger powers. For $0<u<1$, the second test for $f(l)=l^u$ holds exactly when $u\le2/\tau$. Applying Theorem~\ref{t:main} on either side of the proposed dimension gives \eqref{e:dimension}, using the ambient bound one. If any required set of denominators is finite, the necessity argument gives emptiness. Conversely take $0<u<1/\tau$ and choose $\eta,\xi>0$ with $(\tau+\eta)u+\xi<1$. For any $i,\eps$ the infinite set given by $\min(\eta,\eps)$ contributes terms at least a constant times $q^{1-\xi-(\tau+\eta)u}$ to \eqref{e:test1}. Thus the dimension is at least $1/\tau$.}%
{若定义 $d_{i,\eps}$ 的级数对某个正幂次收敛，则保留的半径趋于零，所有更高幂次也都收敛。对 $0<u<1$，量规 $f(l)=l^u$ 满足第二项发散条件当且仅当 $u\le2/\tau$。在所求维数两侧使用定理~\ref{t:main}，并结合环境维数上界 1，便得 \eqref{e:dimension}。若某个规定的分母集有限，由必要性的证明即知交集为空。反之，取 $0<u<1/\tau$，选择 $\eta,\xi>0$ 使 $(\tau+\eta)u+\xi<1$。对任意 $i,\eps$，用 $\min(\eta,\eps)$ 确定的无穷多个分母，在 \eqref{e:test1} 中各项都至少为 $q^{1-\xi-(\tau+\eta)u}$ 的一个固定正倍数。因此维数至少为 $1/\tau$。}
\end{prf}

\Bi{For $\tau=\infty$ ordinary covers at arbitrarily large finite exponents give dimension zero. For gauges with $f(l)/l\to c\in(0,\infty)$ we instead have $\Hf=c\Leb^1$ on the line by comparing covering costs. If $\tau>2$, the set in \eqref{e:target} is Lebesgue null by an ordinary cover at any $2<t<\tau$. At $\tau=2$ it has full Lebesgue measure if $\sum_q\varphi(q)r_i(q)=\infty$ for every $i$, and zero measure otherwise. This follows from Duffin--Schaeffer, the convergence cover and $\mu(x)=2$ almost everywhere. In particular one cannot replace the limit in \eqref{e:gauge} by a positive finite constant in the zero--infinity conclusion.}%
{当 $\tau=\infty$ 时，在任意大的有限指数上作通常覆盖即得维数为零。若量规满足 $f(l)/l\to c\in(0,\infty)$，比较覆盖费用可知实线上 $\Hf=c\Leb^1$。当 $\tau>2$ 时，任取 $2<t<\tau$ 作通常覆盖，便知 \eqref{e:target} 中的集合为勒贝格零测集。当 $\tau=2$ 时，若对每个 $i$ 都有 $\sum_q\varphi(q)r_i(q)=\infty$，则该集合为勒贝格满测集，否则为零测集。这来自 Duffin--Schaeffer 定理、收敛情形的覆盖以及几乎处处成立的 $\mu(x)=2$。因此零或无穷的结论要求 \eqref{e:gauge} 中的极限，不能直接换成有限正数。}

\begin{cor}\label{c:powers}
\Bi{Fix $2\le\tau<\infty$. For each $i$ let $\Dset_i\subset\N$ be infinite, $0<s_i\le\tau$, $c_i>0$, and put $r_i(q)=c_i q^{-s_i}$ on $\Dset_i$, zero elsewhere. Set}%
{固定 $2\le\tau<\infty$。对各个 $i$，取无限集 $\Dset_i\subset\N$，$0<s_i\le\tau$，$c_i>0$。在 $\Dset_i$ 上令 $r_i(q)=c_i q^{-s_i}$，在其余分母上取零。记}
\[
  \lambda_i=\inf\left\{v\ge0:\sum_{q\in\Dset_i}q^{-v}<\infty\right\},
  \qquad d=\min\left\{\frac2\tau,\inf_i\frac{1+\lambda_i}{s_i}\right\}.
\]
\Bi{The dimension in \eqref{e:dimension} is $d$. If $d<1$, the $d$-dimensional measure in every nonempty open interval is infinite exactly when}%
{\eqref{e:dimension} 中的维数为 $d$。若 $d<1$，则每个非空开区间中的 $d$ 维测度为无穷的充要条件为}
\begin{equation}\label{e:critical}
     \sum_{q\in\Dset_i}\varphi(q)q^{-s_i d}=\infty
                \qquad(i\in I).
\end{equation}
\Bi{If any one of these series converges the measure is zero.}%
{只要其中一个级数收敛，测度即为零。}
\end{cor}

\begin{prf}
\Bi{Each positive slack retains the whole tail of $\Dset_i$. The bounds $q^{1-\eta}\ll_\eta\varphi(q)\le q$ for every $\eta>0$ locate the convergence threshold at $(1+\lambda_i)/s_i$. At the critical power use \eqref{e:test1} itself and $d\le2/\tau$.}%
{对每个正余量，$\Dset_i$ 的整个尾部都被保留。由对每个 $\eta>0$ 成立的 $q^{1-\eta}\ll_\eta\varphi(q)\le q$，可知收敛临界幂次为 $(1+\lambda_i)/s_i$。在临界幂次上直接使用 \eqref{e:test1} 及 $d\le2/\tau$ 即可。}
\end{prf}

\subsection{\Bi{Unreduced fractions}{允许非既约分数}}

\Bi{If all integer numerators are permitted, the test applies after replacing each $r$ by}%
{若允许全部整数分子，则将各个 $r$ 换成下式后，便可使用同一判据，}
\begin{equation}\label{e:catlin}
              r^*(d)=\sup_{m\ge1}\min\{r(md),1\}.
\end{equation}
\Bi{Here the witnesses for the original problem have infinitely many different denominators before reduction. This is the reduction underlying Catlin's conjecture, proved in \cite[Theorem 2]{KM}. For completeness we give the set identity on irrational points. Capping $r(q)$ at one preserves existence at a denominator with $r(q)>1$ by taking the nearest integer to $qx$. Reduce the resulting fractions. If their reduced denominators are unbounded, we obtain infinitely many hits of $r^*$. Otherwise only finitely many reduced fractions occur since all lie in $[x-1,x+1]$. Some fixed rational occurs infinitely often, so along those denominators the radii exceed a fixed positive distance from the irrational $x$. Replace each numerator on that subsequence by the nearest integer to $qx$, discarding a finite initial segment. These new fractions tend to $x$, so their reduced denominators tend to infinity. Conversely, a strict hit of $r^*(d)$ gives some multiple $md$ witnessing the original inequality, even if the supremum is not attained. Unbounded $d$ give unbounded multiples.}%
{这里原问题要求约分前的分母有无穷多个不同取值。此化约与 \cite[Theorem 2]{KM} 中得到证明的 Catlin 猜想相对应。为明确起见，下面验证无理点上的集合恒等式。若 $r(q)>1$，取离 $qx$ 最近的整数作分子，即知将半径截到 1 仍可命中。将所得分数约分。若既约分母无界，便得到 $r^*$ 的无穷多次命中。否则只会出现有限多个既约分数，因为它们与 $x$ 的距离都不超过 1。某个固定有理数必出现无穷多次，相应分母上的半径均大于该有理数到无理数 $x$ 的固定正距离。在这个子列上改取离 $qx$ 最近的整数作分子，舍去有限首段，仍可命中。新的分数趋于 $x$，故其既约分母趋于无穷。反过来，即使上确界未达到，每次对 $r^*(d)$ 的严格命中也都能找到一个满足原不等式的倍数 $md$。无界的 $d$ 给出无界的倍数。}

\subsection{\Bi{What the tests detect}{判据中的各项为何必要}}

\begin{exmp}\label{x:slack}
\Bi{Fix $2<\tau<\infty$. For any fixed $a>0$ take $r(q)=q^{-\tau-a}$ and $f(l)=l^{2/(\tau+a)}$. The sum in \eqref{e:test1} at $\eps=a$ and the untruncated sum both equal $\sum_q\varphi(q)/q^2=\infty$. Condition \eqref{e:test2} also holds, yet the required intersection is empty. In the other direction let $r(q)=q^{-\tau}/\log q$ for $q\ge3$, zero otherwise, and $f(l)=l^{2/\tau}$. A cutoff at $q^{-\tau}$ loses every term. Each positive slack retains a tail, and the contribution from $[2^h,2^{h+1})$ is $\gg h^{-2/\tau}$ by the totient sum. Both tests hold.}%
{固定 $2<\tau<\infty$。对任意固定的 $a>0$，取 $r(q)=q^{-\tau-a}$ 和 $f(l)=l^{2/(\tau+a)}$。\eqref{e:test1} 在 $\eps=a$ 时的级数与未截断的级数都等于 $\sum_q\varphi(q)/q^2=\infty$。\eqref{e:test2} 也成立，所求交集却为空。另一方面，对 $q\ge3$ 取 $r(q)=q^{-\tau}/\log q$，其余处为零，并令 $f(l)=l^{2/\tau}$。若以 $q^{-\tau}$ 为下限，则全部正项都丢失。任一正余量均保留整个尾部，而由欧拉函数的求和式，$[2^h,2^{h+1})$ 内的贡献为 $\gg h^{-2/\tau}$。故两个条件均成立。}
\end{exmp}

\begin{exmp}\label{x:ordinary}
\Bi{For $\tau>2$ finite, $r(q)=q^{-2}$ and $f(l)=l^u$ with $2/\tau<u<1$, the first test holds but the second fails for $t$ close to $\tau$. For the same radius take $f(l)=l^{2/\tau}/\log^2(1/l)$ near zero, with a continuous nondecreasing extension. Both tests hold although $\sum q f(q^{-\tau})$ converges. The right endpoint in \eqref{e:test2} must remain open.}%
{设 $\tau>2$ 有限，取 $r(q)=q^{-2}$，$f(l)=l^u$，其中 $2/\tau<u<1$。第一项条件成立，但当 $t$ 接近 $\tau$ 时，第二项条件失败。保持半径不变，在零附近改取 $f(l)=l^{2/\tau}/\log^2(1/l)$，再作连续非降延拓。两个条件均成立，然而 $\sum q f(q^{-\tau})$ 收敛。故 \eqref{e:test2} 不能包括右端点。}
\end{exmp}

\begin{exmp}\label{x:sparse}
\Bi{Let $2\le\tau<\infty$. Partition the integers $j\ge1$ into countably many disjoint infinite sets. Use the denominators $q=2^{2^j}$ from one set per family, with radius $q^{-\tau}$ there and zero elsewhere. Every series in \eqref{e:critical} at $d=1/\tau$ has constant terms $1/2$. Thus the common set has infinite critical measure in every open interval despite the disjoint supports. Now take one family supported on a subsequence $Q_j$ of the products of consecutive primes starting at two, with $\varphi(Q_j)/Q_j\le2^{-j}$. Such a subsequence exists by divergence of the harmonic series and the Euler product. Since $Q_j\ge 2^j$, the same radius gives dimension $1/\tau$ and zero critical measure. Replacing $\varphi(q)$ by $q$ in \eqref{e:test1} would give the wrong answer.}%
{设 $2\le\tau<\infty$。将正整数 $j$ 划分为可数个两两不交的无限集。每一族使用其中一组 $j$ 对应的分母 $q=2^{2^j}$，在这些分母上取半径 $q^{-\tau}$，其余处为零。在 $d=1/\tau$ 时，\eqref{e:critical} 中各级数的每项都等于 $1/2$。尽管支集互不相交，公共集合在每个开区间内仍有无穷临界测度。再取单独一族，其支集为从 2 开始的连续素数乘积的一个子列 $Q_j$，满足 $\varphi(Q_j)/Q_j\le2^{-j}$。由调和级数发散及欧拉乘积，这样的子列存在。由 $Q_j\ge2^j$，取同样的半径时维数仍为 $1/\tau$，临界测度却为零。在 \eqref{e:test1} 中把 $\varphi(q)$ 换成 $q$ 会产生错误结论。}
\end{exmp}

\begin{rem}
\Bi{There are two further limitations. Allowing just the numerator $p=1$ at every $q$ with radius $q^{-\tau}$ yields no irrational limit point, although the sum using one centre per denominator diverges for $f(l)=l^{1/\tau}$. Also the permitted exceptional set $F$ cannot be an arbitrary Lebesgue null set. For $2<\tau<\infty$ the whole level $\{\mu=\tau\}$ is null and could itself be deleted, even with no prescribed families and $f(l)=l^{2/\tau}$.}%
{还有两项限制。若每个分母 $q$ 只允许分子 $p=1$，半径取 $q^{-\tau}$，则无理点均不能命中无穷多次，尽管按每个分母一个中心计算，$f(l)=l^{1/\tau}$ 的费用级数发散。此外，允许删去的例外集 $F$ 不能是任意勒贝格零测集。对 $2<\tau<\infty$，整个等值集 $\{\mu=\tau\}$ 就是零测集，即使没有指定任何逼近族且 $f(l)=l^{2/\tau}$，也可以被这样的例外集全部删去。}
\end{rem}
%
\section{\Bi{Powers of integer bases}{整数底的幂次分母}}\label{s:bases}

\begin{cor}\label{c:MO}
\Bi{Fix a real number $2\le s<\infty$ and let $T_s^*$ be the set of $x\in(0,1)\setminus\Q$ with $\mu(x)=s$ for which \eqref{e:ternary} holds for infinitely many pairs $p,n\in\N$. For every nonempty open interval $U\subset(0,1)$,}%
{固定实数 $2\le s<\infty$。记 $T_s^*$ 为区间 $(0,1)$ 内满足 $\mu(x)=s$ 的无理数中，对无穷多对正整数 $p,n$ 满足 \eqref{e:ternary} 的点所成的集合。对每个非空开区间 $U\subset(0,1)$，有}
\begin{equation}\label{e:MO}
        \dH(T_s^*\cap U)=1/s,\qquad
        \mathcal H^{1/s}(T_s^*\cap U)=\infty .
\end{equation}
\end{cor}

\begin{prf}
\Bi{These are exactly the conditions of \cite{MO}, since $3\nmid p$ is equivalent to $\gcd(p,3^n)=1$. For any integer $b\ge2$ the set $\{b^n:n\ge1\}$ has convergence exponent zero. In Corollary~\ref{c:powers} take $b=3$, $\tau=s$, $c_1=1$ and $s_1=s$. At the critical power every summand is $\varphi(3^n)/3^n=2/3$. Positive numerators suffice inside $(0,1)$.}%
{因为 $3\nmid p$ 等价于 $\gcd(p,3^n)=1$，这正是 \cite{MO} 的条件。对每个整数 $b\ge2$，集合 $\{b^n:n\ge1\}$ 的收敛指数为零。在推论~\ref{c:powers} 中取 $b=3$，$\tau=s$，$c_1=1$，$s_1=s$。在临界幂次上，每项都等于 $\varphi(3^n)/3^n=2/3$。在 $(0,1)$ 内只取正分子就足够。}
\end{prf}

\Bi{The same argument permits all bases simultaneously. To describe the range of ordinary exponents, write $\|y\|$ for distance to the nearest integer. Using the exponents of Amou and Bugeaud \cite[Definition 1]{AB}, for $b\ge2$ let $v_b(x)$ and $v'_b(x)$ be the respective suprema of the real $v$ for which}%
{同样的论证允许同时处理全部整数底。为说明通常指数可取的范围，记 $\|y\|$ 为 $y$ 到最近整数的距离。沿用 Amou 与 Bugeaud \cite[Definition 1]{AB} 的记号，对 $b\ge2$，以下两式分别定义 $v_b(x)$ 与 $v'_b(x)$，即取使相应不等式有无穷多组正整数解的实数 $v$ 的上确界，}
\begin{equation}\label{e:digitexp}
    \|b^n x\|< b^{-nv},\qquad
    \|b^r(b^l-1)x\|< b^{-(r+l)v}
\end{equation}
\Bi{hold infinitely often in $n\in\N$ and $(r,l)\in\N^2$, respectively. Replacing $<$ by $\le$ leaves the suprema unchanged, by decreasing the test exponent slightly. Their ordinary exponent is $v_1(x)=\mu(x)-1$.}%
{其中第一式的变量为 $n\in\N$，第二式的变量为 $(r,l)\in\N^2$。把 $<$ 换为 $\le$ 不改变上确界，因为可以略微减小检验指数。该文的通常指数为 $v_1(x)=\mu(x)-1$。}

\begin{cor}\label{c:allbases}
\Bi{Let $1<s<\infty$ and $\max(2,s)\le\tau\le2s$. In every nonempty open interval the set of irrational $x$ with $\mu(x)=\tau$ and}%
{设 $1<s<\infty$ 且 $\max(2,s)\le\tau\le2s$。考察满足 $\mu(x)=\tau$，并对所有整数 $b\ge2$ 同时满足下式的无理数 $x$，}
\begin{equation}\label{e:all}
 v_b(x)=v'_b(x)=s-1,\qquad
 \liminf_{n\to\infty} b^{ns}\min_{\substack{p\in\Z\\(p,b)=1}}
                 |x-p/b^n|=0
\end{equation}
\Bi{for every integer $b\ge2$ has dimension $1/s$ and infinite $\mathcal H^{1/s}$ measure. These conclusions persist if the liminf requirement is dropped.}%
{所得点集在每个非空开区间内的维数为 $1/s$，$\mathcal H^{1/s}$ 测度为无穷。即使去掉下极限条件，结论仍成立。}
\end{cor}

\begin{prf}
\Bi{Use one family for each pair $b\ge2$, $j\ge1$ of integers, with radius $q^{-s}/j$ on $q=b^n$ and zero elsewhere. Then $d=1/s$ since $\tau\le2s$. In the critical sum including the constant factor, each term equals $j^{-1/s}\varphi(b)/b$. Thus the points of exponent $\tau$ satisfying all liminf conditions have infinite $\mathcal H^{1/s}$ measure locally. This implies $v_b(x)\ge s-1$ for all $b$. Also $v'_b(x)\ge v_b(x)$ by taking $l=1$, $r=n$ in \eqref{e:digitexp}, using $\|(b-1)b^nx\|\le(b-1)\|b^nx\|$ and lowering the test exponent by an arbitrarily small amount.}%
{对每对整数 $b\ge2$ 和 $j\ge1$ 各设一族，在 $q=b^n$ 上取半径 $q^{-s}/j$，其余处取零。因 $\tau\le2s$，推论~\ref{c:powers} 中 $d=1/s$。在临界级数中计入常数因子后，每项都等于 $j^{-1/s}\varphi(b)/b$。所以指数为 $\tau$ 且满足所有下极限条件的点集在每个开区间内都有无穷 $\mathcal H^{1/s}$ 测度。这些点对每个 $b$ 都满足 $v_b(x)\ge s-1$。又在 \eqref{e:digitexp} 中取 $l=1$，$r=n$，利用 $\|(b-1)b^nx\|\le(b-1)\|b^nx\|$，再将检验指数任意小地下调，即得 $v'_b(x)\ge v_b(x)$。}

\Bi{Fix $b$ and $u>s-1$. For $r+l=h$ the denominator $Q=b^r(b^l-1)$ lies in $[b^h/2,b^h)$. Across all these pairs the second condition in \eqref{e:digitexp} at $v=u$ needs at most $O(hb^h)$ intervals per unit interval, of radius $2b^{-h(1+u)}$. The sum of their $1/s$-costs over $h$ is finite. Taking $u\downarrow s-1$ along a sequence and then taking the countable union over $b$ shows that all violations of $v'_b(x)\le s-1$ cost zero $\mathcal H^{1/s}$ measure. This proves the lower bound. For the upper bound even without the liminf condition, $v_2(x)=s-1$ gives infinitely many ordinary dyadic approximations of radius $2^{-n(1+u)}$ for each $0<u<s-1$. Covering by $O(2^n)$ intervals at each $n$ and letting $u\uparrow s-1$ gives dimension at most $1/s$.}%
{固定 $b$ 和 $u>s-1$。当 $r+l=h$ 时，分母 $Q=b^r(b^l-1)$ 位于 $[b^h/2,b^h)$。对满足该等式的全部数对，\eqref{e:digitexp} 第二式在 $v=u$ 时，每个单位区间至多需要 $O(hb^h)$ 个半径为 $2b^{-h(1+u)}$ 的区间来覆盖。将它们的 $1/s$ 次幂费用对 $h$ 求和，得到收敛级数。令 $u$ 沿一列数下降至 $s-1$，再对 $b$ 取可数并，即知违反某个 $v'_b(x)\le s-1$ 的点集的 $\mathcal H^{1/s}$ 测度为零。这就证明了下界。对于上界，即使去掉下极限条件，$v_2(x)=s-1$ 仍保证对每个 $0<u<s-1$，有无穷多次半径为 $2^{-n(1+u)}$ 的二进分母逼近。每个 $n$ 使用 $O(2^n)$ 个区间覆盖，再令 $u\uparrow s-1$，得到维数至多为 $1/s$。}
\end{prf}

\Bi{At $\tau=2s$, writing $v=s-1$, we have $v_1=2v+1$. The dimension statement without the liminf condition at this endpoint is due to Amou and Bugeaud \cite[Theorems 7--8]{AB}. Corollary~\ref{c:allbases} allows the ordinary exponent to vary down to $\max(2,s)$, keeps reduced approximations at the specified power with arbitrarily small constants, and gives the critical measure. For $\tau>2s$ the ordinary dimension bound $2/\tau$ is already below $1/s$.}%
{在 $\tau=2s$ 时，写 $v=s-1$，就有 $v_1=2v+1$。这一端点去掉下极限条件后的维数结论归于 Amou 与 Bugeaud \cite[Theorems 7--8]{AB}。推论~\ref{c:allbases} 允许通常指数一直降到 $\max(2,s)$，并且在指定幂次上保留常数任意小的既约逼近，还给出了临界测度。若 $\tau>2s$，通常指数给出的维数上界 $2/\tau$ 已经小于 $1/s$。}
%
\section{\Bi{Convergent denominators and a Hölder level}{渐近分母与霍尔德指数等值集}}\label{s:riemann}

\Bi{Banica, Eceizabarrena, Nahmod and Vega \cite{BENV} use certain subsequences of convergent denominators to study a generalized Riemann function. Their Remark 5.4 singles out a set whose dimension would give a lower bound at a single Hölder exponent. See also their survey \cite{BENVsurvey}. We first compute the dimension and critical measure of that set, keeping the choice of denominators explicit.}%
{Banica、Eceizabarrena、Nahmod 与 Vega \cite{BENV} 使用若干渐近分母子列研究一个广义黎曼函数。他们在注 5.4 中指出，如果能算出某个集合的维数，就可以得到单一霍尔德指数等值集的维数下界。另见同一组作者的综述 \cite{BENVsurvey}。下面先计算该集合的维数及临界测度，并明确保留分母子列的选择。}

\Bi{Fix an irrational $x_0$ and take its representative in $(0,1)$ modulo one. For a chosen infinite subsequence of its regular continued fraction convergents $b_n/q_n$, with denominators strictly increasing, write $\Qset=\{q_n:n\ge1\}$. Fix $0<c<1/2$ and put}%
{固定无理数 $x_0$，模一后取 $(0,1)$ 中的代表。在它的正规连分数渐近分数中任选无穷子列 $b_n/q_n$，分母严格递增，记 $\Qset=\{q_n:n\ge1\}$。固定 $0<c<1/2$，令}
\[
   A_{v,\Qset}=[0,1]\cap\Wlim\big(q\mapsto c q^{-v}\mathbf1_{\Qset}(q)\big),
     \qquad A_v=[0,1]\cap\Wlim_v .
\]
\Bi{For a real parameter $2\le\mu<\infty$ and $\delta_1>0$ define}%
{对实参数 $2\le\mu<\infty$ 和 $\delta_1>0$ 定义}
\begin{equation}\label{e:Btilde}
 \widetilde B^{\delta_1}_{\mu,\Qset}
  =\big(A_{\mu,\Qset}\setminus A_{\mu+\delta_1,\Qset}\big)
       \setminus \bigcup_{\eps>0} A_{\mu+\eps}.
\end{equation}

\begin{cor}\label{c:restricted}
\Bi{For any such subsequence, the set in \eqref{e:Btilde} equals $A_{\mu,\Qset}\cap\{t\in[0,1]\setminus\Q:\mu(t)=\mu\}$. For every nonempty open interval $U\subset(0,1)$,}%
{对每个这样的子列，\eqref{e:Btilde} 中的集合都等于 $A_{\mu,\Qset}\cap\{t\in[0,1]\setminus\Q:\mu(t)=\mu\}$。对每个非空开区间 $U\subset(0,1)$，有}
\begin{align}
 \dH\big(\widetilde B^{\delta_1}_{\mu,\Qset}\cap U\big)&=1/\mu,
    \label{e:Bdim}\\
 \mathcal H^{1/\mu}\big(\widetilde B^{\delta_1}_{\mu,\Qset}\cap U\big)
   &=\begin{cases}
      0,&\displaystyle\sum_{n\ge1}\frac{\varphi(q_n)}{q_n}<\infty,\\[3pt]
      \infty,&\displaystyle\sum_{n\ge1}\frac{\varphi(q_n)}{q_n}=\infty .
     \end{cases} \label{e:Bmeasure}
\end{align}
\end{cor}

\begin{prf}
\Bi{A rational $a/d$ cannot be in $A_{\mu,\Qset}$ since every distinct $p/q$ is at distance at least $1/(dq)$ and equality with a reduced centre is possible at only one denominator. Every remaining point of $A_{\mu,\Qset}$ has ordinary exponent at least $\mu$. Removing $\bigcup_{\eps>0} A_{\mu+\eps}$ excludes precisely the higher exponents, including all points of $A_{\mu+\delta_1,\Qset}$. For the full sequence of convergent denominators $Q_j$ one has $Q_{j+2}\ge2Q_j$ by the recurrence. Hence $\sum_n q_n^{-v}<\infty$ for every $v>0$. Apply Corollary~\ref{c:powers} with a single family, $s_1=\tau=\mu$, $\lambda_1=0$, $c_1=c$.}%
{有理数 $a/d$ 不可能属于 $A_{\mu,\Qset}$，因为任一不同的分数 $p/q$ 与它的距离至少为 $1/(dq)$，而只有一个分母可能使既约中心等于该有理数。$A_{\mu,\Qset}$ 的每个点的通常指数均至少为 $\mu$。删去 $\bigcup_{\eps>0} A_{\mu+\eps}$ 正好排除了所有更高指数的点，其中已经包括 $A_{\mu+\delta_1,\Qset}$ 中的全部点。对完整的渐近分母序列 $Q_j$，递推式给出 $Q_{j+2}\ge2Q_j$。故对每个 $v>0$ 都有 $\sum_n q_n^{-v}<\infty$。在推论~\ref{c:powers} 中取单族，令 $s_1=\tau=\mu$，$\lambda_1=0$，$c_1=c$，即得结论。}
\end{prf}

\subsection{\Bi{The analytic application}{分析应用}}

\Bi{Write $P_j/Q_j$ for all convergents of $x_0$ and use the exponent in \cite[(8)]{BENV},}%
{以 $P_j/Q_j$ 表示 $x_0$ 的全部渐近分数，采用 \cite[(8)]{BENV} 中的指数}
\begin{equation}\label{e:sigma}
   \sigma(x_0)=
    \limsup_{\substack{j\to\infty\\4\nmid Q_j}}
       \frac{-\log|x_0-P_j/Q_j|}{\log Q_j}.
\end{equation}
\Bi{Consecutive denominators are coprime, so infinitely many are odd and $\sigma(x_0)\ge2$. Consider the complex-valued function}%
{相邻分母互素，所以有无穷多个奇分母，且 $\sigma(x_0)\ge2$。考虑复值函数}
\[
 R_{x_0}(t)=\sum_{n\in\Z\setminus\{0\}}
             \frac{\exp(2\pi\ii(n^2t+n x_0))}{n^2}.
\]
\Bi{Let $\alpha_{x_0}(t)$ be the supremum of the $\beta>0$ for which $R_{x_0}(t+h)=P(h)+O(|h|^\beta)$ as $h\to0$ for some polynomial $P$ of degree at most $\beta$. This is the pointwise convention of \cite[Section 1.3.1]{BENV}.}%
{记 $\alpha_{x_0}(t)$ 为所有满足下述条件的 $\beta>0$ 的上确界。存在次数至多为 $\beta$ 的多项式 $P$，使得当 $h\to0$ 时 $R_{x_0}(t+h)=P(h)+O(|h|^\beta)$。这就是 \cite[Section 1.3.1]{BENV} 的逐点定义。}

\begin{cor}\label{c:holder}
\Bi{For every irrational $x_0$, every finite $2\le\mu<2\sigma(x_0)$ and every nonempty open interval $U\subset(0,1)$, let $\alpha=1/2+1/(2\mu)$. Then}%
{对于每个无理数 $x_0$、每个有限的 $2\le\mu<2\sigma(x_0)$ 和每个非空开区间 $U\subset(0,1)$，令 $\alpha=1/2+1/(2\mu)$，则}
\begin{equation}\label{e:single}
  2\alpha-1=\frac1\mu
  \ \le\ \dH\{t\in U\mid\alpha_{x_0}(t)=\alpha\}
  \ \le\ \frac2\mu .
\end{equation}
\Bi{The lower bound still holds with the additional restriction $\mu(t)=\mu$ on irrational $t$.}%
{将 $t$ 进一步限制为满足 $\mu(t)=\mu$ 的无理数，下界仍成立。}
\end{cor}

\begin{prf}
\Bi{If $\sigma(x_0)=2$, let $\sigma'=2$ and choose the odd convergent denominators. If $\sigma(x_0)>2$, choose a finite $\sigma'$ with $\max(2,\mu/2)<\sigma'<\sigma(x_0)$, allowing $\sigma(x_0)=\infty$. By \eqref{e:sigma} there is then an infinite subsequence such that}%
{若 $\sigma(x_0)=2$，取 $\sigma'=2$，选择奇数渐近分母。若 $\sigma(x_0)>2$，选择满足 $\max(2,\mu/2)<\sigma'<\sigma(x_0)$ 的有限 $\sigma'$，这里允许 $\sigma(x_0)=\infty$。由 \eqref{e:sigma} 可取无穷子列，使}
\begin{equation}\label{e:choice}
       4\nmid q_n,\qquad |x_0-b_n/q_n|<q_n^{-\sigma'} .
\end{equation}
\Bi{The same inequalities hold in the first case by the convergent estimate. This choice never assumes that a limsup is attained. Take $0<\delta_1<2\sigma'-\mu$, $\delta_2>0$ and a sufficiently small absolute constant $c\in(0,1/2)$. Then}%
{第一种情形由渐近分数的误差估计也满足上述两式。这样的选择无须假定上极限能够达到。取 $0<\delta_1<2\sigma'-\mu$，$\delta_2>0$，以及充分小的绝对常数 $c\in(0,1/2)$。于是}
\[
  \widetilde B^{\delta_1}_{\mu,\Qset}
   \subset
   \big(A_{\mu,\Qset}\setminus A_{\mu+\delta_1,\Qset}\big)
     \setminus\bigcup_{\eps>0} A_{2\mu+\delta_2+\eps}
    = B^{\delta_1,\delta_2}_{\mu,\Qset}
\]
\Bi{in the notation of \cite[Remark 5.4]{BENV}. Their Proposition 5.5(c), applied with parameter $\sigma'$, gives $\alpha_{x_0}(t)\le\alpha$ on this last set. Their Proposition 3.6 gives $\alpha_{x_0}(t)\ge1/2+1/(2\mu(t))$ for all irrational $t$. By Corollary~\ref{c:restricted} this is the opposite bound on $\widetilde B^{\delta_1}_{\mu,\Qset}$.}%
{其中末项为 \cite[Remark 5.4]{BENV} 所用的集合。将该文命题 5.5(c) 的参数取为 $\sigma'$，可知在这个集合上有 $\alpha_{x_0}(t)\le\alpha$。该文命题 3.6 对全部无理数 $t$ 给出 $\alpha_{x_0}(t)\ge1/2+1/(2\mu(t))$。由推论~\ref{c:restricted}，在 $\widetilde B^{\delta_1}_{\mu,\Qset}$ 上这正是所需的反向不等式。}

\Bi{We spell out the smallness requirements in the first input. For $t\in\widetilde B^{\delta_1}_{\mu,\Qset}$ infinitely many hits with $h=t-p/q_n$ satisfy}%
{下面明确第一项外部估计中的小量条件。对 $t\in\widetilde B^{\delta_1}_{\mu,\Qset}$，有无穷多次命中满足下式，其中 $h=t-p/q_n$，}
\[
  c q_n^{-\mu-\delta_1}\le |h|<c q_n^{-\mu},\qquad
  \frac{|x_0-b_n/q_n|}{\sqrt{|h|}}
     \le c^{-1/2} q_n^{(\mu+\delta_1)/2-\sigma'}\longrightarrow0.
\]
\Bi{The quadratic Gauss sum in the proof of \cite[Proposition 5.5(c)]{BENV} has modulus $\sqrt{q_n}$ for odd $q_n$ and $\sqrt{2q_n}$ for $q_n\equiv2\bmod4$ since then $b_n$ is odd. Relative to the main scale $\sqrt{|h|/q_n}$ the linear term is $O(\sqrt{q_n|h|})$ and the remainder is $O(q_n^2|h|)$. Thus at $\mu=2$ the choice of $c$ matters in absorbing the error. The dimension and measure in Corollary~\ref{c:restricted} were valid for every $0<c<1/2$.}%
{在 \cite[Proposition 5.5(c)]{BENV} 的证明中，二次高斯和在 $q_n$ 为奇数时模长为 $\sqrt{q_n}$，在 $q_n\equiv2\bmod4$ 时因 $b_n$ 为奇数，模长为 $\sqrt{2q_n}$。相对于主项的尺度 $\sqrt{|h|/q_n}$，线性项为 $O(\sqrt{q_n|h|})$，余项为 $O(q_n^2|h|)$。所以当 $\mu=2$ 时，吸收误差要用到 $c$ 充分小。推论~\ref{c:restricted} 中的维数和测度结论则对每个 $0<c<1/2$ 都成立。}

\Bi{Equation \eqref{e:Bdim} now gives the lower bound in \eqref{e:single}. For the upper bound, Proposition 3.6 forces $\mu(t)\ge\mu$ at irrational points of the level. For $\mu>2$, covering at exponents $2<v<\mu$ and letting $v\uparrow\mu$ gives dimension at most $2/\mu$. At $\mu=2$ use the ambient bound. Rational points add at most a countable set.}%
{由 \eqref{e:Bdim} 即得 \eqref{e:single} 的下界。对于上界，命题 3.6 迫使等值集中的无理点满足 $\mu(t)\ge\mu$。若 $\mu>2$，在指数 $2<v<\mu$ 上作覆盖，再令 $v\uparrow\mu$，便得维数至多为 $2/\mu$。当 $\mu=2$ 时直接使用环境维数上界。有理点至多再增加一个可数集。}
\end{prf}

\Bi{Theorem 1.3 of \cite{BENV} gives a dimension bound for an interval of exponents. Formula \eqref{e:single} puts the lower bound on the single level proposed in their Remark 1.4(c). It does not identify the whole spectrum. In particular, zero measure in \eqref{e:Bmeasure} for one choice of $\Qset$ gives no upper bound on the $\mathcal H^{1/\mu}$ measure of the larger Hölder level.}%
{\cite{BENV} 的定理 1.3 给出一段指数所对应点集的维数界。\eqref{e:single} 将下界落实到了该文注 1.4(c) 指出的单一等值集。这里没有确定整个谱。特别地，即使某个 $\Qset$ 在 \eqref{e:Bmeasure} 中给出零测度，也不能据此控制更大的霍尔德等值集的 $\mathcal H^{1/\mu}$ 测度上界。}
%
\begin{exmp}\label{x:convergents}
\Bi{Both alternatives in \eqref{e:Bmeasure} can occur for different subsequences of a single $x_0$, even under \eqref{e:choice}. Construct $x_0=[0;a_1,a_2,\ldots]$ with $Q_0=1$ and $Q_1=3$. At step $n\ge1$ arrange}%
{即使加上 \eqref{e:choice}，同一个 $x_0$ 的不同子列也能分别实现 \eqref{e:Bmeasure} 中的两种结果。构造 $x_0=[0;a_1,a_2,\ldots]$，取 $Q_0=1$，$Q_1=3$。从 $n=1$ 开始依次要求}
\[
              Q_{n+1}=Q_{n-1}M_n^{h_n}>Q_n^{n+1}.
\]
\Bi{Take $M_n=5$ for odd $n$. For $n=2j$ take $M_{2j}$ a product of distinct odd primes other than five with $\varphi(M_{2j})/M_{2j}<2^{-j}$. Such products exist by the Euler product as in Example~\ref{x:sparse}. The even-indexed denominators are powers of five and the odd-indexed denominators are prime to five. Inductively $(M_n,Q_n)=1$, so take $h_n$ a sufficiently large multiple of $\varphi(Q_n)$. Then $Q_{n+1}\equiv Q_{n-1}\pmod{Q_n}$, and $(Q_{n+1}-Q_{n-1})/Q_n$ is a positive integer giving the next partial quotient.}%
{当 $n$ 为奇数时令 $M_n=5$。当 $n=2j$ 时，取若干互异且不为 5 的奇素数之积 $M_{2j}$，使 $\varphi(M_{2j})/M_{2j}<2^{-j}$。与例~\ref{x:sparse} 相同，由欧拉乘积可知存在这样的乘积。偶数下标的分母是 5 的幂，奇数下标的分母与 5 互素。归纳可知 $(M_n,Q_n)=1$，故可取 $h_n$ 为 $\varphi(Q_n)$ 的充分大倍数。于是 $Q_{n+1}\equiv Q_{n-1}\pmod{Q_n}$，从而 $(Q_{n+1}-Q_{n-1})/Q_n$ 是正整数，正好给出下一个部分商。}

\Bi{Every denominator is odd. Since $|x_0-P_n/Q_n|<1/(Q_nQ_{n+1})$, both subsequences satisfy \eqref{e:choice} eventually for any fixed finite $\sigma'\ge2$, and $\sigma(x_0)=\infty$. The even-indexed ratios $\varphi(Q_{2j})/Q_{2j}$ are $4/5$ for $j\ge1$, whereas the odd-indexed ratios at $2j+1$ are less than $2^{-j}$. This gives the two alternatives at the same parameter.}%
{每个分母都是奇数。因 $|x_0-P_n/Q_n|<1/(Q_nQ_{n+1})$，对每个固定的有限 $\sigma'\ge2$，两个子列从某项起都满足 \eqref{e:choice}，且 $\sigma(x_0)=\infty$。当 $j\ge1$ 时，偶数下标的比值 $\varphi(Q_{2j})/Q_{2j}$ 均为 $4/5$，而下标 $2j+1$ 的比值小于 $2^{-j}$。这就在同一参数下实现了两种情形。}
\end{exmp}

\section{\Bi{Scope of the proof}{证明范围}}

\Bi{The proof of Theorem~\ref{t:main} uses Duffin--Schaeffer as its main external input. The second proof for infinite exponent uses He's content theorem. The application to pointwise regularity uses the two estimates of Banica, Eceizabarrena, Nahmod and Vega specified above. No numerical evidence is needed. The measure and dimension theorems have written proofs.}%
{定理~\ref{t:main} 的证明所用的主要外部结果是 Duffin--Schaeffer 定理。无穷指数的另一证明使用 He 的豪斯多夫内容定理。逐点正则性的应用使用了上文列明的 Banica、Eceizabarrena、Nahmod 与 Vega 的两项估计。所有论证均不依赖数值证据。测度和维数定理的证明见正文。}

\Bi{The Lean module \texttt{ExactResults.Determinants} proves the count in Section~\ref{s:screen}. Here is its injection. For each lost numerator $p$ choose one witness $a$, put $n=pb-aq$ and $k=\lfloor gp/q\rfloor$, where $g=\gcd(b,q)$. Assign the integer}%
{Lean 模块 \texttt{ExactResults.Determinants} 验证了第~\ref{s:screen} 节的分子计数。下面给出形式化中使用的单射。对每个被淘汰的分子 $p$ 任选一个见证 $a$，记 $n=pb-aq$，$k=\lfloor gp/q\rfloor$，其中 $g=\gcd(b,q)$。把 $p$ 映到整数}
\[
       \begin{cases} n-k,&n>0,\\ n+g-k,&n<0.\end{cases}
\]
\Bi{This integer lies in $(-\lfloor H_b\rfloor,\lfloor H_b\rfloor]$. Its residue modulo $g$ recovers $k$ because $0\le k<g$. It is positive precisely when $n>0$, so it recovers $n$ as well. Equal determinants imply $q\mid g(p-p')$ by Bézout's identity, and equality of the block indices $k$ then forces $p=p'$. Without a coprimality restriction on $p$, the integral bound $2H$ is attained for every positive integer $H$ by taking $b=1$, $q=2H+1$ and all $1\le p\le2H$, with $a=0$ or $1$.}%
{该数落在 $(-\lfloor H_b\rfloor,\lfloor H_b\rfloor]$ 内。因 $0\le k<g$，从它模 $g$ 的余数即可恢复 $k$。它为正当且仅当 $n>0$，故也能恢复 $n$。行列式相等时，由贝祖等式有 $q\mid g(p-p')$，再用分段指标 $k$ 相同即得 $p=p'$。若不对 $p$ 加互素条件，则对每个正整数 $H$，令 $b=1$、$q=2H+1$，取全部 $1\le p\le2H$，分别配以 $a=0$ 或 $1$，即可达到整数上界 $2H$。}

\Bi{The theorem \texttt{total\_loss} sums the estimates for any finite set of smaller denominators, with arbitrary nonnegative radii. Take $L=L_q$ and $R(b)=b^{-m_j}$ to obtain the first bound by the sum in \eqref{e:large}. The subsequent estimates, removal of null sets and measure construction have not been formalized.}%
{定理 \texttt{total\_loss} 对任一有限的小分母集及任意非负半径给出求和估计。令 $L=L_q$、$R(b)=b^{-m_j}$，就得到以 \eqref{e:large} 中的和为上界的计数。后续估计、零测集的去除与测度构造尚未形式化。}

\Disclosure
\ifzh\else\newpage\fi
\begin{sources}
\bibitem{AB} Masaaki Amou and Yann Bugeaud. Exponents of Diophantine approximation and expansions in integer bases.
\emph{Journal of the London Mathematical Society} \textbf{81} (2010), 297–316. \DOI{10.1112/jlms/jdp070}.
\bibitem{BENV} Valeria Banica, Daniel Eceizabarrena, Andrea R. Nahmod and Luis Vega. Multifractality and intermittency in the limit evolution of polygonal vortex filaments.
\emph{Mathematische Annalen} \textbf{391} (2025), 2837–2899. \DOI{10.1007/s00208-024-02971-0}. \RefArxiv{2309.08114v4}.
\bibitem{BENVsurvey} Valeria Banica, Daniel Eceizabarrena, Andrea R. Nahmod and Luis Vega. Multifractality and polygonal vortex filaments.
\emph{Journées équations aux dérivées partielles} (2024), Talk no. 1, 13 pp. \DOI{10.5802/jedp.682}. \RefArxiv{2412.04926v1}.
\bibitem{BS} Julien Barral and Stéphane Seuret. A localized Jarník-Besicovitch theorem.
\emph{Advances in Mathematics} \textbf{226} (2011), 3191–3215. \DOI{10.1016/j.aim.2010.10.011}. \RefArxiv{0903.2215v1}.
\bibitem{BDV} Victor Beresnevich, Detta Dickinson and Sanju Velani. Measure theoretic laws for lim sup sets.
\emph{Memoirs of the American Mathematical Society} \textbf{179} (2006), no. 846. \DOI{10.1090/memo/0846}. \RefArxiv{math/0401118v3}.
\bibitem{BV} Victor Beresnevich and Sanju Velani. A mass transference principle and the Duffin-Schaeffer conjecture for Hausdorff measures.
\emph{Annals of Mathematics} \textbf{164} (2006), 971–992. \DOI{10.4007/annals.2006.164.971}. \RefArxiv{math/0412141v3}.
\bibitem{Dan} Yuya Dan. Critical convergence and Hausdorff measures for generalized Flint Hills series.
Preprint (2026). \RefArxiv{2609.12338v1}.
\bibitem{Dur} Arnaud Durand. Large intersection properties in Diophantine approximation and dynamical systems.
\emph{Journal of the London Mathematical Society} \textbf{79} (2009), 377–398. \DOI{10.1112/jlms/jdn077}. \RefArxiv{0803.3852v1}.
\bibitem{MO} Daniel Eceizabarrena. Diophantine approximation with restricted denominators and prescribed irrationality measure.
\href{https://mathoverflow.net/questions/448890/diophantine-approximation-with-restricted-denominators-and-prescribed-irrational}{MathOverflow question 448890}, posted 14 June 2023, revised 1 August 2023.
\bibitem{Fis} Stéphane Fischler. Restricted rational approximation and Apéry-type constructions.
\emph{Indagationes Mathematicae} \textbf{20} (2009), 201–215. \DOI{10.1016/S0019-3577(09)00020-2}.
\bibitem{He} Yubin He. A unified approach to mass transference principle and large intersection property.
\emph{Advances in Mathematics} \textbf{471} (2025), 110267. \DOI{10.1016/j.aim.2025.110267}. \RefArxiv{2402.00513v3}.
\bibitem{KM} Dimitris Koukoulopoulos and James Maynard. On the Duffin-Schaeffer conjecture.
\emph{Annals of Mathematics} \textbf{192} (2020), 251–307. \DOI{10.4007/annals.2020.192.1.5}. \RefArxiv{1907.04593v3}.
\bibitem{TTWW} Bo Tan, Chen Tian, Baowei Wang and Jun Wu. Hausdorff measures of sets in Exact Diophantine approximation.
Preprint (2026). \RefArxiv{2511.02492v2}.
\end{sources}
\end{document}
