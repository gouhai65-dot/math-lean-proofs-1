\def\VersionDate{2026-12-27}
\def\PaperName{\Bi{How many cells can moving semicircles hit?}{移动半圆能命中多少个格子？}}
\def\ShortName{\Bi{Moving semicircles and missed tests}{移动半圆与容错检验}}
\def\FieldName{\Bi{DYNAMICS AND COMBINATORICS}{动力系统与组合数学}}
\newcommand{\one}{\mathbf 1}
\newcommand{\T}{\R/\Z}
\newcommand{\cost}{\operatorname{cost}}
\newcommand{\FL}{\lfloor}
\newcommand{\FR}{\rfloor}
\newcommand{\cx}[2]{\binom{#1}{#2}}
\definecolor{sea}{rgb}{0.04,0.35,0.34}
\definecolor{mist}{rgb}{0.84,0.91,0.91}
\definecolor{rust}{rgb}{0.60,0.23,0.10}
\newcommand{\chip}[3]{\colorbox{#1}{\makebox[3.5mm]{\color{#2}\strut #3}}\kern1.5pt}
\newcommand{\zz}{\chip{sea}{white}{0}}
\newcommand{\oo}{\chip{mist}{navy}{1}}
\newcommand{\ttwo}{\chip{rust}{white}{2}}
\begin{document}
\Front{\Bi{Choose a closed semicircle at each of $L$ successive iterates of the doubling map. How many closed dyadic cells of order $L$ can contain a point passing all but $r$ tests? The point and the failed tests may depend on the cell. We give the exact maximum for every $L,r$. It is $2L$ with no misses for $L\ge1$ and $L(L-1)+4$ with one miss for $L\ge4$. The least budget that allows every cell to be hit is $L-\log_2\log L+O(1)$. The proof assigns a cost to each cell. A price for each level bounds the gain from extra branches, and pairs of adjacent cells realize the bound. We also obtain an exact recursion for prescribed omissions in mixed bases and determine the first change in the maximum when the arcs widen.}%
{在倍角映射连续的 $L$ 个时刻各选一个闭半圆。若允许一个点通过其中至少 $L-r$ 次检验，最多有多少个 $L$ 阶闭二进格能包含这样的点？点和失误位置都可以随格而变。我们给出任意 $L,r$ 的精确极值。没有失误时为 $2L$（$L\ge1$），允许一次失误时为 $L(L-1)+4$（$L\ge4$）。命中全部格子所需的最小预算为 $L-\log_2\log L+O(1)$。证明给每个格子赋予费用，逐层定价以控制额外分支的收益，再用相邻格对实现上界。我们还求出混合底数下预先指定漏检位置时的精确递推，并确定弧长放宽后极值的第一次跳跃。}}%
{\Bi{doubling map, closed arcs, finite orbits, binary trees, binomial coefficients}%
{倍角映射，闭弧，有限轨道，二叉树，二项式系数}}

\section{\Bi{The two meanings of one miss}{两种不同的一次漏检}}\label{a:intro}

\Bi{Write $T x=2x\bmod 1$ on $\T$. For $L\ge1$, choose closed arcs $I_0,\ldots,I_{L-1}$. A point $x$ fails test $i$ if $T^ix\notin I_i$. A cell}%
{在 $\T$ 上记 $Tx=2x\bmod 1$。给定 $L\ge1$，选定闭弧 $I_0,\ldots,I_{L-1}$。若 $T^ix\notin I_i$，则称点 $x$ 未通过第 $i$ 次检验。考察闭格}
\[
 C_k=[k2^{-L},(k+1)2^{-L}]\pmod 1,\qquad 0\le k<2^L.
\]
\Bi{is hit at budget $r\in\N=\{0,1,\ldots\}$ if it contains a point failing at most $r$ tests. Each cell counts once. A point on a shared boundary can witness two hits. We maximize the number of hits over one common list of arcs. Let $A(L,r)$ denote this maximum for semicircles. The same value will hold under the more generous condition}%
{若该格含有一个至多失误 $r$ 次的点，就称该格在预算 $r\in\N=\{0,1,\ldots\}$ 下命中。每个格号只计一次。公共端点可以同时见证两个格子命中。所有格子共用一列弧。在全取半圆时，对弧列求得的最大命中数记为 $A(L,r)$。我们将证明，在更宽松的条件}
\begin{equation}\label{a:limit}
  0\le |I_i|<\tfrac12+2^{i-L},\qquad 0\le i<L
\end{equation}
\Bi{with length measured in turns. By convention $A(0,r)=1$.}%
{下，极值也相同。弧长以整圆为单位。约定 $A(0,r)=1$。}

\Bi{Suppose first that one test is cancelled for everyone. The best possible count, optimizing even the time to cancel, is $\max(2L,4L-4)$. If the witness in each cell may instead choose its own failure, the count grows quadratically. Four tests already distinguish the two rules. Cancelling one gives at most twelve hits. A single list of semicircles can hit all sixteen cells when each witness may miss one test.}%
{先考虑对所有点都取消同一项检验。即使连取消的时刻也可优化，最多也只能命中 $\max(2L,4L-4)$ 格。若每格的见证点可自行选择失误时刻，极值就按二次增长。只看四次检验已能区分这两种约定。统一取消一项至多命中十二格。各点可以自行失误一次时，同一列半圆可以命中全部十六格。}

\begin{center}
\begingroup\setlength{\fboxsep}{1.9pt}
\begin{tabular}{@{}r@{\quad}l@{\quad}rr@{}}
\toprule
\Bi{Starts}{起点} & \Bi{Minimum failures in cells $0$ to $15$}{第 $0$ 至 $15$ 格的最少失误数}
  & $r=0$ & $r=1$\\
\midrule
$(0,0,0,0)$ & \zz\zz\zz\zz\zz\oo\oo\zz\zz\oo\oo\oo\oo\ttwo\ttwo\zz & 8 &14\\[3pt]
$(6,0,0,0)$ & \oo\oo\oo\oo\oo\oo\oo\zz\zz\zz\zz\zz\zz\oo\oo\oo &6&16\\
\bottomrule
\end{tabular}
\endgroup
\end{center}
\Bi{Here and below a start $c_i$ in grid units specifies the arc starting at $c_i/2^{L-i}$ in turns. For these integer starts the minimum on a cell is attained at one of its endpoints. Moving only the first semicircle sacrifices two perfect cells and removes the two double failures. In fact no common choice attains both maxima in these two columns, as we show in Section~\ref{a:tree}.}%
{这里和下文都可用格宽表示起点。第 $i$ 项的起点坐标 $c_i$ 对应圆周上的 $c_i/2^{L-i}$。表中起点为整数，每格的最少失误数在某个端点达到。只移动首个半圆，就能以少两个全通过的格子为代价，消去两个失误两次的格子。第~\ref{a:tree} 节将证明，没有一列弧能同时达到末两栏的极值。}

\subsection{\Bi{Main results}{主要结果}}
\Bi{Use $L\ge1$ and any integer $r\ge0$. A unit represents two cells of the same cost. At step one there is a single unit of cost zero. Write $u_k$ for the number of units of cost $k$, and take missing entries to be zero. At each step $j=2,\ldots,L$, put}%
{设 $L\ge1$，$r$ 为任意非负整数。用一个单位代表费用相同的两个格子。第一步只有一个费用为零的单位。记费用为 $k$ 的单位数为 $u_k$，数组外各项视为零。对 $j=2,\ldots,L$，令}
\begin{equation}\label{a:rule}
 p=L-j,\quad m=\max\{k:u_k>0\},\quad
 K=\max(0,r-\FL p/2\FR),\quad a_j=\min(m,K).
\end{equation}
\Bi{Replace the entire vector simultaneously by}%
{将整个向量同时更新为}
\begin{equation}\label{a:update}
 u'_k=u_k+u_{k-1}+\one_{k=a_j}-\one_{k=a_j+1},\qquad k\ge0.
\end{equation}

\begin{thm}\label{a:main}
\Bi{Under \eqref{a:limit}, the maximum equals $A(L,r)$. It is attained by semicircles and is given by the final vector as}%
{在条件~\eqref{a:limit} 下，最大值仍为 $A(L,r)$。可用半圆取到，且用最后的向量可写为}
\[
 A(L,r)=2\sum_{k=0}^r u_k .
\]
\Bi{The value requires $O(L^2)$ integer operations on the counts.}%
{计算该值只需对各档重数作 $O(L^2)$ 次整数运算。}
\end{thm}

\Bi{There is a second rule, independent of both the horizon and the budget. Always take $a_j=m$ in \eqref{a:update}. Let $m_j$ be the largest cost after step $j$ of this second rule, with $m_1=0$. Write $\cx nk=0$ for $k<0$ or $k>n$.}%
{再引入一条与总步数和预算都无关的规则，即在~\eqref{a:update} 中始终取 $a_j=m$。记这条规则在第 $j$ 步后的最高费用为 $m_j$，其中 $m_1=0$。若 $k<0$ 或 $k>n$，约定 $\cx nk=0$。}

\begin{thm}\label{a:form}
\Bi{For every budget,}%
{对任意预算均有}
\begin{align}
 A(L,r)/2&=\sum_{k=0}^r\cx{L-1}k+\sum_{j=2}^L\cx{L-j}{b_j},\label{a:bin}\\
 b_j&=\max\big\{r-m_{j-1},\min(r,\FL (L-j)/2\FR)\big\}.\notag
\end{align}
\Bi{For $L\ge2$ one may drop the first argument of the maximum throughout without changing the sum if and only if $L\ge2r+2$. In particular, $A(L,1)=L(L-1)+4$ for $L\ge4$. The least budget hitting every cell is $m_L$, and}%
{当 $L\ge2$ 时，把所有 $b_j$ 简化成 $\min(r,\FL (L-j)/2\FR)$ 仍得原值，当且仅当 $L\ge2r+2$。特别地，$L\ge4$ 时 $A(L,1)=L(L-1)+4$。命中全部格子的最小预算为 $m_L$，且}
\begin{equation}\label{a:asym}
 m_L=L-\log_2\log L+O(1)\qquad(L\to\infty).
\end{equation}
\end{thm}

\begin{thm}\label{a:edge}
\Bi{If only the first bound in \eqref{a:limit} is relaxed to $|I_0|<1/2+2^{1-L}$, the maximum becomes $\min(2^L,A(L,r)+1)$. Equality is possible with $|I_0|=1/2+2^{-L}$ and all other lengths $1/2$. Thus this is also the maximum if every length is at most $1/2+2^{-L}$.}%
{若仅将~\eqref{a:limit} 的首项放宽为 $|I_0|<1/2+2^{1-L}$，极值变为 $\min(2^L,A(L,r)+1)$。首弧长取 $1/2+2^{-L}$、其余弧长均取 $1/2$ 即可取到。这也是每条弧的长度均不超过 $1/2+2^{-L}$ 时的极值。}
\end{thm}

\subsection{\Bi{Related settings}{相关问题}}
\Bi{For a fixed semicircle the invariant sets of the doubling map have a close connection with Sturmian systems. See Bullett and Sentenac~\cite{BS} and Brown~\cite{Brown}. Brown's Theorem~2.7 bounds the complexity of an invariant subsystem in a fixed $p$-flower by $pn$ plus a constant, with half-open cells. The invariant set for $[0,1/2]$ on page~6 of that preprint already witnesses $2L$ closed cells. Indeed $0$ supplies the cells on the two sides of the seam, and each $2^{-n}$, $1\le n\le L$, supplies the two cells at grid vertex $2^{L-n}$. The distinct indices number $2L$. The issue here is to bound all finite lists, with changes in position, length and even the integer base allowed at each step.}%
{固定半圆内的倍角不变集与 Sturmian 系统密切相关，见 Bullett 与 Sentenac~\cite{BS} 及 Brown~\cite{Brown}。Brown 的定理 2.7 用半开格计数，对固定 $p$ 瓣花形集合内的不变子系统给出 $pn$ 加常数的复杂度上界。该预印本第 6 页的 $[0,1/2]$ 内不变集已经能命中 $2L$ 个闭格。点 $0$ 给出接缝两侧的格子，各点 $2^{-n}$（$1\le n\le L$）给出顶点 $2^{L-n}$ 两侧的格子，去重后共 $2L$ 格。这里要控制任意有限弧列，位置、长度乃至整数底数都可逐步改变。}

\Bi{The mistake balls in Rousseau, Varandas and Zhao~\cite{RVZ} allow a point to fail some tests against a reference orbit. Their entropy formulas concern a vanishing proportion of mistakes. Here the centers need not form an orbit and the budget may be arbitrary. Another comparison is with the chip counts in covering games studied by Cooper and Ellis~\cite{CE}. The binary recursion below has one unusual constraint coming directly from the geometry. Only two exceptional cells per level can give two children without an increase of cost. The main step is to optimize even when these two cells are allowed to have unrelated costs.}%
{Rousseau、Varandas 与 Zhao~\cite{RVZ} 的容错动力球允许一个点在对照参考轨道时有部分失误，其熵公式考虑失误比例趋零的情形。本文的弧中心无须组成轨道，预算可任取。还可对照 Cooper 与 Ellis~\cite{CE} 在覆盖博弈中研究的筹码计数。本题的二叉递推有一项直接源于几何的限制。每一层至多有两个例外格能产生两个都不增加费用的子格。关键在于，即使允许这两个格子费用不同，也要证明最优值。}

\section{\Bi{Prescribed tests in mixed bases}{混合底数下的指定检验}}\label{a:mixed}
\Bi{We first settle the problem with no freedom to choose the failed tests. Let $b_i\ge1$ and $0\le d_i\le b_i$ be integers indexed by $0\le i<L$. Set $M_i=\prod_{h=i}^{L-1}b_h$, with $M_L=1$. Use closed cells of length $1/M_0$.}%
{先处理失误位置不能自行选择的情形。给定整数 $b_i\ge1$ 和 $0\le d_i\le b_i$，其中 $0\le i<L$。令 $M_i=\prod_{h=i}^{L-1}b_h$，$M_L=1$，用长度为 $1/M_0$ 的闭格。}

\begin{thm}\label{a:mixedthm}
\Bi{Impose all the conditions}%
{同时施加下列条件}
\[
 (M_0/M_i)x\bmod 1\in I_i,\qquad 0\le |I_i|<d_i/b_i+1/M_i.
\]
\Bi{The largest number of cells meeting the solution set is $n_0$, where}%
{与解集相交的格数最大值为 $n_0$，其中}
\begin{equation}\label{a:mix}
 n_L=1,\qquad n_i=\min\{b_i n_{i+1},d_i n_{i+1}+2\}.
\end{equation}
\Bi{All arcs $[0,d_i/b_i]$ together give equality. A point and the entire circle are allowed as arcs.}%
{各弧同时取 $[0,d_i/b_i]$ 即可取等。允许单点和整圆作为弧。}
\end{thm}

\begin{prf}
\Bi{Multiply the real coordinate by $M_0$ so each cell has width one. At stage $i$ write $M=M_{i+1}$, $b=b_i$ and $d=d_i$. The set satisfying the later tests is $M$-periodic. Suppose it meets $s$ cells modulo $M$. The new test is the periodic repetition of $[a,a+w]$ with period $bM$, where $w<dM+1$. At most $bs$ cells remain. Also, every remaining cell has a lift $[k,k+1]$ meeting this interval, so}%
{实坐标乘以 $M_0$ 后每格宽为一。到第 $i$ 项时记 $M=M_{i+1}$，$b=b_i$，$d=d_i$。满足后面各项的集合以 $M$ 为周期，设它模 $M$ 命中 $s$ 格。新检验是以 $bM$ 为周期重复的 $[a,a+w]$，其中 $w<dM+1$。至多剩下 $bs$ 格。另一方面，留下的每格总能取一个提升 $[k,k+1]$ 与此区间相交，故}
\[
 \lceil a\rceil-1\le k\le\lceil a\rceil+dM.
\]
\Bi{Among these $dM+2$ consecutive integers the first $dM$ give at most $ds$ possibilities by periodicity. This proves both bounds. The recursion follows by monotonicity, starting with one cell for the empty suffix.}%
{这 $dM+2$ 个连续整数中的前 $dM$ 个，由周期性至多给出 $ds$ 种可能。两个上界都成立。空后缀只有一格，由单调性逐步递推。}

\Bi{For the proposed aligned arcs the suffix always contains $0$. If $d=b$ we keep every copy. If $d<b$, all the hits in the first $d$ copies remain. The cells $dM$ and $bM-1$ touch the right endpoint and the seam respectively, both feasible. These cells coincide only if $(b-d)M=1$, when $M=s=1$ and the first bound is attained. This gives equality in \eqref{a:mix} at every step.}%
{对上述起点均为零的弧，后缀可行集总含 $0$。若 $d=b$，全部副本保留。若 $d<b$，前 $d$ 份原来命中的格子全部保留。第 $dM$ 格和第 $bM-1$ 格分别在右端点和接缝处命中。两格只在 $(b-d)M=1$ 时重合，此时 $M=s=1$，达到第一个上界。所以~\eqref{a:mix} 每一步均取等。}
\end{prf}

\Bi{In base two take $d_i=1$ for a test and $d_i=2$ to omit it. A nonempty list of $L$ semicircles gives the sharp bound $2L$. Omitting the last test leaves this unchanged. Omitting test $i\le L-2$ doubles the suffix bound $2(L-1-i)$ and then adds $2i$, giving $4(L-1)-2i$. This also explains why a prescribed omission and a miss chosen separately in each cell can have different effects.}%
{二进制时令 $d_i=1$ 表示检验，$d_i=2$ 表示略去。非空的 $L$ 个半圆给出精确上界 $2L$。略去末项不改变极值。若略去第 $i\le L-2$ 项，先将后缀界 $2(L-1-i)$ 翻倍，再加上 $2i$，得到 $4(L-1)-2i$。这个推导只适用于预定位置的漏检，逐格自选失误位置时须另行处理。}

\section{\Bi{A tree of costs and a geometric construction}{费用树与几何构造}}\label{a:tree}
\Bi{We now return to the doubling map. Work in the real coordinate $y=2^L x$. Use the last $j$ tests, with period $2^j$. The cost of a unit cell $[k,k+1]$ is the least number of these tests failed by any one point in the cell. The minimum exists because the set of possible numbers is finite and nonempty. The passage from $j-1$ to $j$ prepends a test.}%
{回到倍角映射，改用实坐标 $y=2^L x$。取最后 $j$ 项检验，周期为 $2^j$。单位格 $[k,k+1]$ 的费用定义为格中同一个点在这 $j$ 项里的最少失误数。可能的取值构成非空有限集，故最小值存在。由 $j-1$ 到 $j$ 是在前面添一项检验。}

\begin{lem}\label{a:relax}
\Bi{The actual cell costs dominate, under a bijection, the leaf costs of a binary tree with the following rules. After one step there are two cells of cost zero. At each subsequent step a cell of cost $k$ produces costs $k,k+1$, except that up to two cells may each produce $k,k$.}%
{存在一棵遵守下述规则的二叉树，其叶子可与实际格子一一对应，且每个叶子的费用都不超过对应格的费用。第一步有两个费用为零的格子。此后每步，费用为 $k$ 的格子产生费用为 $k,k+1$ 的两个格子，但允许至多两个格子各自产生费用为 $k,k$ 的两个格子。}
\end{lem}

\begin{prf}
\Bi{For the first step decrease both costs to zero. Subsequently let $M=2^{j-1}$. Each old cell lifts to two cells modulo $2M$. Both new costs are at least the old cost, and a lift disjoint from the new arc must pay one extra. The new interval has width less than $M+1$. The integer argument in Section~\ref{a:mixed} gives at most $M+2$ consecutive candidate indices. At most two classes modulo $M$ occur twice. Use the exceptional split for those parents. For each other parent assign the more expensive child to a disjoint lift. This maintains the comparison, even if the cheapest witnesses before and after the split are different.}%
{第一步将两个费用都降到零。此后设 $M=2^{j-1}$。每个旧格模 $2M$ 有两份提升。两份费用都不低于旧费用，且与新弧不交的那份至少多付一。新区间宽度小于 $M+1$。由第~\ref{a:mixed} 节的整数计数，候选格号落在至多 $M+2$ 个连续整数内。模 $M$ 至多两个剩余类出现两次。对这些父格采用例外分裂。其余父格把费用高的子格配给与弧不交的提升。即使前后两步取到最低费用的见证点不同，也保持逐格比较。}
\end{prf}

\Bi{For example, if the sum of costs before a step is $S$ and there are $M$ cells, the next sum is at least $2S+M-2$. At four steps this gives at least ten. If eight cells had cost zero and all sixteen had cost at most one, the sum would be at most eight. This proves the incompatibility stated in the introduction.}%
{例如，某一步前有 $M$ 格，费用和为 $S$，下一步的费用和至少为 $2S+M-2$。到四步时费用和至少为十。若八格费用为零且十六格费用都不超过一，费用和至多为八。这就证明了引言所说的不可兼得。}

\begin{lem}\label{a:pairs}
\Bi{At each step choose any currently present cost $a_j$ and perform \eqref{a:update}. There are semicircles for which exactly $2u_k$ cells have cost $k$ at each suffix. They can be paired at the even integers, with both costs attained at the common endpoint of each pair.}%
{每步任选一个当前存在的费用 $a_j$，实行~\eqref{a:update}。存在一列半圆，使每个后缀中恰有 $2u_k$ 个格子费用为 $k$。格子能以偶整数为中心配对，每对都在公共端点同时取到两格的最低费用。}
\end{lem}

\begin{prf}
\Bi{Pair the cells indexed by $2i-1,2i$ at center $2i$, using periodic indices. Begin with $[0,1]$ modulo two. Suppose the old period is $M$ and select a center $c$ of cost $a_j$. Add $[c,c+M]$ modulo $2M$. Both lifts of this center lie on the boundary, so all four cells retain the cost $a_j$. Every other center has a lift inside and a lift outside, each at distance at least two from the endpoints. The corresponding pairs are wholly inside and wholly outside, respectively. The old witnesses at the centers still give the minimum costs. Thus the selected pair is duplicated at its own cost, and every other pair splits at costs $k,k+1$, as required.}%
{将编号 $2i-1,2i$ 的两格在中心 $2i$ 处配对，编号按周期理解。从模二的 $[0,1]$ 开始。设旧周期为 $M$，选一个费用为 $a_j$ 的中心 $c$，添加模 $2M$ 的区间 $[c,c+M]$。该中心两份提升都在边界上，故四格均保持原费用 $a_j$。其余中心各有一份在内、一份在外，离边界的距离均至少为二。相应的格对分别完全在内、完全在外。原来中心处的见证点仍取到最低费用。所以选中的一对按原费用复制，其余各对按 $k,k+1$ 分裂。}
\end{prf}

\Bi{Every existing cost remains present and the maximum increases by at most one. Thus the support is always an interval of integers starting at zero. In particular the choice in \eqref{a:rule} is legal. It remains to prove optimality against all the trees in Lemma~\ref{a:relax}, which have no pairing restriction.}%
{每个已有费用都继续出现，最高费用每次至多增加一，故支集始终是一段从零开始的连续整数。特别地，式~\eqref{a:rule} 的选择合法。余下要证明，在引理~\ref{a:relax} 中没有配对限制的全部树里，该选择也是最优的。}

\section{\Bi{A price for a second copy}{给第二份复制定价}}\label{a:prices}

\Bi{The value of a split depends on what remains after it. Start with the terminal reward $V_L(k)=\one_{k\le r}$ for a single cell. For prices $\lambda_j\ge0$ assigned to steps $j=L,L-1,\ldots,2$, write $D_j(k)=V_j(k)-V_j(k+1)$ and set}%
{一次分裂的价值取决于其后还有哪些步骤。先给单格规定最终报酬 $V_L(k)=\one_{k\le r}$。依次为 $j=L,L-1,\ldots,2$ 各步指定价格 $\lambda_j\ge0$，记 $D_j(k)=V_j(k)-V_j(k+1)$，令}
\begin{equation}\label{a:potential}
 V_{j-1}(k)=V_j(k)+V_j(k+1)+\max\{0,D_j(k)-\lambda_j\}.
\end{equation}
\Bi{The ordinary split pays at most $V_{j-1}(k)$ and the exceptional split at most $V_{j-1}(k)+\lambda_j$. Summing over levels bounds the number of hits for every tree of Lemma~\ref{a:relax} by}%
{普通分裂的报酬至多为 $V_{j-1}(k)$，例外分裂的报酬至多为 $V_{j-1}(k)+\lambda_j$。逐层求和，引理~\ref{a:relax} 中任意树的命中数都不超过}
\begin{equation}\label{a:dual}
 2V_1(0)+2\sum_{j=2}^L\lambda_j .
\end{equation}

\begin{lem}\label{a:mirror}
\Bi{For any nonnegative prices all differences $D_j(k)$ are nonnegative. For integers $0\le x<y$ they obey}%
{任取非负价格，所有差分 $D_j(k)$ 都非负。对整数 $0\le x<y$ 有}
\begin{equation}\label{a:side}
 x+y\le 2r-(L-j)\ \Longrightarrow\ D_j(x)\le D_j(y).
\end{equation}
\end{lem}
\begin{prf}
\Bi{Initially $D_L(k)=\one_{k=r}$. With $\psi(t)=\min(t,\lambda_j)$ and $\phi(t)=2t-\psi(t)$, subtraction in \eqref{a:potential} gives}%
{起初 $D_L(k)=\one_{k=r}$。置 $\psi(t)=\min(t,\lambda_j)$ 及 $\phi(t)=2t-\psi(t)$，将~\eqref{a:potential} 相邻两式相减，得}
\[
 D_{j-1}(k)=\phi(D_j(k))+\psi(D_j(k+1)).
\]
\Bi{Both functions preserve nonnegativity and are nondecreasing. Suppose $x+y\le 2r-(L-j)-1$. Write $a=D_j(x)$, $b=D_j(x+1)$, $c=D_j(y)$, $d=D_j(y+1)$. The induction hypothesis gives $a\le c$, $a\le d$ and $b\le c$, including the case $x+1=y$. For $b\le d$ monotonicity suffices. Otherwise $a\le d<b\le c$, whence}%
{两个函数都保持非负且单调不减。设 $x+y\le 2r-(L-j)-1$，记 $a=D_j(x)$，$b=D_j(x+1)$，$c=D_j(y)$，$d=D_j(y+1)$。归纳假设给出 $a\le c$，$a\le d$ 和 $b\le c$，其中包括 $x+1=y$ 的情形。若 $b\le d$，直接用单调性即可。否则 $a\le d<b\le c$，于是}
\[
 \phi(c)-\phi(a)\ \ge\ c-a\ \ge\ b-d\ \ge\ \psi(b)-\psi(d).
\]
\Bi{Thus $\phi(a)+\psi(b)\le\phi(c)+\psi(d)$ in both cases.}%
{两种情形都有 $\phi(a)+\psi(b)\le\phi(c)+\psi(d)$。}
\end{prf}

\begin{prf}[\Bi{Proof of Theorem~\ref{a:main}}{定理~\ref{a:main} 的证明}]
\Bi{Compute the vectors \eqref{a:rule}--\eqref{a:update} first. Denote the maximum cost just before step $j$ of this computation by $h_{j-1}$, reserving $m_{j-1}$ for the other rule. Now work in reverse and choose}%
{先计算~\eqref{a:rule} 至~\eqref{a:update} 的向量。以 $h_{j-1}$ 表示此算法在第 $j$ 步之前的最高费用，把 $m_{j-1}$ 留给另一条规则。再反向选取}
\begin{equation}\label{a:priceset}
 \lambda_j=\max_{0\le k\le h_{j-1}}D_j(k).
\end{equation}
\Bi{These prices bound every competing tree regardless of its own maximum costs. We prove $D_j(a_j)=\lambda_j$. As in \eqref{a:rule}, set $p=L-j$. If $h_{j-1}\le K$, consecutive indices up to $K$ satisfy \eqref{a:side} since $2K-1\le2r-p$ when $K>0$. There is nothing to compare for $K=0$.}%
{不管竞争树自身的最高费用如何，这些价格都给它提供上界。我们证明 $D_j(a_j)=\lambda_j$。与~\eqref{a:rule} 一样令 $p=L-j$。若 $h_{j-1}\le K$，则直到 $K$ 的各对相邻下标都满足~\eqref{a:side}，因为当 $K>0$ 时 $2K-1\le2r-p$。若 $K=0$ 则无须比较。}

\Bi{If $h_{j-1}>K$, the selected cost is strictly below the top. The top therefore increases by one. The next $K$ increases by at most one, so this case persists through the last step. On that final stretch we claim}%
{若 $h_{j-1}>K$，则所选费用严格低于最高档。最高费用因而增加一，下一步的 $K$ 至多增加一，所以此情形一直保持到最后一步。在这段末尾步骤中，我们断言}
\begin{equation}\label{a:pascal}
 D_j(k)=\cx p{r-k}\qquad(k\ge0).
\end{equation}
\Bi{At $j=L$ this is immediate. Under \eqref{a:pascal}, $K$ is a global maximizer on the nonnegative indices by symmetry and unimodality of the binomial coefficients, including the truncation at $k=0$. Thus the price in \eqref{a:priceset} is a global maximum. The last term in \eqref{a:potential} vanishes for every $k$, and Pascal addition proves the formula one step earlier. Reverse induction proves the claim and the required equality at $a_j$.}%
{在 $j=L$ 时显然成立。若~\eqref{a:pascal} 成立，由二项式系数的对称性和单峰性，$K$ 在所有非负下标中达到全局最大值，这也包括在 $k=0$ 处截断的情形。因此~\eqref{a:priceset} 给出全局最大值，式~\eqref{a:potential} 末项对每个 $k$ 都为零。按 Pascal 公式相加即得前一步的表达。反向归纳证明了断言和所需的 $a_j$ 处等式。}

\Bi{Each ordinary split in the constructed tree now has equality in its reward bound. The two exceptional splits in the chosen pair have equality including the price. Both slots are used at every step, so \eqref{a:dual} is attained. Lemma~\ref{a:pairs} realizes these choices by semicircles. At step $j$ there are at most $j$ entries of at most $j$ bits each, giving the stated operation count for the vector recursion.}%
{构造树中每个普通分裂的报酬都达到相应上界。所选一对的两个例外分裂把价格计入后也都取等。每步都用满两个名额，所以达到了~\eqref{a:dual}。引理~\ref{a:pairs} 给出实现这些选择的半圆。第 $j$ 步至多有 $j$ 项，每项至多 $j$ 个二进位，因而向量递推满足所述运算次数界。}
\end{prf}

\section{\Bi{One trajectory for every budget}{对所有预算共用一条轨道}}\label{a:formulas}
\Bi{We prove the finite claims of Theorem~\ref{a:form} first. For any legal choices let $P_j(X)$ be the generating polynomial of the units after step $j$. Then}%
{先证明定理~\ref{a:form} 中关于有限步的结论。任取合法选择，以 $P_j(X)$ 表示第 $j$ 步后各档单位数的生成多项式。则}
\begin{equation}\label{a:poly}
 P_1=1,\qquad P_j=(1+X)P_{j-1}+(1-X)X^{a_j}.
\end{equation}
\Bi{The coefficient of $X^r$ in $P_L/(1-X)$ counts units of cost at most $r$. On expanding the recursion the initial term contributes $\sum_{k=0}^r\cx{L-1}k$, and each choice contributes $\cx{L-j}{r-a_j}$. We show why the top costs of a single trajectory suffice to evaluate all these terms.}%
{$P_L/(1-X)$ 中 $X^r$ 的系数就是费用不超过 $r$ 的单位数。展开递推，初始项贡献 $\sum_{k=0}^r\cx{L-1}k$，每次选择贡献 $\cx{L-j}{r-a_j}$。下面说明怎样用同一条轨道的最高费用算出所有这些项。}

\ifzh\else\newpage\fi
\begin{lem}\label{a:lead}
\Bi{Let $m$ be the largest cost present in a vector $u$. Under any legal update}%
{设向量 $u$ 的最高费用为 $m$。任一次合法更新都使}
\[
 H(u)=2m+\one_{\{u_m\ge2\}}
\]
\Bi{increases by at least one. In the optimal rule \eqref{a:rule} one has $a_j=\min(m_{j-1},K)$ with $m_{j-1}$ from the rule that always duplicates the highest cost.}%
{至少增加一。在最优规则~\eqref{a:rule} 中有 $a_j=\min(m_{j-1},K)$，这里 $m_{j-1}$ 来自每次复制最高费用的规则。}
\end{lem}
\begin{prf}
\Bi{If $m$ increases, the bound for $H$ follows at once. Otherwise the unique highest unit was chosen, and now there are at least two units at that cost.}%
{若 $m$ 增加，$H$ 的结论立即成立。否则必是选中了原来唯一的最高费用单位，且现在该档至少有两个单位。}

\Bi{The two trajectories agree until the first step where \eqref{a:rule} chooses below the top. At that step, with $p=L-j$, we have $m>K$, so $H(u)+p\ge2r+2$. The quantity $H(u)+p$ cannot decrease between successive decisions, on either trajectory. Thus at each later decision both current top costs $t$ satisfy $2t+p\ge2r+1$, implying $t\ge K$. The choice is therefore the same if the top in \eqref{a:rule} is read off the second trajectory. After the final update both trajectories have $H\ge2r+3$ if they ever diverged, so neither can have top cost at most $r$ in that case.}%
{两条轨道一直相同，直到~\eqref{a:rule} 首次选择低于最高档的费用。此时记 $p=L-j$，由 $m>K$ 得 $H(u)+p\ge2r+2$。在任一轨道上，$H(u)+p$ 从一次决策到下一次都不会减小。因此以后每次决策，两条轨道各自的最高费用 $t$ 都满足 $2t+p\ge2r+1$，从而 $t\ge K$。把~\eqref{a:rule} 中的最高费用换成第二条轨道的值，选择仍相同。若轨道曾分开，最后一次更新后两者都有 $H\ge2r+3$，所以此时两条轨道的最高费用都超过 $r$。}
\end{prf}

\Bi{Inserting $r-a_j=b_j$ in the coefficient calculation proves \eqref{a:bin}. The lemma also shows that the optimal rule covers all cells exactly when the highest-cost rule does. This is equivalent to $r\ge m_L$. It concerns a witness in every cell, and does not require every point to pass the budget.}%
{将 $r-a_j=b_j$ 代入系数计算即得~\eqref{a:bin}。引理还表明，最优规则和复制最高档的规则在是否全覆盖这一点上等价，条件恰为 $r\ge m_L$。全覆盖只要求每格有见证点。}

\Bi{For the simplification of \eqref{a:bin}, let $p=L-j$. Since $H$ starts at zero and grows by at least one, $m_{j-1}\ge\FL(j-2)/2\FR$. If $L\ge2r+2$, then $r-m_{j-1}\le\lceil p/2\rceil$. Any change of column caused by taking the maximum in $b_j$ is between the two equal middle entries of an odd row. Conversely, suppose $2\le L<2r+2$. Choose $j=2$ for even $L$ and $j=3$ for odd $L$. Then $p$ is even, $m_{j-1}=0$ and $r>p/2$. Replacing column $r$ by the middle one strictly increases this term, and no other term decreases.}%
{为化简~\eqref{a:bin}，记 $p=L-j$。由于 $H$ 从零起每次至少增加一，$m_{j-1}\ge\FL(j-2)/2\FR$。若 $L\ge2r+2$，则 $r-m_{j-1}\le\lceil p/2\rceil$。在 $b_j$ 中取最大值即使改变列号，也只会在奇数行的两个相等中央项之间转换。反之，设 $2\le L<2r+2$。偶数 $L$ 取 $j=2$，奇数 $L$ 取 $j=3$，都有 $p$ 为偶数、$m_{j-1}=0$、$r>p/2$。把第 $r$ 列换成中央列严格增大这一项，其他项也都不减。}

\Bi{For $r=1$ and $L\ge4$, half the maximum is $L+2+\sum_{p=2}^{L-2}p$, as asserted. At $L=8,r=4$, the shortened formula gives $284$ instead of $254$. Even cutting it off at $256$ would give a wrong answer. More generally for each fixed $r$, as $L$ grows,}%
{当 $r=1$ 且 $L\ge4$ 时，极值的一半为 $L+2+\sum_{p=2}^{L-2}p$，即得所述公式。若取 $L=8,r=4$，简式给出 $284$，实际为 $254$。即使把简式截到 $256$ 仍会出错。一般地，固定 $r$ 而让 $L$ 趋于无穷，有}
\[
 A(L,r)=\frac{2L^{r+1}}{(r+1)!}+O_r(L^r).
\]
\Bi{Indeed the second sum differs from $\sum_{p=0}^{L-2}\cx pr=\cx{L-1}{r+1}$ only in the first $2r$ terms.}%
{这是因为第二个和与 $\sum_{p=0}^{L-2}\cx pr=\cx{L-1}{r+1}$ 只有前 $2r$ 项可能不同。}

\section{\Bi{How far full coverage is from the trivial budget}{全覆盖能节省多少次失误}}\label{a:growth}
\Bi{We complete Theorem~\ref{a:form}. Use only the rule $a_{j+1}=m_j$, and reverse the coefficients of \eqref{a:poly} by putting $G_j(y)=y^{j-1}P_j(1/y)$. Its smallest exponent is $d=j-1-m_j$. While this exponent stays equal to $d$,}%
{下面完成定理~\ref{a:form} 的证明。只用规则 $a_{j+1}=m_j$，将~\eqref{a:poly} 的系数逆序，令 $G_j(y)=y^{j-1}P_j(1/y)$。其最低次数是 $d=j-1-m_j$。在最低次数保持为 $d$ 时，有}
\begin{equation}\label{a:step}
 G_{j+1}=(1+y)G_j-(1-y)y^d .
\end{equation}
\Bi{The coefficient at $d$ decreases by one per step. When it vanishes the new lowest degree is exactly $d+1$, since the coefficient there is positive. Write $s_d$ for the first step with lowest degree $d$, $s_0=1$, and put}%
{第 $d$ 次项的系数每步减少一。当它变为零时，第 $d+1$ 次项的系数为正，最低次数恰升一。记 $s_d$ 为最低次数首次达到 $d$ 的步数，$s_0=1$，并记}
\[
 f_{d,z}=[y^{d+z}]G_{s_d},\qquad a_d^*=f_{d,0},\qquad z\ge0.
\]
\Bi{Thus $s_{d+1}=s_d+a_d^*$. For brevity set $a=a_d^*$ within one stage. Iterating \eqref{a:step} exactly $a$ times and summing a geometric progression gives}%
{故 $s_{d+1}=s_d+a_d^*$。在同一阶段内简记 $a=a_d^*$。将~\eqref{a:step} 恰好迭代 $a$ 次，并对等比数列求和，得到}
\[
 G_{s_{d+1}}=(1+y)^aG_{s_d}-(1-y)y^{d-1}\big((1+y)^a-1\big).
\]
\Bi{At $d=0$ the bracket is divisible by $y$. Comparing coefficients yields}%
{当 $d=0$ 时括号内可提出 $y$。比较系数得}
\begin{align}
 f_{d+1,z}&=\sum_{\ell=0}^{z+1}\cx a{z+1-\ell} f_{d,\ell}
       +\cx a{z+1}-\cx a{z+2},\label{a:coeff}\\
 a_{d+1}^*&=a(a+3)/2+f_{d,1}.\label{a:grow}
\end{align}
\Bi{Starting from $f_{0,0}=1$, $f_{0,z}=0$ for $z>0$, computing through $s_D$ only needs $d+z\le D-1$ in the coefficient array. For example,}%
{从 $f_{0,0}=1$、$z>0$ 时 $f_{0,z}=0$ 出发，要算到 $s_D$，系数表只用到 $d+z\le D-1$ 的部分。例如，}
\[
\begin{array}{c|rrrrrrrr}
 d&0&1&2&3&4&5&6&7\\ \hline
 s_d&1&2&4&9&32&396&73\,071&2\,659\,344\,814
\end{array}
\]
\Bi{In particular $m_L=L-1-\max\{d:s_d\le L\}$. Thus two consecutive pauses in the growth of $m_L$ are separated by rapidly growing intervals.}%
{特别地，$m_L=L-1-\max\{d:s_d\le L\}$。最高费用偶尔会停留一步，两次停留之间的距离增长很快。}

\begin{lem}
\Bi{For $d\ge4$ and $z\ge0$, $f_{d,z}\le16^z (a_d^*)^{1+z/2}$.}%
{对 $d\ge4$ 和 $z\ge0$，有 $f_{d,z}\le16^z (a_d^*)^{1+z/2}$。}
\end{lem}
\begin{prf}
\Bi{At $d=4$ the first three entries computed by \eqref{a:coeff} are $364,5881,52108$. For $z\ge3$ the bound exceeds the sum of all coefficients, $2^{31}$. Now $z=0$ gives identity. For $z\ge1$ use \eqref{a:coeff}, the induction hypothesis, $a\ge364$ and $a_{d+1}^*\ge a^2/2$ to get}%
{当 $d=4$ 时，由~\eqref{a:coeff} 算得前三项是 $364,5881,52108$。若 $z\ge3$，上界超过全部系数之和 $2^{31}$。归纳时，$z=0$ 给出恒等式。若 $z\ge1$，由~\eqref{a:coeff}、归纳假设、$a\ge364$ 及 $a_{d+1}^*\ge a^2/2$ 得}
\[
 \frac{f_{d+1,z}}{(a_{d+1}^*)^{1+z/2}}
 \le 2^{1+z/2}\left(1+\sum_{\ell=0}^{z+1}
   \frac{(16/\sqrt a)^\ell}{(z+1-\ell)!}\right)
 \le 2^{1+z/2}(1+\mathrm e)\le16^z.
\]
\Bi{The last inequality holds at $z=1$ and its right side grows faster.}%
{最后一个不等式在 $z=1$ 时成立，此后右端增长更快。}
\end{prf}

\Bi{By \eqref{a:grow}, $a_{d+1}^*=a^2/2+O(a^{3/2})$. The positive numbers $\log(a_d^*/2)$ for $d\ge4$ at least double at each step and at most double plus a fixed constant. Hence $\log a_d^*\asymp2^d$. Summing the stage lengths gives $\log s_d\asymp2^d$ as well. For $s_d\le L<s_{d+1}$ this yields $d=\log_2\log L+O(1)$ and proves \eqref{a:asym}.}%
{由~\eqref{a:grow} 得 $a_{d+1}^*=a^2/2+O(a^{3/2})$。当 $d\ge4$ 时，正数 $\log(a_d^*/2)$ 每步至少翻倍，至多翻倍再加一个固定常数。所以 $\log a_d^*\asymp2^d$。对阶段长度求和也有 $\log s_d\asymp2^d$。若 $s_d\le L<s_{d+1}$，就有 $d=\log_2\log L+O(1)$，从而证得~\eqref{a:asym}。}

\section{\Bi{Widening by one cell}{放宽一个细格}}\label{a:widen}
\Bi{Theorem~\ref{a:edge} has a short upper bound. For $L\le2$ all cells can already be hit. Take $M=2^{L-1}\ge4$. The first arc now has width less than $M+2$ in grid units, allowing at most $M+3$ consecutive indices. The last split in the tree can therefore use at most three exceptions. With the very same prices \eqref{a:priceset} we gain at most $\lambda_L\le1$, since $D_L(k)=\one_{k=r}$. The difficulty is to realize one more hit whenever the original maximum is below $2^L$. Two neighboring units of cost $r$ would give two witnesses at their centers. We also need a witness at the point between them.}%
{定理~\ref{a:edge} 的上界很直接。若 $L\le2$，原来就能全覆盖。设 $M=2^{L-1}\ge4$。按格宽计，首弧现宽度小于 $M+2$，候选格号落在至多 $M+3$ 个连续整数中。所以树的最后一次分裂至多用三个例外。仍用~\eqref{a:priceset} 的价格，收益至多增加 $\lambda_L\le1$，因为 $D_L(k)=\one_{k=r}$。困难在于，只要原极值还不到 $2^L$，就得实际多命中一格。费用为 $r$ 的相邻两对能在各自中心给出见证点，但这里还需要两中心之间的点也能作见证。}

\begin{lem}\label{a:triple}
\Bi{In Lemma~\ref{a:pairs} one can choose the centers so that, for every cost $k$ with at least two units, there are consecutive centers $c,c+2$ for which all three points $c,c+1,c+2$ fail exactly $k$ tests and the two units have cost $k$.}%
{在引理~\ref{a:pairs} 的构造中，可适当选中心，使每个至少有两个单位的费用档 $k$ 都有这样一对相邻中心 $c,c+2$，即两个单位的费用都是 $k$，且 $c,c+1,c+2$ 三点的实际失误数均为 $k$。}
\end{lem}
\begin{prf}
\Bi{The first three vectors are $(1),(2),(3,1)$. At two steps the points $0,1,2$ work. Every occupied level retains its units under \eqref{a:update}. Moreover, every level below the highest has at least three units. To verify this by induction one need only consider a highest level $m>0$ overtaken by a new level. Its new multiplicity is at least $u_m+u_{m-1}-1\ge3$.}%
{最初三个向量为 $(1),(2),(3,1)$。两步时可取 $0,1,2$ 三点。按~\eqref{a:update}，已有的各档单位数都不减。并且低于最高档的每档都至少有三个单位。归纳验证时只需考虑被新档超过的旧最高档 $m>0$，它更新后的重数至少为 $u_m+u_{m-1}-1\ge3$。}

\Bi{Each old triple has a lift wholly in the new closed semicircle. Indeed the boundaries are even and cannot lie strictly between consecutive even centers. If the chosen center avoids the two ends of this triple modulo the old period, the other lift is entirely outside, producing a triple one level higher. This argument also applies to a triple crossing the seam, by using its lift to the line.}%
{每组旧三点都有一份提升完整地落在新闭半圆中，因为边界是偶整数，不能严格落在相邻偶中心之间。若选中的中心模旧周期避开三点段的两端，另一份提升就完全在外，产生一组费用高一档的三点。跨接缝的三点取实线上的提升后也适用。}

\Bi{It remains to create triples for levels newly reaching multiplicity two. If a new level $m+1$ has at least two units, use a triple at $m$. When the chosen cost is $m$, its old multiplicity must be at least three, so a center avoiding both ends is available. When the chosen cost differs, avoidance is automatic. The only other possibility is that the old top $m>0$ had just one unit. Then $m+1$ has at most one and we need a triple at $m$ only. Use one from $m-1$, where at least three units are available, and again avoid its ends. These cases cannot occur together.}%
{只需为刚达到两个单位的档位准备三点。若新档 $m+1$ 至少有两个单位，就用 $m$ 档的三点。若选中费用为 $m$，该档原来至少有三个单位，故能另选一个中心避开两端。若选中其他费用，自动避开。另一种可能是旧最高档 $m>0$ 原来只有一个单位。此时 $m+1$ 至多有一个单位，只需为 $m$ 档补一组三点。用 $m-1$ 档的三点，该档至少有三个单位，同样能避开两端。这两种需求不会同时发生。}
\end{prf}

\begin{prf}[\Bi{Attainment in Theorem~\ref{a:edge}}{定理~\ref{a:edge} 中的取等}]
\Bi{If every cell is hit, simply enlarge the first arc. Otherwise, just before the last update of the optimal rule there are at least two units of cost $r$. Indeed a top below $r$ would give full coverage. A unique top at $r$ would be duplicated and again give full coverage. If the top exceeds $r$, level $r$ has at least three units. The last choice in \eqref{a:rule} is therefore $r$.}%
{若已全覆盖，直接扩大首弧即可。否则最优规则最后一次更新前至少有两个费用为 $r$ 的单位。事实上，若最高费用小于 $r$，则将全覆盖。若 $r$ 是最高费用且只有一个单位，就会复制它，仍是全覆盖。若最高费用大于 $r$，则 $r$ 档至少有三个单位。因此式~\eqref{a:rule} 的最后选择为 $r$。}

\Bi{Use a triple $c,c+1,c+2$ at that cost in the suffix and prepend $[c,c+M]$. The cell $[c+M+1,c+M+2]$ lies outside this arc and has least suffix cost $r$, witnessed at its right endpoint. Its total cost is $r+1$. Enlarge the arc to $[c,c+M+1]$. The left endpoint has suffix cost $r$ as well and now passes the first test, giving the extra hit. The upper bound already proved leaves room for no more.}%
{在后缀中取这一档的三点 $c,c+1,c+2$，在前面加上 $[c,c+M]$。格 $[c+M+1,c+M+2]$ 在弧外，最低后缀费用为 $r$，在右端点取到，总费用为 $r+1$。将弧延长至 $[c,c+M+1]$，此格左端点的后缀费用也是 $r$，现在又通过了首项检验，于是额外命中一格。由已证上界，不可能增加更多。}
\end{prf}

\Bi{For example $L=5,r=1$ and grid starts $(0,6,0,0,0)$ give 24 cells. Extending the first width from 16 to 17 gives 25. The gain can consist of a single endpoint in the extra cell. No positive length of feasible points is asserted.}%
{例如 $L=5,r=1$，用格宽表示的起点 $(0,6,0,0,0)$ 命中 24 格。首弧宽度从 16 增至 17 即命中 25 格。多出的一格可能只在端点命中，可行集未必有正长度。}

\section{\Bi{Independent finite checks}{独立有限核验}}\label{a:finite}

\Bi{The preceding proofs require no numerical input. We describe a different finite search that can test the geometry of the continuous problem without any pricing argument.}%
{上述证明不依赖数值输入。下面给出另一种有限搜索，可以直接检验连续问题的几何部分，无须使用定价论证。}

\begin{prop}\label{a:finiteprop}
\Bi{Let $L\ge2$, put $P_i=2^{L-i}$ and work in grid units. The maximum under \eqref{a:limit} can be found using}%
{设 $L\ge2$，记 $P_i=2^{L-i}$，以细格宽为单位。条件~\eqref{a:limit} 下的极值可用}
\[
 (L-1)!\prod_{i=1}^{L-2}P_i
\]
\Bi{lists. For $0\le i<L-1$ take width $P_i/2+1-1/L$ and start $b_i+f_i/L$, where $b_0=0$, $0\le b_i<P_i$ are integers and the $f_i$ permute $1,\ldots,L-1$. Use $[0,2-1/L]$ for the last test.}%
{列弧求出。对 $0\le i<L-1$，取宽度 $P_i/2+1-1/L$ 和起点 $b_i+f_i/L$，其中 $b_0=0$，各 $b_i$ 为整数且 $0\le b_i<P_i$，各 $f_i$ 为 $1,\ldots,L-1$ 的排列。末项检验用 $[0,2-1/L]$。}
\end{prop}
\newpage
\begin{prf}
\Bi{Temporarily omit the final test. The strict slack in each width lets us move its left endpoint slightly to the left while holding its right endpoint fixed. We may thus suppose all start fractions are distinct and nonzero, without losing any passed tests. Translate by an integer to make the first start lie in $(0,1)$, which only permutes the cells. Rank the remaining fractional parts of the starts together with zero, in increasing order starting at rank zero. Send each ranked fraction to its rank divided by $L$. For every real point preserve its integer part and round its fraction down to the nearest ranked fraction before applying this map.}%
{暂时略去末项。每条弧的宽度都有严格余量，可让左端点稍向左移并保持右端点不动。因此可使所有起点的小数部分互不相同且非零，原来通过的各项仍然通过。再作整数平移使第一起点落在 $(0,1)$，这只会置换格号。把各起点小数部分连同零从小到大编号，从零号开始。将每个有编号的小数映到它的编号除以 $L$。对任意实点，保持整数部分，把小数部分向下取到最近的有编号小数，再施行这个映射。}

\Bi{The resulting map fixes integers, commutes with integer translations and preserves both $x<a$ and $x\ge a$ when the fractional part of $a$ is ranked. If a test is passed, the witness lies in some lift $[a,a+P_i/2+1)$. Its image lies between the image of $a$ and that image plus $P_i/2+1-1/L$, inclusively. It stays in its closed cell. The final test now passes at every multiple of $1/L$, so it can be restored. All new lists obey \eqref{a:limit}. This gives the same maximum, without requiring the distribution of hits over parameters to be preserved.}%
{所得映射固定整数，与整数平移可交换。若 $a$ 的小数部分有编号，它保持 $x<a$ 和 $x\ge a$ 两种关系。一次通过检验的见证点位于某个提升 $[a,a+P_i/2+1)$ 内，其像便落在以 $a$ 的像为起点、宽度为 $P_i/2+1-1/L$ 的闭区间中，并且仍在原闭格内。末项检验现在对 $1/L$ 的每个整数倍都通过，可以恢复。新弧列都满足~\eqref{a:limit}。这就保持了极值，无须保持整个参数空间上的命中数分布。}
\end{prf}

\Bi{Since all boundaries lie on this finer grid, the $L+1$ grid points in each cell suffice. Every test passed inside a small open subinterval is also passed at both its endpoints. A search using these points gives the following values.}%
{由于边界都在加细后的网格上，每格只需查 $L+1$ 个刻度点。在相邻刻度间的开区间内部通过的每项检验，在两个端点也都通过。按这些点搜索得到下表。}

\begin{center}
\begin{tabular}{@{}rrl@{}}
\toprule
 $L$ & \Bi{Lists tested}{弧列数} & $A(L,0),\ldots,A(L,L-1)$\\
\midrule
2 & 1 & $4,\ 4$\\
3 & 8 & $6,\ 8,\ 8$\\
4 & 192 & $8,\ 16,\ 16,\ 16$\\
5 & 12\,288 & $10,\ 24,\ 32,\ 32,\ 32$\\
6 & 1\,966\,080 & $12,\ 34,\ 58,\ 64,\ 64,\ 64$\\
\bottomrule
\end{tabular}
\end{center}

\begin{exmp}\label{a:six}
\Bi{Take $L=6,r=2$ and grid starts $(0,4,6,0,0,0)$. Exactly six cells miss the budget, with indices $33,34,53,54,61,62$. The counts at costs $0,1,2,3$ are $6,24,28,6$. Extending only the first width from $32$ to $33$ recovers cell $33$. To verify the upper bound without searching, use prices $(\lambda_6,\ldots,\lambda_2)=(1,1,2,3,6)$. The successive reward rows from \eqref{a:potential}, retaining columns $0$ through $j$ in $V_j$, are}%
{取 $L=6,r=2$，以格宽为单位的起点为 $(0,4,6,0,0,0)$。恰有六格超出预算，编号为 $33,34,53,54,61,62$。费用 $0,1,2,3$ 对应的格数分别是 $6,24,28,6$。仅将首弧宽度从 $32$ 增至 $33$，就能多命中第 $33$ 格。无须搜索也可核对上界。取价格 $(\lambda_6,\ldots,\lambda_2)=(1,1,2,3,6)$，用~\eqref{a:potential} 逐行计算，在 $V_j$ 中保留第 $0$ 到第 $j$ 列，得到}
\[
\begin{array}{c|rrrrrrr}
   &0&1&2&3&4&5&6\\ \hline
 V_6&1&1&1&0&0&0&0\\
 V_5&2&2&1&0&0&0\\
 V_4&4&3&1&0&0\\
 V_3&7&4&1&0\\
 V_2&11&5&1\\
 V_1&16&6
\end{array}
\]
\Bi{Formula~\eqref{a:dual} gives $2\cdot16+2\cdot13=58$, as achieved.}%
{式~\eqref{a:dual} 给出 $2\cdot16+2\cdot13=58$，与实际命中数相等。}
\end{exmp}
\newpage

\subsection{\Bi{Reproduction and scope of verification}{复算与形式验证范围}}
\Bi{The companion file \code{certificates/arcs.json} gives explicit starts and prices for $1\le L\le18$ and $0\le r<L$. The verifier \code{verification/arcs.py} evaluates the actual point tests at integer vertices for those witnesses. These vertices suffice because all the relevant starts and widths are integral in grid units. It also evaluates the upper bound \eqref{a:dual} from the supplied prices, independently of the choice rule. Larger examples test the value against \eqref{a:bin}. The finite search in Proposition~\ref{a:finiteprop} is a separate check, practical only for small $L$.}%
{配套文件 \code{certificates/arcs.json} 给出 $1\le L\le18$ 且 $0\le r<L$ 时的具体起点和价格。\code{verification/arcs.py} 对这些见证直接在整数顶点执行各项检验。由于按格宽计量时起点和宽度均为整数，查这些顶点已足够。程序还用所给价格计算上界~\eqref{a:dual}，无须采用原选择规则。较大的样例用~\eqref{a:bin} 对照极值。命题~\ref{a:finiteprop} 的有限搜索是另一项检验，只适合较小的 $L$。}

\Bi{The Lean project uses real witnesses in closed cells. In \code{ArcWindows}, the theorem \code{sharp_circle} proves Theorem~\ref{a:mixedthm}. The modules \code{Prices}, \code{Pairs}, \code{ArcCost} and \code{ArcAttainment} lead to \code{TolerantArcs.maximum}, the optimality and attainment in Theorem~\ref{a:main}. The proof needs only nonnegative integer prices. The formal algorithm lists individual pairs. Counting their multiplicities gives the vector update used in the operation estimate.}%
{Lean 项目使用闭格中的实数见证。\code{ArcWindows} 的 \code{sharp_circle} 证明定理~\ref{a:mixedthm}。对于定理~\ref{a:main}，\code{Prices} 和 \code{Pairs} 处理逐层定价与最优选择。\code{ArcCost} 和 \code{ArcAttainment} 把上界和取等落实到实际格子。最后由 \code{TolerantArcs.maximum} 给出圆周坐标下的结论。形式证明只需要非负整数价格。形式算法逐个列出格对，统计各档重数就得到用于运算次数估计的向量更新。}

\Bi{In \code{Coverage} and \code{Binomial}, the parameter $p$ stands for $L-1$. The theorems \code{full_iff}, \code{formula}, \code{low_iff} and \code{one_free} cover the finite assertions of Theorem~\ref{a:form}. The module \code{ArcBoundary} proves the first change in the maximum at budget zero. The asymptotic estimates, Theorem~\ref{a:edge} for positive budgets, the finite search, the operation count and the software implementations remain outside these kernel proofs.}%
{在 \code{Coverage} 和 \code{Binomial} 中，参数 $p$ 代表 $L-1$。\code{full_iff}、\code{formula}、\code{low_iff} 和 \code{one_free} 给出定理~\ref{a:form} 的有限步结论。\code{ArcBoundary} 证明零预算下极值的第一次跳跃。渐近估计、正预算下的定理~\ref{a:edge}、有限搜索、运算次数估计及配套程序的实现仍在这些内核证明范围之外。}

\subsection{\Bi{Further questions}{后续问题}}
\Bi{In mixed bases a test may keep several lifts of each cell. What is the exact optimum when failed tests may vary by cell in this setting? Even for doubling, the argument for the first width threshold uses a triple of witnesses. Further width thresholds would require controlling several consecutive exceptional classes at once.}%
{在混合底数下，一项检验可能保留同一格的多份提升。若允许各格自行选择失误位置，精确极值如何计算？即便只看倍角，第一道宽度阈值的证明也用到了连续三个见证点。再往后的宽度阈值需要同时控制连续多个例外剩余类。}

\Disclosure
\begin{sources}
\bibitem{BS} Shaun Bullett and Pierrette Sentenac. Ordered orbits of the shift, square roots, and the devil's staircase.
\emph{Mathematical Proceedings of the Cambridge Philosophical Society} \textbf{115} (1994), 451–481. \DOI{10.1017/S0305004100072236}.
\bibitem{Brown} Margaret Brown. Expanding Maps on Flowers, Interval Exchange Transformations, and Ergodic Optimization.
Preprint (2026). \RefArxiv{2605.06962v1}.
\bibitem{CE} Joshua N. Cooper and Robert B. Ellis. Linearly bounded liars, adaptive covering codes, and deterministic random walks.
\emph{Journal of Combinatorics} \textbf{1} (2010), 307–334. \DOI{10.4310/JOC.2010.v1.n3.a3}. \RefArxiv{0909.0029v1}.
\bibitem{RVZ} Jérôme Rousseau, Paulo Varandas and Yun Zhao. Entropy formulas for dynamical systems with mistakes.
\emph{Discrete and Continuous Dynamical Systems} \textbf{32} (2012), 4391–4407. \DOI{10.3934/dcds.2012.32.4391}. \RefArxiv{1011.1115v1}.
\end{sources}
\end{document}
