\def\VersionDate{2026-12-28}
\def\PaperName{\Bi{When is the integer bound for Roman domination on cylinders sharp?}{圆柱图的罗马支配整数下界何时取等？}}
\def\ShortName{\Bi{Roman domination on cylinders}{圆柱图的罗马支配}}
\def\FieldName{\Bi{GRAPH THEORY}{图论}}
\newcommand{\ga}{\gamma_{[kR]}}
\newcommand{\prodg}{\mathbin{\square}}
\newcommand{\cyl}{C_m\prodg P_n}
\begin{document}
\Front{\Bi{Brezovnik and Žerovnik asked when the strict density bound for $[k]$-Roman domination on a cylinder gives the exact integer minimum. There are precisely two triples $(k,m,n)$, namely $(1,3,1)$ and $(1,4,2)$. We prove a lower bound of $(k+1)m(n/5+c)$ with best uniform constant $c=1/10$. For at least three layers the best constant is $6/55$. Charging each deficient vertex only along its own cycle gives an inequality in every layer. For products with a regular factor of degree at least two, the same argument bounds the minimum below by $k+1$ times the fractional domination number.}%
{{\reftext Brezovnik} 和 {\reftext Žerovnik} 问，圆柱图的 $[k]$ 型罗马支配严格密度下界经取整后，何时恰为最小权重？全部取等三元组 $(k,m,n)$ 只有 $(1,3,1)$ 和 $(1,4,2)$。我们证明下界 $(k+1)m(n/5+c)$ 的最优统一常数为 $1/10$。若至少有三层，最优常数为 $6/55$。把每个顶点的缺额只分配给同环的邻点，便可逐层建立不等式。对有一个因子为度数至少二的正则图的笛卡尔积，同样方法给出的下界是分数支配数的 $k+1$ 倍。}}%
{\Bi{Roman domination, cylindrical grids, sharp bounds, fractional domination}%
{罗马支配，圆柱网格，最优常数，分数支配}}

\section{\Bi{Two equality cases}{两种取等情形}}\label{c:result}
\Bi{Let $G$ be a finite simple graph and $k\ge1$ an integer. Write $N(v)$ for the set of neighbors of $v$ and $N[v]=N(v)\cup\{v\}$. A $[k]$-Roman labeling $f$ takes values in $\{0,\ldots,k+1\}$. With $a(v)$ the number of neighbors of positive label and $s(v)=\sum_{u\in N[v]}f(u)$, its defining condition is}%
{设 $G$ 为有限简单图，$k\ge1$ 为整数。记顶点 $v$ 的邻点集为 $N(v)$，闭邻域为 $N[v]=N(v)\cup\{v\}$。一个 $[k]$ 型罗马标号 $f$ 的取值属于 $\{0,\ldots,k+1\}$。设 $a(v)$ 表示取正标号的邻点个数，$s(v)=\sum_{u\in N[v]}f(u)$。定义要求}
\begin{equation}\label{c:local}
              f(v)< k \quad\Longrightarrow\quad s(v)\ge k+a(v).
\end{equation}
\Bi{Write $\ga(G)$ for the least total weight $W=\sum_v f(v)$. For $k=1$ and $2$ these are Roman and double Roman domination, respectively. In $\cyl$ the path gives $n$ successive layers of $m$ vertices. Consecutive cycles are joined by a matching of identical row indices. Throughout, $m\ge3$ and $n\ge1$. Set}%
{总权重 $W=\sum_v f(v)$ 的最小值记为 $\ga(G)$。当 $k=1,2$ 时，分别得到罗马支配与双罗马支配。在 $\cyl$ 中，沿路径依次排列 $n$ 个 $m$ 点环，相邻环的同行顶点用匹配边相连。全文假定 $m\ge3$ 且 $n\ge1$。令}
\[
         M=m(k+1),\qquad B=\left\lfloor\frac{nM}{5}\right\rfloor+1 .
\]
\Bi{Brezovnik and Žerovnik proved $\ga(\cyl)\ge B$ and asked for every triple giving equality \cite[Corollaries 3--4 and Section 5]{BZ}. The version matters here. We use the floor outside the entire quotient as in version 3. For constructive upper bounds see also \cite{Upper}.}%
{{\reftext Brezovnik} 和 {\reftext Žerovnik} 证明了 $\ga(\cyl)\ge B$，并提出确定全部取等三元组的问题，见文献~\cite[推论 3、4 及第 5 节]{BZ}。本文采用第 3 版中的式子，取整作用于整个商。相关构造上界亦见文献~\cite{Upper}。}
\begin{thm}\label{c:exact}
\Bi{The equality $\ga(\cyl)=B$ holds precisely for}%
{等式 $\ga(\cyl)=B$ 成立当且仅当}
\[
                (k,m,n)\in\{(1,3,1),(1,4,2)\}.
\]
\Bi{In particular $\ga(\cyl)\ge B+1$ for every $k\ge2$.}%
{特别地，所有 $k\ge2$ 均满足 $\ga(\cyl)\ge B+1$。}
\end{thm}
\begin{thm}\label{c:constants}
\Bi{In the inequality}%
{在不等式}
\begin{equation}\label{c:bound}
                    \ga(\cyl)\ \ge\ M\left(\frac n5+c\right)
\end{equation}
\Bi{the best constant valid for all $k,m,n$ is $1/10$. Over all $k,m$ and $n\ge3$ it is $6/55$.}%
{中，对全体 $k,m,n$ 成立的最大常数为 $1/10$。若 $k,m$ 任取并限制 $n\ge3$，最大常数为 $6/55$。}
\end{thm}
\Bi{For instance, double Roman domination at circumference ten costs at least $6n+4$ for $n\ge3$. The two constants measure a uniform improvement proportional to $M$. The exact excess over $B$ at each individual triple is a further problem.}%
{例如，周长为十、长度 $n\ge3$ 的圆柱图，其双罗马支配数至少为 $6n+4$。两个常数刻画的是与 $M$ 成正比的统一改进。逐一确定各三元组超过 $B$ 的精确差额仍是另一个问题。}

\section{\Bi{Keeping the deficit inside one cycle}{在同一个环上分配缺额}}\label{c:layers}
\Bi{Write $w_i$ for the weight in layer $i$ and set $w_0=w_{n+1}=0$.}%
{记第 $i$ 层的权重为 $w_i$，并令 $w_0=w_{n+1}=0$。}
\begin{lem}\label{c:cover}
\Bi{Every legal labeling satisfies}%
{每个合法标号都满足}
\begin{equation}\label{c:layer}
                   3w_i+w_{i-1}+w_{i+1}\ge M,\qquad 1\le i\le n .
\end{equation}
\end{lem}
\begin{prf}
\Bi{Call a vertex deficient if $s(v)<k+1$. Then $f(v)=k$ and all its neighbors have label zero. Indeed a smaller label would require at least one positive neighbor by \eqref{c:local}, and then $s(v)\ge k+1$. Thus each deficit is one.}%
{若 $s(v)<k+1$，称 $v$ 有缺额。此时必有 $f(v)=k$，且所有邻点均标零。事实上，若自身标号更小，由式~\eqref{c:local} 可知至少有一个正标号邻点，于是 $s(v)\ge k+1$。因此每个缺额都等于一。}

\Bi{In the global deficit argument of \cite[Corollary 3]{BZ} every neighbor participates. Here we charge one half to each of the two cycle neighbors only. A vertex so charged has label zero. If it has $t=1$ or $2$ deficient cycle neighbors, then $a(v)\ge\max(2,t)$, since a single neighbor of label $k$ would fall short. Its surplus $s(v)-(k+1)$ is at least $a(v)-1\ge t/2$. Thus each layer pays all its own deficits. Summing $s(v)$ over it gives the left side of \eqref{c:layer}, as required.}%
{文献~\cite[推论 3]{BZ} 的全图分摊使用每个邻点。这里仅让同一环上的两个邻点各承担一半。承担缺额的顶点标零。若其中有 $t=1$ 或 $2$ 个同环邻点有缺额，则 $a(v)\ge\max(2,t)$，因为只靠一个标 $k$ 的邻点无法满足要求。该点的余量 $s(v)-(k+1)$ 至少为 $a(v)-1\ge t/2$。于是每层的余量足以弥补本层的缺额。对该层的 $s(v)$ 求和即得式~\eqref{c:layer} 左端。}
\end{prf}

\Bi{Let $e_i=3w_i+w_{i-1}+w_{i+1}-M$, $E=\sum_i e_i$ and $D=5W-nM$. Summation gives}%
{记 $e_i=3w_i+w_{i-1}+w_{i+1}-M$，$E=\sum_i e_i$，$D=5W-nM$。求和得}
\begin{equation}\label{c:sum}
                         D=w_1+w_n+E .
\end{equation}
\Bi{For $n\ge2$, eliminating $w_2$ from the first two equations gives}%
{当 $n\ge2$ 时，由头两个等式消去 $w_2$，得到}
\begin{equation}\label{c:two}
             8w_1+E\ge 8w_1+e_2=2M+w_3+3e_1\ge 2M .
\end{equation}
\Bi{The reflected inequality holds at the other end. Adding them yields $2D\ge M$. For $n=1$ this follows from $3W\ge M$. In particular $D>0$, proving the integer bound.}%
{另一端有对称的不等式。相加可得 $2D\ge M$。若 $n=1$，则由 $3W\ge M$ 得到同一结论。特别地，$D>0$，从而推出整数下界。}

\section{\Bi{An integer obstruction at a tight end}{端层取等时的整数约束}}\label{c:rigid}
\begin{prf}[\Bi{Proof of Theorem~\ref{c:exact}}{定理~\ref{c:exact} 的证明}]
\Bi{It suffices to consider $W\le B$, so $D\le5$. We have $M\ge6$, and $M=7$ is impossible since both factors exceed one. For $n=1$, the inequalities $3W\ge M$ and $5W\le M+5$ give $M\le7$, hence $M=6$. For $n\ge2$, both end weights are at least two. In fact, if $w_1=0$, \eqref{c:two} gives $E\ge12$. If $w_1=1$ then $E\ge4$ and \eqref{c:sum} forces $w_n=0$, again impossible. The same reasoning applies from the right. Hence}%
{只须考虑 $W\le B$，此时 $D\le5$。我们有 $M\ge6$，又因两个因子都大于一，故 $M\ne7$。若 $n=1$，由 $3W\ge M$ 和 $5W\le M+5$ 得 $M\le7$，因此 $M=6$。若 $n\ge2$，两端的层权都至少为二。事实上，若 $w_1=0$，式~\eqref{c:two} 给出 $E\ge12$。若 $w_1=1$，则 $E\ge4$，由式~\eqref{c:sum} 知 $w_n=0$，同样不可能。另一端的论证相同。因此}
\[
                   E\le1,\qquad \min(w_1,w_n)=2 .
\]
\Bi{Apply \eqref{c:two} at an end of weight two to get $2M\le17$. Thus $M=6$ or $8$. When $n=2$, $W\ge4$ rules out $M=6$.}%
{在层权为二的一端应用式~\eqref{c:two} 得 $2M\le17$。因此 $M=6$ 或 $8$。当 $n=2$ 时，$W\ge4$ 排除了 $M=6$。}

\Bi{Suppose $n\ge3$. Since $e_1+e_n\le1$, reverse the path if necessary so that $e_1=0$. Then $w_1=2$ and $w_2=M-6$. If $M=6$, the second inequality forces $w_3\ge4$, contrary to $3w_3\le7$. If $M=8$, then $w_2=2$ and $w_3=e_2\le1$. A zero at $w_3$ requires $w_4\ge6$. A one requires $w_4\ge3$, hence $3w_4+w_3\ge10$. Both contradict $3w_4+w_3\le9$, which also holds at $n=3$ because $w_4=0$ and $w_3\le1$.}%
{设 $n\ge3$。由 $e_1+e_n\le1$，必要时反向排列各层，可设 $e_1=0$。于是 $w_1=2$，且 $w_2=M-6$。若 $M=6$，第二层的不等式迫使 $w_3\ge4$，与 $3w_3\le7$ 矛盾。若 $M=8$，则 $w_2=2$，$w_3=e_2\le1$。若 $w_3=0$，必须有 $w_4\ge6$。若 $w_3=1$，必须有 $w_4\ge3$，于是 $3w_4+w_3\ge10$。两种情形都违反 $3w_4+w_3\le9$。当 $n=3$ 时，该不等式也成立，因为 $w_4=0$ 且 $w_3\le1$。}

\Bi{The remaining factorizations give $k=1$ in both cases. One label two on the triangle gives weight two. On the square prism put a two in row zero of the first layer and row two of the second, with all other labels zero. Their closed neighborhoods partition the prism, giving weight four. These are precisely the required values of $B$.}%
{余下两种分解均给出 $k=1$。在三角形上仅有一点标二，总权重为二。在四棱柱上，第一层第零行与第二层第二行各标二，其余位置标零。这两个点的闭邻域将全图划分为两部分，总权重为四。两种权重都恰为相应的 $B$。}
\end{prf}

\begin{prf}[\Bi{Proof of Theorem~\ref{c:constants}}{定理~\ref{c:constants} 的证明}]
\Bi{The bound $2D\ge M$ is sharp on the square prism just exhibited. For $n=3$, eliminating the middle weight gives $21w_1=6M+8e_1-3e_2+e_3$. Reflection and \eqref{c:sum} give $21D\ge12M$. For $n\ge4$, one further elimination gives}%
{上述四棱柱使 $2D\ge M$ 取等。若 $n=3$，消去中间层权得 $21w_1=6M+8e_1-3e_2+e_3$。反向再算一次并使用式~\eqref{c:sum}，得 $21D\ge12M$。若 $n\ge4$，再消元一步便得}
\[
            55w_1=15M+w_5+21e_1-8e_2+3e_3-e_4\ge15M-9E .
\]
\Bi{Adding the two ends yields $55D\ge30M+37E$, so $11D\ge6M$. This proves the second bound for all $n\ge3$. To see optimality keep $n=4$ and take $k=11t+1$ for an integer $t\ge0$. Use the following labels in every row, from first to last layer,}%
{合并两端得到 $55D\ge30M+37E$，从而 $11D\ge6M$。这就证明了 $n\ge3$ 时的第二个下界。为证最优性，固定 $n=4$，取整数 $t\ge0$，令 $k=11t+1$。每一行从首层到末层均采用下列标号}
\[
                         (3t+1,\ 2t+1,\ 2t+1,\ 3t+1).
\]
\Bi{Every vertex satisfies $s(v)=k+a(v)$. Here $D=m(6t+12)$ and $M=m(11t+2)$, so $D/(5M)$ tends to $6/55$.}%
{每个顶点都满足 $s(v)=k+a(v)$。此时 $D=m(6t+12)$ 且 $M=m(11t+2)$，故 $D/(5M)$ 趋于 $6/55$。}
\end{prf}

\section{\Bi{The optimal coefficient at a prescribed length}{给定长度时的最优系数}}\label{c:frac}
\Bi{For a graph $X$, its fractional domination number $\gamma_f(X)$ is the minimum total mass of a nonnegative real function with mass at least one in each closed neighborhood.}%
{图 $X$ 的分数支配数 $\gamma_f(X)$ 是满足每个闭邻域内质量至少为一的非负实函数的最小总质量。}
\begin{prop}\label{c:general}
\Bi{Let $F$ be an $r$-regular graph on $m$ vertices, $r\ge2$, and let $H$ be any finite simple graph. For $X=F\prodg H$ one has}%
{设 $F$ 是有 $m$ 个顶点的 $r$ 正则图，$r\ge2$，$H$ 是任意有限简单图。令 $X=F\prodg H$，则}
\begin{equation}\label{c:fracbound}
         (k+1)\gamma_f(X)\le\ga(X)\le (k-1)\gamma_f(X)+2|V(X)|.
\end{equation}
\end{prop}
\begin{prf}
\Bi{In the copy of $F$ over $i\in V(H)$ distribute each unit deficit among its $r$ neighbors in that copy. A recipient with $t$ deficient neighbors in the copy has surplus at least $\max(2,t)-1\ge t/r$. The fiber weights therefore satisfy}%
{在 $i\in V(H)$ 对应的 $F$ 副本中，每个单位缺额由副本内的 $r$ 个邻点平摊。若某点在该副本内与 $t\ge1$ 个有缺额的点相邻，其余量至少为 $\max(2,t)-1\ge t/r$。因此各纤维权重满足}
\[
                 (r+1)w_i+\sum_{j\sim_H i} w_j\ge m(k+1).
\]
\Bi{Assigning $w_i/(m(k+1))$ to every vertex of this fiber gives a fractional dominating function of mass $W/(k+1)$. Conversely, take an optimal fractional function $x$ with all values at most one, truncating at one if needed. The labels $1+\lceil(k-1)x_v\rceil$ lie in the allowed range. Their closed sum is at least $1+\deg(v)+k-1$, proving legality and the upper estimate.}%
{给该纤维的每个顶点分配 $w_i/(m(k+1))$，即得总质量为 $W/(k+1)$ 的分数支配函数。反过来，取一个最优分数支配函数 $x$，超过一的值可截为一。取标号 $1+\lceil(k-1)x_v\rceil$，其取值在规定范围内。闭邻域上的和至少为 $1+\deg(v)+k-1$，故标号合法，且得所述上界。}
\end{prf}

\begin{cor}\label{c:profile}
\Bi{For fixed $n$ and even for any one fixed $m\ge3$, the largest $c$ in \eqref{c:bound} valid for every positive $k$ is}%
{固定 $n$，即使再任意固定一个 $m\ge3$，使式~\eqref{c:bound} 对所有正整数 $k$ 成立的最大 $c$ 也等于}
\begin{equation}\label{c:exactco}
       c_n=\frac{2(1-z)(1-z^n)}{25(1+z^{n+1})},\qquad z=\frac{-3+\sqrt5}{2}.
\end{equation}
\end{cor}
\begin{prf}
\Bi{On the two dummy layers set $x_0=x_{n+1}=0$ and on each physical layer set}%
{在两个虚拟层上令 $x_0=x_{n+1}=0$，在实际各层上令}
\[
 x_i=\frac{(1-z^i)(1-z^{n+1-i})}{5(1+z^{n+1})},\qquad 1\le i\le n.
\]
\Bi{These entries are positive. The equation $z^2+3z+1=0$ gives $3x_i+x_{i-1}+x_{i+1}=1$. Thus the function constant at $x_i$ in layer $i$ is fractionally feasible and optimal. Indeed, multiply any fractional cover inequalities by these entries and sum. Symmetry of the closed-neighborhood matrix leaves exactly the cost of the competing cover on the left and $m\sum_i x_i$ on the right. Summing the equations gives $5\sum_i x_i=n+2x_1$. Divide \eqref{c:fracbound} by $M$ and let $k$ increase to prove optimality.}%
{各项都为正。由 $z^2+3z+1=0$ 得 $3x_i+x_{i-1}+x_{i+1}=1$。故在第 $i$ 层恒取 $x_i$ 的函数是最优分数支配函数。事实上，以这些数为权对任意分数支配约束求和，闭邻域矩阵的对称性使左端恰为待比较的总质量，右端为 $m\sum_i x_i$。对上述方程求和得 $5\sum_i x_i=n+2x_1$。将式~\eqref{c:fracbound} 除以 $M$，再令 $k$ 趋向无穷即得最优性。}
\end{prf}

\begin{prop}\label{c:strict}
\Bi{For $n\ge3$ the inequality with $c=c_n$ is strict at every finite strength. For $n=2$ equality holds exactly when $4\mid m$.}%
{若 $n\ge3$，取 $c=c_n$ 时，任一有限强度下的不等式都是严格的。若 $n=2$，则恰在 $4\mid m$ 时取等。}
\end{prop}
\begin{prf}
\Bi{Equality forces every $e_i$ to vanish, since weighting \eqref{c:layer} by the positive $x_i$ gives $W-M\sum_i x_i=\sum_i x_i e_i$. A deficient vertex would have a neighbor in a different layer. That neighbor has label zero and, with $t$ deficient cycle neighbors, surplus at least $\max(2,t+1)-1>t/2$ for $t=0,1,2$. Its layer would have positive slack. Thus $s(v)=k+1$ everywhere. By \cite[Theorem 2]{BZ} this characterizes efficient cylinders. We give the short argument for the cases used here.}%
{用正权 $x_i$ 对式~\eqref{c:layer} 求和得 $W-M\sum_i x_i=\sum_i x_i e_i$，因此取等迫使每个 $e_i$ 为零。有缺额的顶点必有一个异层邻点。这个邻点标零，若其同环邻点中有 $t$ 个有缺额，则其余量至少为 $\max(2,t+1)-1>t/2$，其中 $t=0,1,2$。这将导致该层余量为正。因此处处有 $s(v)=k+1$。文献~\cite[定理 2]{BZ} 指出这刻画了具有有效支配集的圆柱图。下面直接证明此处所需的情形。}

\Bi{Every vertex has at most one positive neighbor, by \eqref{c:local} or by its own weight being at least $k$. A positive label below $k+1$ would therefore have a unique positive neighbor of complementary weight. A different neighbor of that second vertex must be zero, and would require a further positive neighbor, a contradiction. Thus all positive labels are $k+1$, and their closed neighborhoods partition the graph. Call these vertices centers.}%
{由式~\eqref{c:local} 或自身标号至少为 $k$ 可知，每个顶点至多有一个正标号邻点。若有正标号小于 $k+1$，它就有唯一一个正标号邻点，两者权重互补。后者的另一个邻点必标零，且须再有一个正标号邻点，矛盾。因此所有正标号均为 $k+1$，其闭邻域划分全图。称这些点为中心。}

\Bi{There must be a first-layer center, since otherwise the entire second layer consists of centers. In cyclic order the distances between successive first-layer centers are at least three, counting the entire cycle when there is just one. They are at most four, since a longer gap forces adjacent centers in the second layer. A gap of three leaves two consecutive rows between the centers. No second-layer center is possible in any row of the gap including its ends, since its first-layer vertex is already covered. The two middle vertices in layer two would then require adjacent centers in layer three, or be uncovered if $n=2$. Hence all gaps are four.}%
{首层必有中心，否则第二层全为中心。沿环依次相邻的首层中心之间的间距至少为三。若只有一个中心，间距按整个环长计算。间距至多为四，否则第二层会被迫出现相邻的中心。若间距为三，两个中心之间有连续两行。包括两端在内，这一段中各行的首层顶点均已覆盖，故对应的第二层顶点都不能是中心。这样第二层中间的两点就需要第三层有两个相邻的中心，若 $n=2$ 则它们无法被覆盖。因此间距全为四。}

\Bi{After a rotation the centers in layers one and two occupy rows $0$ and $2$ modulo four, respectively. This works for $n=2$. For $n\ge3$, the second layer is completely covered, so the third has no centers. Its rows zero and one modulo four would both need centers in the next layer, again impossible.}%
{旋转行号后，第一、二层的中心分别位于模四余零和余二的行。这在 $n=2$ 时给出所需构造。若 $n\ge3$，第二层已被全部覆盖，故第三层没有中心。第三层模四余零和余一的两行都要求下一层有中心，仍然不可能。}
\end{prf}

\section{\Bi{Verification and scope}{验证范围}}
\Bi{The Lean module \code{ExactResults.Cylinders} proves Theorem~\ref{c:exact} from \eqref{c:local}, including both constructions. It proves Theorem~\ref{c:constants} over the reals. For $c>6/55$ the four-layer test takes $t>12/(55c-6)$. For a proposed rational improvement $p/q$ a separate integer proof takes $t=12q+1$. Section~\ref{c:frac} has written proofs. The independent small-graph tests enumerate weights up to $B$ on 21 parameter triples. The proofs do not depend on these tests.}%
{Lean 模块 \code{ExactResults.Cylinders} 从式~\eqref{c:local} 出发证明定理~\ref{c:exact}，包括两个取等构造。定理~\ref{c:constants} 在实数域上完成形式化。对 $c>6/55$，四层检验取 $t>12/(55c-6)$。若候选改进为有理数 $p/q$，另有一份取 $t=12q+1$ 的整数证明。第~\ref{c:frac} 节给出书面证明。独立的小图测试对 21 组三元组枚举了不超过 $B$ 的权重。证明不依赖这些测试。}

\Disclosure
\begin{sources}
\bibitem{BZ} Simon Brezovnik and Janez Žerovnik.
Further results on $[k]$-Roman domination on cylindrical grids $\cyl$.
Version 3, 9 December 2026. \RefArxiv{2603.25191v3}.
\DOI{10.1007/s10100-026-01053-7}.
\bibitem{Upper} Simon Brezovnik and Janez Žerovnik.
Upper bounds for double Roman domination and $[k]$-Roman domination of cylindrical graphs $\cyl$.
\emph{Axioms} \textbf{15} (2026), 382.
\DOI{10.3390/axioms15050382}.
\end{sources}
\end{document}
