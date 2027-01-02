\def\VersionDate{2027-01-02}
\def\PaperName{Dyadic cells hit by moving semicircles with a prescribed error budget}
\def\DisplayTitle{Dyadic cells hit by moving semicircles\\with a prescribed error budget}
\def\ShortName{Moving semicircles and dyadic cells}
\def\FieldName{DYNAMICS AND COMBINATORICS}

\newcommand{\ind}{\mathbf{1}}
\begin{document}
\Front{At each of the first $L$ iterates of the doubling map, including time zero, prescribe a closed semicircle. We determine the maximum number of closed dyadic cells of length $2^{-L}$ containing a point that misses at most $r$ of the semicircles. The missed times may vary from cell to cell. The maximum is computable in $O(L^2)$ integer operations and grows as $2L^{r+1}/(r+1)!$ for fixed $r$. We bound the gain from exceptional branches in a binary tree and realize equality by pairing adjacent cells. Enlarging the first semicircle by one cell adds exactly one hit unless all cells can already be hit.}{doubling map, dyadic cells, binary trees, binomial coefficients\par
\smallskip\noindent\emph{2020 Mathematics Subject Classification.}\enspace 37E10, 05C05, 05A10}

\section{The extremal problem}
Let $Tx=2x\bmod 1$ on $\R/\Z$, with circumference one. We allow the full circle as a closed arc of length one. Choose a single list of closed arcs $I_0,\ldots,I_{L-1}$, where $L\ge1$. For an integer $r\ge0$ count a cell $C_k$ once if
\[
 C_k=[k2^{-L},(k+1)2^{-L}]\pmod 1,\quad 0\le k<2^L,\qquad
 \min_{x\in C_k}\sum_{i=0}^{L-1}\ind_{\{T^ix\notin I_i\}}\le r .
\]
One point must witness all the successes in its cell. A shared endpoint may witness two cells. Write $A(L,r)$ for the maximum count when the arcs are semicircles, and set $A(0,r)=1$. We also allow the wider range
\begin{equation}\label{width}
 0\le |I_i|<\tfrac12+2^{i-L},\qquad 0\le i<L .
\end{equation}

The following recursion processes the tests in reverse order. A unit represents two cells of the same minimum cost, the cost being the number of misses. After the last test start with $u^{(1)}_0=1$ and all other entries zero. At step $j=2,\ldots,L$, write $u=u^{(j-1)}$, take $u_{-1}=0$ and put
\begin{align}
 h_{j-1}&=\max\{k:u_k>0\},\quad
 K_j=\max\{0,r-\lfloor(L-j)/2\rfloor\},\quad a_j=\min\{h_{j-1},K_j\},\label{choice}\\
 u^{(j)}_k&=u_k+u_{k-1}+\ind_{\{k=a_j\}}-\ind_{\{k=a_j+1\}},
 \qquad k\ge0.\label{update}
\end{align}
\begin{thm}\label{exact}
Under \eqref{width} the largest possible count is
\begin{equation}\label{value}
 A(L,r)=2\sum_{k=0}^r u^{(L)}_k .
\end{equation}
A list of semicircles attains it. The recursion uses $O(L^2)$ integer operations.
\end{thm}
\begin{thm}\label{wider}
Replace only the first upper bound by $|I_0|<1/2+2^{1-L}$. The maximum is then $\min\{2^L,A(L,r)+1\}$. One can take $|I_0|=1/2+2^{-L}$ and all later arcs of length $1/2$.
\end{thm}

For instance, $A(4,1)=16$, whereas deleting one test in advance gives at most twelve hits. We justify this distinction in Section~\ref{counts}. The optimizing arcs may depend on the budget.

\subsection{Related questions}
Brown \cite[pp.~7--8, Definition~2.5 and Theorem~2.7]{Brown} counts complexity in a fixed flower with half-open $d$-adic intervals. The petals are closed. Her example for $[0,1/2]$ already gives the lower bound $2L$ for closed cells. Indeed $0$ and the points $2^{-s}$ for $1\le s\le L$ pass every test. The adjacent cells at grid vertices $0,1,2,4,\ldots,2^{L-1}$ have $2L$ distinct indices.

The dynamical balls of Rousseau, Varandas and Zhao \cite[Definitions~2.1--2.2]{RVZ} permit a sublinear number of errors relative to a reference orbit. Here the arc centers vary freely and the budget is arbitrary. Counting objects by errors also occurs in the covering games of Cooper and Ellis \cite[Section~2.1]{CE}. For semicircles the geometry imposes a specific constraint on how many branches can preserve the cost twice at a given step. This note gives a self-contained treatment of that optimization and its first width threshold from the project preprint \cite[Theorems~1.1--1.3]{AF}.

\section{A binary tree and its realization}
Rescale to $y=2^Lx$. The last $j$ tests have common period $2^j$. Give each unit interval $[k,k+1]$ the smallest number of those tests missed at a point of the interval. This minimum exists since the range is finite. Prepending a test doubles the period.

\begin{lem}\label{tree}
Start at level one with two nodes of cost zero. A node of cost $k$ has children of costs $k,k+1$, except that at most two nodes per level may have children of costs $k,k$. Under \eqref{width} some such tree has leaf costs bounded above by the actual cell costs under a bijection.
\end{lem}
\begin{prf}
At the first level reduce both costs to zero. Let the old period be $M=2^{j-1}$. Each cell has two lifts modulo $2M$. Both costs are at least the old minimum and a lift disjoint from the new arc pays at least one more. The new interval has a lift $[b,b+w]$ with $w<M+1$. Every cell meeting it has a representative with
\[
 \lceil b\rceil-1\le k\le\lceil b\rceil+M .
\]
Among these $M+2$ consecutive indices at most two residue classes modulo $M$ occur twice. Give those parents the exceptional split. For every other parent assign the more expensive child to a disjoint lift. This preserves the comparison at the next level even if the point giving the minimum changes.
\end{prf}

\begin{lem}\label{pairs}
At each step choose any occupied cost $a_j$ in \eqref{update}. Semicircles can realize exactly $u^{(j)}_k$ pairs of cost $k$ at every level. The cells of a pair meet at an even integer where both minima are attained.
\end{lem}
\begin{prf}
Pair $[c-1,c]$ with $[c,c+1]$ for even $c$, using periodic indices. Start with $[0,1]$ modulo two. Choose a common endpoint $c$ of cost $a_j$ and prepend $[c,c+M]$ modulo $2M$. The endpoints $c,c+M$ preserve the cost on all four adjacent cells. Other centers $c'$ are even and distinct from $c,c+M$ modulo $2M$, hence at least two units from either endpoint. One lift of $[c'-1,c'+1]$ lies wholly inside, the other wholly outside. All minima are still attained at the indicated centers. This gives \eqref{update}. Every occupied cost persists and the largest increases by at most one, so all costs from zero to the largest are available.
\end{prf}

\section{Why the choice is optimal}
Assign a nonnegative price $\lambda_j$ to each exceptional split producing level $j$. Starting with $V_L(k)=\ind_{\{k\le r\}}$, calculate backwards for $j=L,\ldots,2$ by
\begin{align}
 D_j(k)&=V_j(k)-V_j(k+1),\notag\\
 V_{j-1}(k)&=V_j(k)+V_j(k+1)+\max\{0,D_j(k)-\lambda_j\}.\label{potential}
\end{align}
The sum of the two child values is at most $V_{j-1}(k)$ for an ordinary split and at most $V_{j-1}(k)+\lambda_j$ for an exceptional split. Summing over the tree in Lemma~\ref{tree} gives the upper bound
\begin{equation}\label{dual}
 2V_1(0)+2\sum_{j=2}^L\lambda_j .
\end{equation}

\begin{lem}\label{compare}
For all nonnegative prices, $D_j(k)\ge0$. For integers $0\le x<y$ we have
\[
 x+y\le 2r-(L-j)\quad\Longrightarrow\quad D_j(x)\le D_j(y).
\]
\end{lem}
\begin{prf}
At $j=L$ this follows from $D_L(k)=\ind_{\{k=r\}}$. With $\psi(t)=\min(t,\lambda_j)$ and $\phi(t)=2t-\psi(t)$, subtraction gives
\[
 D_{j-1}(k)=\phi(D_j(k))+\psi(D_j(k+1)).
\]
Both functions are nondecreasing and preserve nonnegativity. Suppose $x+y\le2r-(L-j)-1$ and write $a,b,c,d$ for $D_j$ at $x,x+1,y,y+1$, respectively. Induction gives $a\le c$, $a\le d$ and $b\le c$, allowing $x+1=y$. If $b\le d$, monotonicity suffices. Otherwise $a\le d<b\le c$, so
\[
 \phi(c)-\phi(a)\ge c-a\ge b-d\ge \psi(b)-\psi(d).
\]
In either case $\phi(a)+\psi(b)\le\phi(c)+\psi(d)$.
\end{prf}

\begin{prf}[Proof of Theorem~\ref{exact}]
First compute \eqref{choice}--\eqref{update}. With those values of $h_{j-1}$ fixed, choose the prices backwards in \eqref{potential} by
\[
 \lambda_j=\max_{0\le k\le h_{j-1}}D_j(k).
\]
Although the prices use just one tree, \eqref{dual} still bounds all trees. We claim $D_j(a_j)=\lambda_j$. Put $p=L-j$. If $h_{j-1}\le K_j$, apply Lemma~\ref{compare} to successive indices up to $h_{j-1}$. Indeed $2K_j-1\le2r-p$ for $K_j>0$, and for $K_j=0$ there is just one index in this case.

If $h_{j-1}>K_j$, the chosen pair lies below the largest cost. Hence the largest cost increases by one while $K_j$ increases by at most one. The strict inequality persists to the end. On this final segment we prove backwards that
\begin{equation}\label{plain}
 D_j(k)=\binom{p}{r-k}\qquad(k\ge0),
\end{equation}
where out-of-range entries vanish. This holds at the terminal level. Given \eqref{plain}, symmetry and unimodality show that $K_j$ maximizes $D_j$ on all nonnegative indices, also when the maximum lies at zero. Thus $\lambda_j=D_j(K_j)$ is a global maximum. The last term of \eqref{potential} vanishes identically, and Pascal's identity gives \eqref{plain} one level earlier.

Every occupied parent has $D_j(k)\le\lambda_j$, with equality at the chosen pair. Each ordinary split therefore attains its bound and the two exceptional splits attain theirs. Lemma~\ref{pairs} realizes this tree, proving \eqref{value}. At level $j$ there are at most $j$ entries summing to $2^{j-1}$, so computing the vectors requires $O(L^2)$ integer operations.
\end{prf}

\section{Counting the hits}\label{counts}
\begin{cor}\label{small}
For the choices in \eqref{choice},
\begin{equation}\label{sum}
 \frac{A(L,r)}2=\sum_{k=0}^r\binom{L-1}{k}
                +\sum_{j=2}^L\binom{L-j}{r-a_j}.
\end{equation}
If $L\ge2r+2$, the column $r-a_j$ in every summand may be replaced by $\min\{r,\lfloor(L-j)/2\rfloor\}$. Consequently $A(L,0)=2L$ for $L\ge1$, $A(L,1)=L(L-1)+4$ for $L\ge4$, and for every fixed $r$
\[
 A(L,r)=\frac{2L^{r+1}}{(r+1)!}+O_r(L^r).
\]
\end{cor}
\begin{prf}
For $P_j(X)=\sum_{k\ge0}u^{(j)}_kX^k$ the recursion reads
\[
 P_1=1,\qquad P_j=(1+X)P_{j-1}+(1-X)X^{a_j}.
\]
Expand and take the coefficient of $X^r$ in $P_L/(1-X)$ to obtain \eqref{sum}. The largest cost can fail to increase only when the sole pair at that cost is selected. There are then at least two pairs at this cost, so the next step must increase the maximum. Thus $h_{j-1}\ge\lfloor(j-2)/2\rfloor$.

Write $p=L-j$. For $L\ge2r+2$ we have $r-h_{j-1}\le\lceil p/2\rceil$. The column $r-a_j$ is the larger of $r-h_{j-1}$ and $\min\{r,\lfloor p/2\rfloor\}$. A change can therefore only exchange the equal middle entries of an odd row. Conversely, for $2\le L<2r+2$, take $j=2$ for even $L$ and $j=3$ for odd $L$. Then $p$ is even, $h_{j-1}=0$ and $r>p/2$. The replacement strictly increases that term and cannot decrease any other.

The case $r=0$ follows directly. For $r=1$ and $L\ge4$ the right side of \eqref{sum} is $L+2+\sum_{p=2}^{L-2}p$. For fixed $r$ and large $L$, the second sum differs from $\sum_{p=0}^{L-2}\binom pr=\binom{L-1}{r+1}$ only in rows $p<2r$. This proves the asymptotic formula.
\end{prf}

For example, at $L=8,r=4$ the replacement gives $284$ in place of $254$. Even truncating at $256$ loses the distinction between hitting every cell and missing two.

At $L=4$ a prescribed omission gives at most twelve hits. Indeed, a nonempty suffix of $s$ tests with no misses hits at most $2s$ cells. Omitting a test doubles the current count, and prepending each earlier required test adds at most two by Lemma~\ref{tree}. Thus omitting time $i=0,1,2$ gives at most $4(3-i)+2i$, and omitting time three leaves at most $2+3\cdot2=8$. Twelve are attained by omitting time zero and using an optimal three-test suffix.

Allowing a separate miss in each cell gives sixteen hits. No one list also attains eight perfect hits. In fact, if the sum of cell costs at period $M$ is $S$, the next sum is at least $2S+M-2$ by the lift argument. At period sixteen the sum is at least ten, whereas eight perfect hits and sixteen hits at budget one would force a sum of at most eight.

\section{The first change in width}
To gain a single cell we need a witness at an odd grid vertex as well as the even vertices used in Lemma~\ref{pairs}.

\begin{lem}\label{triple}
For any sequence of occupied choices in \eqref{update}, the centers in Lemma~\ref{pairs} can be chosen with the following property at every level. For each cost $k$ occurring on at least two pairs, there are consecutive even centers $c,c+2$ of cost $k$ such that all three points $c,c+1,c+2$ miss exactly $k$ tests.
\end{lem}
\begin{prf}
The first vectors are $(1),(2),(3,1)$. At level two the points $0,1,2$ work. Every cost below the largest has at least three pairs from level three on. Indeed no multiplicity decreases, and when a positive largest cost $m$ is overtaken its new multiplicity is at least $u_m+u_{m-1}-1\ge3$.

Each old triple has a lift entirely in the new closed semicircle, since its ends are consecutive even integers and the boundary vertices are even. If the selected center avoids both ends modulo the old period, the other lift lies entirely outside and supplies a triple one cost higher. The same argument works across the seam by lifting to the real line.

Only costs newly reaching two pairs need attention. If the new cost $m+1$ has at least two pairs, use a triple at the old maximum $m$. If the selected cost is $m$, there must have been at least three pairs there, so one can avoid both ends. Otherwise avoidance is automatic. The other possibility is that $m>0$ had just one pair. Then $m+1$ has at most one and only $m$ needs a triple. Lift one from $m-1$, where at least three pairs allow the same avoidance. These two requirements cannot arise together.
\end{prf}

\begin{prf}[Proof of Theorem~\ref{wider}]
For $L\le2$ all cells can already be hit. For $L\ge3$ put $M=2^{L-1}$. The first interval now has width less than $M+2$ in grid units, so at most $M+3$ consecutive indices meet it in a lift. At most three parents can split exceptionally in the final step. Using the previous prices increases the upper bound \eqref{dual} by at most $\lambda_L\le1$.

If all cells are already hit, enlarge the first arc. Otherwise the optimal recursion just before step $L$ has at least two pairs of cost $r$. A top below $r$ would give full coverage, as would a unique pair at a top equal to $r$, since $K_L=r$. If the top exceeds $r$, cost $r$ has at least three pairs. In each remaining case $a_L=r$.

Use the triple $c,c+1,c+2$ of Lemma~\ref{triple} at cost $r$ and prepend $[c,c+M]$. The cell $[c+M+1,c+M+2]$ has suffix cost $r$ and is disjoint from this first arc. Extending the arc to $c+M+1$ lets its left endpoint pass, so the cell is newly hit. No previous hit is lost.
\end{prf}

Thus a common upper bound $1/2+2^{-L}$ on all lengths, with equality allowed, gives the same one-cell increment up to saturation. For $i>0$ this bound is still strictly below the limit in \eqref{width}. A new hit may consist of just an endpoint. No assertion is made about positive length within a hit cell.

\section{Scope and verification}
The mixed-base problem and the asymptotic threshold for hitting every cell are treated separately in \cite{AF}. In the archived Lean sources, \code{TolerantArcs.maximum} proves the bound and attainment in Theorem~\ref{exact} with the parameter $L-1$. The formal recursion lists pairs individually. \code{Binomial} treats the finite sum via an equivalent choice rule, its middle-column simplification and the one-miss formula. \code{ArcBoundary} covers the zero-budget threshold for $L\ge3$. The operation count, fixed-budget asymptotic and general three-point construction have written proofs.

\Disclosure
\begin{sources}
\bibitem{AF} Arithmetic and Fractals.
How many cells can moving semicircles hit?
\href{https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.4.0/papers/arcs/en.pdf}{Project preprint, version 0.4.0}, 27 December 2026.
\bibitem{Brown} Margaret Brown.
Expanding maps on flowers, interval exchange transformations, and ergodic optimization.
Preprint (2026). \RefArxiv{2605.06962v1}.
\bibitem{CE} Joshua N. Cooper and Robert B. Ellis.
Linearly bounded liars, adaptive covering codes, and deterministic random walks.
\emph{Journal of Combinatorics} \textbf{1} (2010), 307--334.
\RefArxiv{0909.0029v1}.
\bibitem{RVZ} Jérôme Rousseau, Paulo Varandas, and Yun Zhao.
Entropy formulas for dynamical systems with mistakes.
\emph{Discrete and Continuous Dynamical Systems} \textbf{32} (2012), 4391--4407.
\RefArxiv{1011.1115v1}.
\end{sources}
\end{document}
