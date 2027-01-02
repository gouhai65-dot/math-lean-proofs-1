\def\VersionDate{2027-01-02}
\def\PaperName{Sharp boundary terms for Roman domination on cylindrical grids}
\def\DisplayTitle{Sharp boundary terms for\\Roman domination on cylindrical grids}
\def\ShortName{Roman domination on cylindrical grids}
\def\FieldName{GRAPH THEORY}
\newcommand{\cy}{C_m\mathbin{\square}P_n}
\newcommand{\gam}{\gamma_{[kR]}}
\newcommand{\BZ}{Brezovnik and Žerovnik}
\begin{document}
\Front{For $[k]$-Roman domination on $\cy$, the minimum weight equals
$\lfloor (k+1)mn/5\rfloor+1$ precisely for $(k,m,n)=(1,3,1)$ and $(1,4,2)$.
This answers a question of Brezovnik and Žerovnik.
We determine the largest correction $c$ in the bound $(k+1)m(n/5+c)$.
It is $1/10$ over all lengths and $6/55$ over lengths at least three.
Charging each deficit to the same cycle gives an integer inequality in each layer.
Positive weights for these inequalities yield the optimal correction at every fixed length.}{Roman domination, Cartesian products, sharp bounds, fractional domination\par
\noindent{\emph{2020 Mathematics Subject Classification.}}\enspace 05C69, 05C76}

\section{The two boundary questions}
The cylinder $\cy$ consists of $n\ge1$ consecutive copies of a simple cycle of length $m\ge3$, with a matching between equal rows in consecutive cycles. Let $k\ge1$ be an integer. A $[k]$-Roman labeling assigns each vertex a value in $\{0,\ldots,k+1\}$. Write $s(v)$ for the sum of the labels in the closed neighborhood of $v$ and $a(v)$ for the number of its neighbors with positive label. The rule is
\begin{equation}\label{local}
  f(v)<k\quad\Longrightarrow\quad s(v)\ge k+a(v).
\end{equation}
The minimum total weight $W=\sum_v f(v)$ is denoted by $\gam(\cy)$. The cases $k=1$ and $k=2$ give Roman and double Roman domination. Set
\[
  M=m(k+1),\qquad B=\left\lfloor\frac{nM}{5}\right\rfloor+1 .
\]
\BZ proved the density bound $nM/5$ in \cite[Corollary~10]{Lower}, then its strict form and the resulting integer lower bound $B$ in \cite[Corollaries~3 and~4]{Further}. They asked when $B$ is attained \cite[Section~5]{Further}. The endpoints of the path are crucial here. Even on a cylinder whose closed neighborhoods can all have weight $k+1$, the total can exceed $B$. For example, at $(k,m,n)=(1,8,2)$ the minimum is $8$ by \cite[Corollary~8]{Lower}, whereas $B=7$.
\begin{thm}\label{equal}
For every positive $k,n$ and every $m\ge3$,
\[
 \gam(\cy)=B\quad\Longleftrightarrow\quad
 (k,m,n)\in\{(1,3,1),(1,4,2)\}.
\]
\end{thm}
\begin{thm}\label{uniform}
The largest real $c$ for which
\begin{equation}\label{bound}
 \gam(\cy)\ge M\left(\frac n5+c\right)
\end{equation}
holds for all triples is $1/10$. If $n\ge3$, the largest such $c$ is $6/55$.
\end{thm}
Theorem~\ref{equal} gives $\gam\ge B+1$ for $k\ge2$. Theorem~\ref{uniform} can give more. For double Roman domination with $m=10$ and $n\ge3$, it gives $\gam\ge6n+4$ after rounding up. Both results were stated in the project preprint \cite{First}. This revision derives the two constants together by minimizing the fixed-length correction.

\section{A local budget for each cycle}
Let $w_i$ be the total weight in layer $i$, with $w_0=w_{n+1}=0$.
\begin{lem}\label{cover}
For every legal labeling and every $1\le i\le n$,
\begin{equation}\label{layer}
  w_{i-1}+3w_i+w_{i+1}\ge M .
\end{equation}
\end{lem}
\begin{prf}
A vertex with $s(v)<k+1$ must have label $k$ and all its neighbors must have label zero. Indeed, a smaller label needs at least one positive neighbor by \eqref{local}, which forces $s(v)\ge k+1$. Each deficit is therefore one.

The global count in \cite[proof of Corollary~3]{Further} distributes this deficit among all neighbors. Here we assign one half to each of the two neighbors on the same cycle. A vertex receiving $t$ half-charges, $t\in\{1,2\}$, has label zero. It needs at least two positive neighbors, since a single neighbor of label $k$ cannot meet \eqref{local}. Its surplus $s(v)-(k+1)$ is thus at least $1\ge t/2$. Each cycle pays all its own deficits. Summing $s(v)$ over that cycle proves \eqref{layer}.
\end{prf}

Define the nonnegative integers $e_i=w_{i-1}+3w_i+w_{i+1}-M$ and $E=\sum_i e_i$. Summing gives
\begin{equation}\label{budget}
  D:=5W-nM=w_1+w_n+E .
\end{equation}
For $n\ge2$ the first two equations also give
\begin{equation}\label{pair}
  8w_1+E\ge 8w_1+e_2=2M+w_3+3e_1\ge 2M .
\end{equation}
Together with the reflected inequality this gives $8D\ge4M+6E$. For $n=1$ use $3W\ge M$ to get $D\ge2M/3$. In particular, $D>0$ and every legal weight is at least $B$.

\section{Equality after rounding}
\begin{prf}[Proof of Theorem~\ref{equal}]
Suppose $W\le B$. Then $D\le5$. Since $M=m(k+1)$ is composite and at least six, the one-layer bound gives $M=6$ if $n=1$. For $n\ge2$, \eqref{pair} rules out an end weight of zero since $E\le5$. An end of weight one needs $E\ge4$, leaving zero at the other end by \eqref{budget}. Thus both end weights are at least two, the smaller equals two and $E\le1$. Applying \eqref{pair} at the smaller end gives $2M\le17$, leaving $M=6$ or $8$. For $n=2$ the weight is at least four, so $M=6$ is impossible.

If $n\ge3$, one end has zero slack. Start there, so $3w_1+w_2=M$. Then $w_1=2$ and $w_2=M-6$. For $M=6$ the second layer requires $w_3\ge4$, contradicting $3w_3\le M+E\le7$. For $M=8$ we obtain $w_2=2$ and $w_3=e_2\in\{0,1\}$. Hence
\[
  w_4\ge 6-3w_3,\qquad
  3w_4+w_3\ge18-8w_3\ge10 .
\]
This contradicts $w_4=0$ when $n=3$ and $3w_4+w_3\le9$ when $n\ge4$.

The remaining pairs $(M,n)$ are $(6,1)$ and $(8,2)$, each forcing $k=1$. Label one vertex of the triangle by two. On the square prism assign label two to a vertex in the first layer and to the vertex in the opposite row of the second layer. In both cases put zero elsewhere. Every zero has a neighbor labeled two, and the weights two and four are exactly $B$.
\end{prf}

\section{Optimizing the boundary term}
\begin{prop}\label{profile}
For fixed $n$, even with any one $m\ge3$ fixed, the largest constant in \eqref{bound} valid for every $k\ge1$ is
\begin{equation}\label{cn}
 c_n=\frac{2(1-z)(1-z^n)}{25(1+z^{n+1})},
 \qquad z=\frac{-3+\sqrt5}{2}.
\end{equation}
\end{prop}
\begin{prf}
The symmetric tridiagonal matrix of \eqref{layer} admits a positive vector sent to the vector of ones. Indeed, set
\[
 x_i=\frac{(1-z^i)(1-z^{n+1-i})}{5(1+z^{n+1})},\qquad 0\le i\le n+1 .
\]
Since $-1<z<0$, the endpoints are zero and the other entries are positive. The identity $z^2+3z+1=0$ gives $x_{i-1}+3x_i+x_{i+1}=1$ on the physical layers. Thus $x_i\le1/3$ and, by summation and reflection, $5\sum_{i=1}^n x_i=n+2x_1$. Multiplying each layer equation by $x_i$ and collecting the coefficients of $w_i$ now yields
\begin{equation}\label{identity}
 W=M\sum_{i=1}^n x_i+\sum_{i=1}^n e_ix_i
   \ge M\left(\frac n5+\frac{2x_1}{5}\right).
\end{equation}
To see why $2x_1/5=c_n$ cannot be increased, give every vertex of layer $i$ the positive label $1+\lceil(k-1)x_i\rceil\le k$. Each vertex $v$ has $a(v)=\deg(v)$. Its closed sum is at least $1+\deg(v)+(k-1)=k+a(v)$ by the equation for $x$. The weight divided by $M$ lies between $\sum_i x_i$ and
\[
 \frac{k-1}{k+1}\sum_{i=1}^n x_i+\frac{2n}{k+1}.
\]
Both bounds have the same limit as $k\to\infty$.
\end{prf}

\begin{prf}[Proof of Theorem~\ref{uniform}]
Put $t=-z\in(0,1)$. Apart from a positive factor independent of $n$, the expression \eqref{cn} equals $h(z^n)$, where
\[
 h(y)=\frac{1-y}{1-ty},
 \qquad h'(y)=\frac{t-1}{(1-ty)^2}<0\qquad (-1<y<1).
\]
For $n\ge L$ with $L$ a positive integer, the largest $z^n$ occurs at the first even $n\ge L$. Taking $L=1$ and $3$ gives the two minima $c_2=1/10$ and $c_4=6/55$. In the latter case $(x_1,x_2,x_3,x_4)=(3,2,2,3)/11$. For $k=11u+1$ with $u$ a nonnegative integer the construction reads
\[
 (3u+1,\ 2u+1,\ 2u+1,\ 3u+1).
\]
Here $W/M-4/5=(6u+12)/(55u+10)$ tends to $6/55$. The square prism in Theorem~\ref{equal} attains $1/10$.
\end{prf}

\begin{cor}\label{strict}
At any finite $k$, equality in \eqref{bound} with $c=c_n$ is impossible for $n\ge3$. For $n=2$ it holds exactly when $4\mid m$.
\end{cor}
\begin{prf}
For $n\ge2$, equality forces all $e_i=0$ by \eqref{identity}. If a deficient vertex existed, one of its neighbors in an adjacent layer would have label zero. With $j$ deficient neighbors on its own cycle, that neighbor would have surplus at least $\max(2,j+1)-1>j/2$ for $0\le j\le2$. This would leave a positive slack in that layer. Hence no vertex is deficient, and every closed sum is exactly $k+1$. By \cite[Theorem~2]{Further} this is possible for $n\ge2$ exactly when $n=2$ and $4\mid m$. Conversely, such a labeling has zero slack everywhere, which gives equality.
\end{prf}

\section{Scope and verification}
The constant $6/55$ is uniform in the strength. Its limiting example varies $k$, leaving open the best bound when, for instance, $k=2$ is fixed. The exact excess $\gam(\cy)-B$ for each triple, also asked for in \cite[Section~5]{Further}, remains undetermined in general.

The original Lean source proves Lemma~\ref{cover} and Theorem~\ref{equal} from the local rule in \code{layer_cover} and \code{sharp_iff}. The declarations \code{best_uniform} and \code{best_longer} prove Theorem~\ref{uniform} over the reals by eliminating the first few layers at each end. Proposition~\ref{profile}, the minimization argument and Corollary~\ref{strict} have written proofs. The supplementary script \code{cylinder_certificate.py} independently enumerates the layer transitions allowed by $D\le5$ for $M=6,8,9,10$. The proofs above require no computation.

\Disclosure
\begin{sources}
\bibitem{First} Arithmetic and Fractals.
When is the integer bound for Roman domination on cylinders sharp?
Project preprint, version 0.10.0, 28 December 2026.
\bibitem{Lower} Simon Brezovnik and Janez Žerovnik.
$[k]$-Roman domination on cylindrical grids $\cy$.
Version 2, 24 September 2026. \RefArxiv{2603.02831v2}.
\bibitem{Further} Simon Brezovnik and Janez Žerovnik.
Further results on $[k]$-Roman domination on cylindrical grids $\cy$.
Version 3, 9 December 2026. \RefArxiv{2603.25191v3}.
\end{sources}
\end{document}
