\def\VersionDate{2026-12-27}
\def\PaperName{\Bi{An isolated exponent for rational approximation to moving targets}{移动目标有理逼近中的孤立指数}}
\ifzh\else\def\DisplayTitle{An isolated exponent for rational\\approximation to moving targets}\fi
\def\ShortName{\Bi{Rational approximation to moving targets}{移动目标的有理逼近}}
\def\FieldName{\Bi{DIOPHANTINE APPROXIMATION}{丢番图逼近}}
\newcommand{\Jset}{\mathcal J}
\newcommand{\Rset}{\mathcal R}
\newcommand{\Sp}{\mathcal S}
\newcommand{\Ex}{\mathcal P}
\newcommand{\EE}{\mathbb E}
\newcommand{\Cstar}{C_*}
\newcommand{\Czero}{C_0}
\newcommand{\Tfour}{A_4}
\newcommand{\tfr}{\tfrac}

\begin{document}
\Front{\Bi{Consider two real sequences tending to $1\pm\sqrt2$ with a prescribed expansion through order $n^{-3}$. We ask how closely a reduced fraction of height $H$ can approximate either term at an integer index $n$. For $H=O(n)$ the possible limiting exponents form $[0,4]\cup\{14/3\}$. Exactly two Pell families account for the isolated exponent. We find the least constant $C$ that admits it under $H\le Cn^{3/4}$ and show that the same exponent occurs at this least constant. Varying the third-order coefficients at this scale, we find that only the one at $1-\sqrt2$ controls the isolated point. For the original targets the exponent classification is elementary when $H=o(n)$. Siegel's theorem extends the result to linear height and gives a closure formula for the limits at exponent four. We also determine the transition at square-root height and exhibit the target sequences in the continued fraction for the arctangent.}%
{考察两列趋于 $1\pm\sqrt2$ 的实数，规定其渐近展开到 $n^{-3}$ 项。对整数下标 $n$，高度为 $H$ 的既约分数能多接近这两列中的一项？在 $H=O(n)$ 下，逼近指数的全部极限组成 $[0,4]\cup\{14/3\}$。孤立指数恰由两个 Pell 族给出。我们求出限制 $H\le Cn^{3/4}$ 时允许这一指数出现的最小常数 $C$，并证明取这个最小常数时孤立指数仍可达到。若只改变两列的三阶系数，在这一高度下孤立点能否出现仅取决于趋于 $1-\sqrt2$ 的一列。对原目标，$H=o(n)$ 下的指数分类有初等证明。利用 Siegel 定理，可把结论推广到线性高度，并给出指数为四时归一化极限集的闭包公式。我们还确定了平方根高度处的转变，展示了反正切连分数中的一对具体目标。}}%
{\Bi{moving targets, rational approximation, Pell equations, integral points, continued fractions}%
{移动目标，有理逼近，Pell 方程，整点，连分数}}

\section{\Bi{Two height thresholds}{两个高度阈值}}\label{q:intro}

\Bi{A fixed quadratic irrational has approximation exponent two. If we move it by a distance of order $1/n$, a fraction of height comparable to $\sqrt n$ can cancel this displacement. Can a second cancellation occur at greater heights? For the two sequences below the next opportunity is at height of order $n^{3/4}$. It gives just one new exponent, separated by a gap from all the others.}%
{固定二次无理数的逼近指数是二。若把它移动约 $1/n$ 的距离，高度与 $\sqrt n$ 同阶的分数就有可能抵消这段位移。在更大的高度上，还能出现第二次抵消吗？对下述两列数，下一次机会出现在高度与 $n^{3/4}$ 同阶时。它只产生一个新指数，与其余指数之间有一段空隙。}

\Bi{Write}%
{记}
\[
 \lambda=1+\sqrt2,\qquad \mu=1-\sqrt2,\qquad
 D(x)=x^2-2x-1,\qquad M(x)=-\frac{x+1}{D(x)}.
\]
\Bi{Let $\ell$ denote either root of $D$, with $\ell'$ the other root. Set}%
{令 $\ell$ 表示 $D$ 的任一根，$\ell'$ 表示另一根。置}
\begin{equation}\label{q:constants}
 c_\ell=\frac{3-\ell}4,\qquad \kappa_\ell=\max(1,|\ell|),\qquad
 B=1+\frac1{\sqrt2},\qquad \Czero=\sqrt B,\qquad \Cstar=2^{1/8}\sqrt B .
\end{equation}
\Bi{We take two real targets $X_{\ell,n}$ with positive integer index $n$. Our only assumptions on them are}%
{取两列实目标 $X_{\ell,n}$，下标 $n$ 为正整数。对它们只作如下假设}
\begin{equation}\label{q:targets}
  X_{\ell,n}\longrightarrow\ell,\qquad
  M(X_{\ell,n})= n+c_\ell+\frac1{8n}+O(n^{-2}).
\end{equation}
\Bi{As $1/M$ has a simple zero at $\ell$, this fixes $X_{\ell,n}$ up to $O(n^{-4})$. For instance, one may set the remainder in \eqref{q:targets} to zero and invert near each root. Section~\ref{q:rec} gives a second example using ratios of moments.}%
{由于 $1/M$ 在 $\ell$ 处有单零点，该条件确定 $X_{\ell,n}$ 到 $O(n^{-4})$。例如，可令 \eqref{q:targets} 的余项为零，在两根附近分别求逆。第~\ref{q:rec} 节用矩的比值给出另一个例子。}

\Bi{For coprime integers $p,q$ with $q>0$ let $x=p/q$, $H=\max(|p|,q)$ and $h=\log H$. We use the following normalization with any positive weights $w_n\to\lambda$}%
{对互素整数 $p,q$ 且 $q>0$，置 $x=p/q$，$H=\max(|p|,q)$，$h=\log H$。取任意趋于 $\lambda$ 的正权 $w_n$，作如下归一化}
\begin{equation}\label{q:E}
 E=E_n(p,q)=\left|\log\left(w_n
       \frac{|x-X_{\mu,n}|}{|x-X_{\lambda,n}|}\right)\right|.
\end{equation}
\Bi{All logarithms are natural. We work at sufficiently large $n$ so the targets are distinct, and put $E=+\infty$ at a coincidence with either target. If $x\to\ell$, then}%
{对数均取自然底。只考虑充分大的 $n$，此时两目标互异。若分数恰好等于某一目标，约定 $E=+\infty$。当 $x\to\ell$ 时，}
\begin{equation}\label{q:dist}
 \ee^{-E}=(1+o(1))\frac{|x-X_{\ell,n}|}{2\sqrt2\,|\ell|}.
\end{equation}
\Bi{Indeed $|\mu|=1/\lambda$ and the other distance tends to $2\sqrt2$. Away from both roots $E$ is bounded, even as $|x|\to\infty$. Thus positive limits of $E/h$ are precisely the positive approximation exponents measured by the distance to the nearer target. The normalization also keeps track of the leading constants and has a direct recurrence interpretation.}%
{这是因为 $|\mu|=1/\lambda$，而另一距离趋于 $2\sqrt2$。远离两根时，即使 $|x|\to\infty$，$E$ 也有界。因此 $E/h$ 的正极限恰是用到较近目标的距离衡量的正逼近指数。这个归一化还保留了首项常数，并有直接的递推解释。}

\Bi{All limit sets range over sequences of triples $(n,p,q)$ with $n,H\to\infty$. The fraction may vary freely with the index. A height condition need only hold eventually. For $C,\alpha>0$ let $\Sp_\alpha(C)$ be the set of limits of $E/h$ subject to $H\le C n^\alpha$, allowing $+\infty$.}%
{下文各极限集均取遍满足 $n,H\to\infty$ 的三元组序列 $(n,p,q)$。分数可随下标自由变化，高度条件只需最终成立。对 $C,\alpha>0$，记 $\Sp_\alpha(C)$ 为 $H\le C n^\alpha$ 下 $E/h$ 的全部极限，允许 $+\infty$。}

\begin{thm}\label{q:main}
\Bi{For every $C>0$ one has}%
{对每个 $C>0$ 都有}
\begin{align}
 \Sp_{1/2}(C)&=
 \begin{cases}
  [0,2] & C<\Czero,\\
  [0,4] & C\ge\Czero,
 \end{cases}
 &
 \Sp_{3/4}(C)&=
 \begin{cases}
  [0,4] & C<\Cstar,\\
  [0,4]\cup\{14/3\} & C\ge\Cstar.
 \end{cases}\label{q:sets}
\end{align}
\Bi{On each of the intervening ranges the set is independent of $C$}%
{其余各段的极限集与 $C$ 无关}
\[
 \Sp_\alpha(C)=
 \begin{cases}
  [0,2] & 0<\alpha<1/2,\\
  [0,4] & 1/2<\alpha<3/4,\\
  [0,4]\cup\{14/3\} & 3/4<\alpha\le1 .
 \end{cases}
\]
\Bi{The proofs for all $\alpha<1$ are elementary.}%
{对所有 $\alpha<1$，证明均为初等的。}
\end{thm}

\Bi{Here are the fractions responsible for the isolated point. For $d=1,2,\ldots$ define $J,Q$ by}%
{以下给出产生孤立点的分数。取 $d=1,2,\ldots$，用下式定义 $J,Q$}
\[
 T=J+Q\sqrt2=\lambda^{2d+1}.
\]
\Bi{For $\nu\in\{1,2\}$ let $\Ex_\nu$ consist of the triples given by}%
{对 $\nu\in\{1,2\}$，用下式定义三元组族 $\Ex_\nu$}
\begin{equation}\label{q:families}
 \delta=(-1)^{d+\nu-1},\qquad n=Q(J-\delta),\qquad
 (p-q)+q\sqrt2=\sqrt{\nu/2}\ \frac{T+\delta}{\lambda^{3d+2}} .
\end{equation}
\Bi{The last identity specifies the two rational coefficients of $1,\sqrt2$. We prove below that $p,q$ are coprime integers with $q>0$. In particular $\Ex_1$ starts with $(40,-9,22)$ and $\Ex_2$ with $(30,-11,27)$.}%
{最后一个恒等式按 $1,\sqrt2$ 的有理系数确定 $p,q$。下文将证明 $p,q$ 为互素整数且 $q>0$。特别地，$\Ex_1$ 和 $\Ex_2$ 的第一项分别为 $(40,-9,22)$ 和 $(30,-11,27)$。}

\begin{thm}\label{q:sharp}
\Bi{Suppose $H=O(n)$. Outside $\Ex_1\cup\Ex_2$ one has the sharp bound}%
{设 $H=O(n)$。在 $\Ex_1\cup\Ex_2$ 以外，有最优界}
\begin{equation}\label{q:ordinary}
 \limsup(E-4h)\le \Tfour,\qquad \Tfour=\log\big(32(\sqrt2-1)\big).
\end{equation}
\Bi{It is attained already with $H\le\Czero\sqrt n$. Along $\Ex_\nu$ we have $p/q\to\mu$ and}%
{该界在 $H\le\Czero\sqrt n$ 下即可达到。沿 $\Ex_\nu$ 有 $p/q\to\mu$，且}
\begin{align}
 \frac H{n^{3/4}}&=\sqrt{\nu}\,\Cstar\left(1+\frac{\delta}{4J}+\frac{8\sqrt2+1}{32J^2}+o(J^{-2})\right),\label{q:Hexp}\\
 E-\tfr{14}3 h&\longrightarrow
 \log\left[16\left(\frac{\sqrt2}{\nu B}\right)^{7/3}\right].\label{q:Eexp}
\end{align}
\Bi{Thus every sequence with $E-4h\to+\infty$ eventually lies in these families. Under $H\le Cn^{3/4}$ the finite limits of $E-\tfr{14}3h$ are exactly the values in \eqref{q:Eexp} with $\sqrt{\nu}\,\Cstar\le C$.}%
{因此若 $E-4h\to+\infty$，则序列最终落在这两个族内。在 $H\le Cn^{3/4}$ 下，$E-\tfr{14}3h$ 的有限极限恰为 \eqref{q:Eexp} 中满足 $\sqrt{\nu}\,\Cstar\le C$ 的值。}
\end{thm}

\Bi{The parity test at the boundary is exact from the first term of each family. For all $d\ge1$ in \eqref{q:families} we have}%
{临界截断的奇偶判据从每一族的首项起就精确成立。对 \eqref{q:families} 中所有 $d\ge1$，有}
\begin{equation}\label{q:side}
 H\le\sqrt{\nu}\,\Cstar n^{3/4}\quad\Longleftrightarrow\quad\delta=-1 .
\end{equation}
\Bi{Thus even with the exact height inequality the least admissible constant for the isolated point is $\Cstar$.}%
{因此，即使逐项要求高度不超过给定上限，允许孤立点出现的最小常数仍为 $\Cstar$。}

\subsection{\Bi{Relation to fixed targets}{与固定目标的关系}}

\Bi{The first step has close precedents for a fixed quadratic irrational $\theta$. Hawkins and Haynes \cite{HH} (Definition~2.1, p.~3, and Theorem~4.2, pp.~19--20 of the journal version) show that an expansion $p/q=\theta+\gamma/q^2+o(q^{-2})$ forces an eventually constant value of an integral binary quadratic form and gives expansions to all orders. Dhanda and Haynes \cite{DH} (arXiv version 2, Theorem~4 on p.~7 and Section~7 starting on p.~27) give a norm description of the accumulation points of $|q|(q\theta-p)$ without a coprimality condition. The fixed form and its units also enter our square-root calculation.}%
{对固定的二次无理数 $\theta$，第一步有直接的先例。Hawkins 与 Haynes \cite{HH}（期刊版第 3 页定义 2.1、第 19--20 页定理 4.2）证明，若 $p/q=\theta+\gamma/q^2+o(q^{-2})$，则某个整二元二次型最终取定值，并可得到任意阶展开。Dhanda 与 Haynes \cite{DH}（arXiv 第 2 版第 7 页定理 4，证明见第 27 页起第 7 节）在不要求互素时，用范数描述了 $|q|(q\theta-p)$ 的聚点。固定二次型和单位群也出现在本文的平方根高度计算中。}

\Bi{In metric approximation, Michaud and Ramírez \cite{MR} (arXiv version 2, Theorem~1 and Corollary~4, pp.~2--3) study $\lvert q\theta-p-\gamma_q\rvert<\psi(q)$ for almost every $\theta$, with a shift depending on the denominator. For decreasing $\psi$ they obtain full measure under an extra divergence hypothesis, or with finitely many centers when $\sum_q\psi(q)=\infty$.}%
{在度量逼近中，Michaud 与 Ramírez \cite{MR}（arXiv 第 2 版第 2--3 页的定理 1 和推论 4）研究几乎处处的 $\theta$ 对不等式 $\lvert q\theta-p-\gamma_q\rvert<\psi(q)$ 的满足情况，其中平移量依赖分母。当 $\psi$ 递减时，他们在附加发散条件下得到满测度结论。若中心只取有限多个值，只需 $\sum_q\psi(q)=\infty$。}

\Bi{Here the integer index $n$ is independent of $q$. The form $-q^2D(x)$ can grow and the coefficient $1/(8n)$ in \eqref{q:targets} competes with the error of a second quadratic approximation. A further integral identity forces the two families \eqref{q:families} when the cancellation is too accurate. We first prove this with $H=o(n)$. Section~\ref{q:sqrt} gives the exact sets of finite limits of $E-2h$ and $E-4h$ at square-root height, including the residue restrictions at equality. Section~\ref{q:linear} uses Siegel's theorem to reach $H=O(n)$ and identify all finite limits of $E-4h$ there.}%
{本文的整数下标 $n$ 独立于 $q$。二次型 $-q^2D(x)$ 可以增长，\eqref{q:targets} 中的 $1/(8n)$ 项可能与第二次二次无理数逼近的误差同阶。当抵消精度足够高时，又一个整系数恒等式迫使解落入 \eqref{q:families}。我们先在 $H=o(n)$ 下证明这一点。第~\ref{q:sqrt} 节在平方根高度给出 $E-2h$ 和 $E-4h$ 的全部有限极限，包括边界处的剩余类限制。第~\ref{q:linear} 节利用 Siegel 定理将高度范围扩至 $H=O(n)$，并确定这一范围内 $E-4h$ 的全部有限极限。}

\Bi{Section~\ref{q:drift} varies the coefficient of $1/n$ in the two expansions of $M(X_{\ell,n})$ independently. Up to height $O(n^{3/4})$, the coefficient on the $\mu$ branch alone decides whether the isolated exponent occurs.}%
{第~\ref{q:drift} 节允许 $M(X_{\ell,n})$ 两个展开式中的 $1/n$ 项系数独立变化。在 $H=O(n^{3/4})$ 范围内，只有 $\mu$ 分支的系数决定孤立指数能否出现。}

\section{\Bi{Two quadratic forms and an integer identity}{两个二次型和一个整系数恒等式}}\label{q:arith}

\Bi{Write $X_\ell=X_{\ell,n}$ when the index is clear. We will repeatedly use}%
{下标明确时简写 $X_\ell=X_{\ell,n}$。下列等式将反复用到}
\begin{equation}\label{q:ids}
 \frac{\kappa_\ell^2}{\ell+1}=B,\qquad
 \frac{\ell^2}{(\ell+1)^2}=\frac12,\qquad
 c_\ell=\frac1{2(\ell+1)},\qquad c_\lambda c_\mu=\frac18 .
\end{equation}
\Bi{By \eqref{q:targets}, $X_\ell=\ell+O(1/n)$ and}%
{由 \eqref{q:targets} 有 $X_\ell=\ell+O(1/n)$，且}
\begin{equation}\label{q:D}
 D(X_\ell)=-\frac{\ell+1}{n}+O(n^{-2}),\qquad
 M'(x)=\frac{x^2+2x-1}{D(x)^2}.
\end{equation}
\Bi{Put}%
{置}
\begin{equation}\label{q:jr}
 s=p-q,\qquad j=2q^2-s^2=-q^2D(x),\qquad r=q(p+q)-jn .
\end{equation}
\Bi{Then $j\ne0$ and $M(x)=n+r/j$. This is the point of the coordinate $M$. After removing the integer index, the new denominator is controlled by the error of approximation to the limiting root.}%
{于是 $j\ne0$ 且 $M(x)=n+r/j$。这正是引入坐标 $M$ 的理由。减去整数下标后，新分母由对极限根的逼近误差控制。}

\begin{lem}\label{q:compare}
\Bi{If $E-4h$ is bounded below, then $x$ approaches the set $\{\lambda,\mu\}$. On a subsequence approaching $\ell$,}%
{若 $E-4h$ 下有界，则 $x$ 趋近集合 $\{\lambda,\mu\}$。在趋于 $\ell$ 的子列上，}
\begin{equation}\label{q:jasy}
 n\ll H^2,\qquad j\sim\frac{H^2}{Bn}>0,\qquad M(x)=n+O(1).
\end{equation}
\Bi{Moreover}%
{并且}
\begin{equation}\label{q:Z}
 Z=j^2|M(x)-M(X_\ell)|
  =\left(\frac{4\sqrt2}{B^2}+o(1)\right)\ee^{4h-E}=O(1).
\end{equation}
\Bi{Conversely, $x\to\ell$ and $M(x)=n+O(1)$ alone imply \eqref{q:jasy} and the asymptotic equality in \eqref{q:Z}, without the assertion $Z=O(1)$.}%
{反过来，仅由 $x\to\ell$ 和 $M(x)=n+O(1)$ 即可推出 \eqref{q:jasy} 和 \eqref{q:Z} 中的渐近等式，此时不保证 $Z=O(1)$。}
\end{lem}

\begin{prf}
\Bi{We have $E\to\infty$. By \eqref{q:dist}, after selecting a root, $|x-X_\ell|=O(H^{-4})$. Hence}%
{此时 $E\to\infty$。选定一根后，由 \eqref{q:dist} 得 $|x-X_\ell|=O(H^{-4})$。故}
\[
  1\le |j|\ll H^2/n + H^{-2}.
\]
\Bi{Thus $n\ll H^2$ and $D(x)\sim D(X_\ell)\sim-(\ell+1)/n$. The same equivalence for $D$ follows directly in the converse direction. Since $H/q\to\kappa_\ell$, this proves the estimate for $j$. Throughout the interval between $x$ and $X_\ell$, $D$ is eventually monotone and stays negative. Uniformly there,}%
{于是 $n\ll H^2$，且 $D(x)\sim D(X_\ell)\sim-(\ell+1)/n$。反向的假设也直接给出这一等价式。由于 $H/q\to\kappa_\ell$，便得到 $j$ 的估计。在 $x$ 和 $X_\ell$ 之间，$D$ 最终单调且恒负。在整个区间上一致地有}
\begin{equation}\label{q:Mder}
 |M'|=\left(\frac{4|\ell|}{(\ell+1)^2}+o(1)\right)n^2 .
\end{equation}
\Bi{The mean value theorem, \eqref{q:dist} and \eqref{q:ids} give the equality in \eqref{q:Z}. In the forward direction $Z$ is bounded, which also gives $M(x)=n+O(1)$ since $j\ge1$.}%
{由中值定理、\eqref{q:dist} 和 \eqref{q:ids} 得 \eqref{q:Z} 中的等式。正向情形下 $Z$ 有界，又因 $j\ge1$，故 $M(x)=n+O(1)$。}
\end{prf}

\Bi{A second quadratic form gives a first lower bound. For $j>0$ let $y=j|r-jc_\ell|$. Since $c_\mu-c_\lambda=1/\sqrt2$ and $c_\lambda+c_\mu=1$,}%
{第二个二次型给出一个初步下界。当 $j>0$ 时令 $y=j|r-jc_\ell|$。因 $c_\mu-c_\lambda=1/\sqrt2$ 且 $c_\lambda+c_\mu=1$，有}
\begin{equation}\label{q:norm}
 \frac18\le\left|(r-jc_\ell)(r-jc_{\ell'})\right|
  =\frac{|2(2r-j)^2-j^2|}8
  \le \frac{y}{\sqrt2}+\frac{y^2}{j^2}.
\end{equation}
\Bi{The middle integer numerator is nonzero. Consequently $y\ge c_\lambda$, with equality just for $(j,\ell,r)=(1,\lambda,0)$ and $(1,\mu,1)$. For $j\ge2$ the lower bound is uniformly larger, by replacing $j^2$ by $4$ on the right. This suffices when $j^2=o(n)$ since then $Z=y+o(1)$. At larger heights the term $j^2/(8n)$ can no longer be dropped.}%
{中间的整数分子非零。于是 $y\ge c_\lambda$，等号只在 $(j,\ell,r)=(1,\lambda,0)$ 或 $(1,\mu,1)$ 时成立。若 $j\ge2$，将右端分母 $j^2$ 换成 $4$ 即得一致更大的下界。当 $j^2=o(n)$ 时，$Z=y+o(1)$，故这已足够。高度再大，就不能丢掉 $j^2/(8n)$ 这一项。}

\Bi{To retain the information that $r$ and $j$ come from the same fraction, introduce the integers}%
{为保留 $r$ 和 $j$ 来自同一分数这一信息，引入整数}
\begin{equation}\label{q:integers}
 \begin{aligned}
 w&=p^2+q^2, & k&=2r-j=w-2jn, & K&=2k^2-j^2,\\
 m&=j-4pq, & a&=m-4kn, & b&=k(j-a)-Kn .
 \end{aligned}
\end{equation}
\Bi{Here $w$ is an integer, distinct from the real weight $w_n$. The identity $m^2+j^2=2w^2$ gives}%
{这里的整数 $w$ 与实权 $w_n$ 有别。由 $m^2+j^2=2w^2$ 得}
\begin{equation}\label{q:ab}
 m^2=8j^2n^2+8jkn+K,\qquad
 \boxed{\ a^2-K=8nb\ }.
\end{equation}
\Bi{For the second equality substitute $m=a+4kn$ in the first. In particular $a^2-K$ is an integer multiple of $8n$.}%
{第二式由第一式代入 $m=a+4kn$ 得到。特别地，$a^2-K$ 必为 $8n$ 的整数倍。}

\begin{lem}\label{q:control}
\Bi{Suppose $E-4h$ is bounded below, $x\to\ell$ and $j\to\infty$. Put $\sigma=1$ for $\ell=\mu$ and $\sigma=-1$ for $\ell=\lambda$. Then}%
{设 $E-4h$ 下有界，$x\to\ell$，$j\to\infty$。当 $\ell=\mu$ 时取 $\sigma=1$，当 $\ell=\lambda$ 时取 $\sigma=-1$。则}
\begin{align}
 \frac{k}{j}&=\frac{\sigma}{\sqrt2}+\frac1{4n}
                  +O(n^{-2}+j^{-2}),\label{q:k}\\
 K&=\frac{\sigma j^2}{\sqrt2\,n}+O(1+j^2/n^2),\qquad
 a=O(n/j+j/n).\label{q:a}
\end{align}
\Bi{If $j^2/n\to\xi<\infty$, we may fix the nonzero integer $K$ on a subsequence. On this subsequence}%
{若 $j^2/n\to\xi<\infty$，则可取子列使非零整数 $K$ 固定。在该子列上，}
\begin{equation}\label{q:xi}
 Z\to\frac{|\xi-\sigma\sqrt2 K|}{8},\qquad
 \frac aj\to 1-\frac{\sigma\sqrt2 K}{\xi},\qquad
 b\to\frac{(\xi-\sigma\sqrt2 K)^2}{8\xi},
\end{equation}
\Bi{where only the first limit is asserted for $\xi=0$.}%
{其中 $\xi=0$ 时只断言第一个极限。}
\end{lem}

\begin{prf}
\Bi{Equations \eqref{q:targets} and \eqref{q:Z} give $r/j=c_\ell+1/(8n)+O(n^{-2}+j^{-2})$. Since $2c_\ell-1=\sigma/\sqrt2$, this gives \eqref{q:k} and the estimate for $K$. As $jn\sim q^2(x+1)$,}%
{由 \eqref{q:targets} 和 \eqref{q:Z} 得 $r/j=c_\ell+1/(8n)+O(n^{-2}+j^{-2})$。再由 $2c_\ell-1=\sigma/\sqrt2$，即得 \eqref{q:k} 和 $K$ 的估计。由于 $jn\sim q^2(x+1)$，有}
\[
 \frac{m}{jn}\to-\frac{4\ell}{\ell+1}=2\sigma\sqrt2,\qquad
 \frac{m+4kn}{jn}\to 4\sigma\sqrt2 .
\]
\Bi{Subtracting $16k^2n^2$ from $m^2$ in \eqref{q:ab} now gives}%
{从 \eqref{q:ab} 的 $m^2$ 中减去 $16k^2n^2$，得到}
\begin{equation}\label{q:asol}
 a=\frac{8n(jk-Kn)+K}{m+4kn}.
\end{equation}
\Bi{The two leading terms of size $j^2$ in $jk-Kn$ cancel, leaving $O(n+j^2/n)$. This proves \eqref{q:a}. If $\xi<\infty$ and $K$ is fixed, then}%
{$jk-Kn$ 中两个 $j^2$ 量级的首项抵消，只剩 $O(n+j^2/n)$，故 \eqref{q:a} 得证。若 $\xi<\infty$ 且 $K$ 固定，则}
\[
 j^2(r/j-c_\ell)=\frac{K}{4(k/j+\sigma/\sqrt2)}
        \longrightarrow \frac{\sigma\sqrt2 K}{8}.
\]
\Bi{This gives the limit of $Z$. For $\xi>0$ divide \eqref{q:asol} by $j$ and use \eqref{q:ab} to obtain the last two limits.}%
{由此得到 $Z$ 的极限。$\xi>0$ 时，将 \eqref{q:asol} 除以 $j$，再用 \eqref{q:ab}，便得后两个极限。}
\end{prf}

\section{\Bi{The two exceptional families}{两个例外族}}\label{q:pell}

\subsection{\Bi{Solving the zero case}{零值情形的求解}}

\begin{prop}\label{q:zero}
\Bi{For $n,q>0$ and $(p,q)=1$, the complete set of triples $(n,p,q)$ with $b=0$ is}%
{在 $n,q>0$ 且 $(p,q)=1$ 时，满足 $b=0$ 的全部三元组 $(n,p,q)$ 为}
\[
         \Ex_1\ \cup\ \Ex_2\ \cup\ \{(2,-1,3)\}.
\]
\Bi{Every such triple has $j>0$, $K=a^2$ and $|a|=\gcd(j,2)$.}%
{每个这样的三元组都满足 $j>0$、$K=a^2$ 和 $|a|=\gcd(j,2)$。}
\end{prop}

\begin{prf}
\Bi{Equations \eqref{q:integers}--\eqref{q:ab} yield}%
{由 \eqref{q:integers}--\eqref{q:ab} 得}
\begin{equation}\label{q:zeroeq}
 a^2=2k^2-j^2\ne0,\qquad na^2=k(j-a).
\end{equation}
\Bi{An odd prime dividing $a$ must divide $k$ or $j$, hence both by the first equality. It then divides $r$ but cannot divide $q$ since $(s,q)=1$. Reducing \eqref{q:jr} modulo this prime gives $s^2\equiv2q^2$ and $s\equiv-2q$, a contradiction. If $j$ is odd this forces $|a|=1$. If $j$ is even, $s$ is even and $q$ odd. Then $j\equiv2\bmod4$, $r$ is even, $k\equiv2\bmod4$, and $a^2$ is four times an odd integer. Hence $|a|=2$.}%
{若奇素数整除 $a$，则它整除 $k$ 或 $j$，由第一式知两者都整除。于是它整除 $r$，但因 $(s,q)=1$ 不整除 $q$。将 \eqref{q:jr} 对此素数取模，得 $s^2\equiv2q^2$ 和 $s\equiv-2q$，矛盾。若 $j$ 为奇数，则只能 $|a|=1$。若 $j$ 为偶数，则 $s$ 偶、$q$ 奇。此时 $j\equiv2\bmod4$，$r$ 偶，$k\equiv2\bmod4$，$a^2$ 为奇数的四倍，故 $|a|=2$。}

\Bi{Since $m^2+j^2=2w^2$ and $j\ne0$, we have}%
{由 $m^2+j^2=2w^2$ 且 $j\ne0$ 得}
\[
   4n|k|=|m-a|\le |m|+|a|<\sqrt2\,(w+|k|).
\]
\Bi{As $n\ge1$, this gives $|k|<w$, so $2jn=w-k>0$. If $j\le2$ we now have $|a|=j$ and $|k|=j$. The second equation of \eqref{q:zeroeq} forces $a=-j$, $k=j$ and $n=2$. Then $w=5j$ and $m=7j$, whence $pq=(j-m)/4=-3j/2$ and $j=2$. Of the pairs $(-1,3)$ and $(-3,1)$ with $p^2+q^2=10$, $pq=-3$ and $q>0$, only $(-1,3)$ gives $j=2$. It indeed has $b=0$ at $n=2$.}%
{由 $n\ge1$ 得 $|k|<w$，故 $2jn=w-k>0$。若 $j\le2$，则已有 $|a|=j$ 和 $|k|=j$。由 \eqref{q:zeroeq} 的第二式，只能有 $a=-j$、$k=j$、$n=2$。于是 $w=5j$、$m=7j$，从而 $pq=(j-m)/4=-3j/2$，故 $j=2$。满足 $p^2+q^2=10$、$pq=-3$ 且 $q>0$ 的两对数 $(-1,3)$ 和 $(-3,1)$ 中，只有 $(-1,3)$ 给出 $j=2$。它在 $n=2$ 时确实满足 $b=0$。}

\Bi{Now take $j>2$, set $\nu=|a|$ and write $a=\nu\delta$, $j=\nu J$, $k=\nu Q$. The integers $J,Q$ satisfy}%
{现设 $j>2$，令 $\nu=|a|$，写成 $a=\nu\delta$，$j=\nu J$，$k=\nu Q$。整数 $J,Q$ 满足}
\[
  J^2-2Q^2=-1,\qquad n=Q(J-\delta),\qquad J>1,\quad Q>0 .
\]
\Bi{All these solutions have $T=J+Q\sqrt2=\lambda^{2d+1}$ with $d\ge1$. Indeed one can multiply by a power of $\lambda^2=3+2\sqrt2$ to place $T$ in $[1,\lambda^2)$. There $0\le J=(T-1/T)/2<2\sqrt2$ and the only solution is $J=Q=1$. The original $J,Q$ are both odd by reduction modulo eight.}%
{这些解都满足 $T=J+Q\sqrt2=\lambda^{2d+1}$，其中 $d\ge1$。事实上，乘以 $\lambda^2=3+2\sqrt2$ 的适当整数次幂，可将 $T$ 约化到 $[1,\lambda^2)$。在该区间内 $0\le J=(T-1/T)/2<2\sqrt2$，唯一可能是 $J=Q=1$。原来的 $J,Q$ 对八取模可知均为奇数。}

\Bi{It remains to recover the fraction, including its primitivity. For $z=s+q\sqrt2$ we have}%
{还须恢复分数并验证其本原性。记 $z=s+q\sqrt2$，有}
\begin{equation}\label{q:z}
 z^2=\mu(m-\sqrt2 w),\qquad N(z)=s^2-2q^2=-j ,
\end{equation}
\Bi{where $N$ denotes the norm to $\Q$. The square identity follows by expanding $m+2w$ and $-m-w$. Now $m=\nu(4Qn+\delta)$ and $w=\nu(2Jn+Q)$. Since $2Q-\sqrt2 J=\sqrt2/T$,}%
{其中 $N$ 为到 $\Q$ 的范数。展开 $m+2w$ 和 $-m-w$ 即得平方恒等式。此时 $m=\nu(4Qn+\delta)$，$w=\nu(2Jn+Q)$。由 $2Q-\sqrt2 J=\sqrt2/T$ 得}
\[
 \frac{T^2}{\nu}(m-\sqrt2 w)
 =2\sqrt2\,Q(J-\delta)T+(\delta-\sqrt2 Q)T^2
 =-(\delta+\sqrt2 Q).
\]
\Bi{Use $\sqrt2 Q=(T+1/T)/2$ and $\mu=-1/\lambda$ in \eqref{q:z}. As $q>0$ and $j>0$ we have $z>0$, so}%
{在 \eqref{q:z} 中代入 $\sqrt2 Q=(T+1/T)/2$ 和 $\mu=-1/\lambda$。因 $q>0$ 且 $j>0$ 而 $z>0$，故}
\begin{equation}\label{q:zroot}
 z^2=\frac{\nu(T+\delta)^2}{2\lambda T^3},\qquad
 z=\sqrt{\nu/2}\ \frac{T+\delta}{\lambda^{3d+2}} .
\end{equation}
\Bi{We have $N(T+\delta)=2\delta J$ and $N(\lambda^{3d+2})=(-1)^d$. The norm of $\sqrt{\nu/2}$ is $-1/2$ for $\nu=1$ and $1$ for $\nu=2$. Thus $N(z)=-\nu J$ forces exactly the sign in \eqref{q:families}.}%
{这里 $N(T+\delta)=2\delta J$，$N(\lambda^{3d+2})=(-1)^d$。当 $\nu=1$ 时，$\sqrt{\nu/2}$ 的范数为 $-1/2$，当 $\nu=2$ 时为 $1$。故 $N(z)=-\nu J$ 恰好给出 \eqref{q:families} 中的符号。}

\Bi{Conversely, start from \eqref{q:families}. Before division by the unit, the expression on the right is respectively}%
{反之，从 \eqref{q:families} 出发。除以单位之前，右端分别为}
\[
 Q+\frac{J+\delta}{2}\sqrt2,\qquad J+\delta+Q\sqrt2 .
\]
\Bi{Both have coprime integral coefficients because $\gcd(J+\delta,Q)$ divides $2$ by the Pell equation and $Q$ is odd. Division by the unit preserves this property. The norm and positivity of $z$ imply $q>0$ and $j=\nu J$. Reversing the square calculation identifies $m,w$ in \eqref{q:z} by their rational coefficients. Thus $k=\nu Q$, $a=\nu\delta$ and $b=0$. This proves both directions.}%
{两者的系数都是互素整数，因为由 Pell 方程知 $\gcd(J+\delta,Q)$ 整除 $2$，而 $Q$ 为奇数。除以单位保持本原性。由 $z$ 的范数和正性得 $q>0$ 及 $j=\nu J$。逆推平方计算，由 \eqref{q:z} 中的有理系数唯一确定 $m,w$，于是 $k=\nu Q$，$a=\nu\delta$ 且 $b=0$。两个方向均已证得。}
\end{prf}

\subsection{\Bi{The exponent and the side of approach}{孤立指数和逼近方向}}

\begin{prf}[\Bi{Proof of \eqref{q:Hexp} and \eqref{q:Eexp}}{\eqref{q:Hexp} 和 \eqref{q:Eexp} 的证明}]
\Bi{From $4q^2=m+2w+j$ we get the exact formula}%
{由 $4q^2=m+2w+j$ 得精确公式}
\begin{equation}\label{q:q2}
 4q^2=\nu\big(4(J+Q)n+J+2Q+\delta\big).
\end{equation}
\Bi{For $d\ge1$ we have $J\ge7$ and $0<z<2\lambda^{-d-1}<1$ by \eqref{q:zroot}. Hence $-1<\mu<x=\mu+z/q<\mu+1<1$. Thus $H=q$ for every term and $x\to\mu$ as $q\to\infty$. Using $Q=\sqrt{(J^2+1)/2}$ we find}%
{当 $d\ge1$ 时，$J\ge7$，且由 \eqref{q:zroot} 有 $0<z<2\lambda^{-d-1}<1$。因此 $-1<\mu<x=\mu+z/q<\mu+1<1$，每一项都满足 $H=q$，且当 $q\to\infty$ 时 $x\to\mu$。由 $Q=\sqrt{(J^2+1)/2}$ 得}
\begin{align*}
 n&=\frac{J^2}{\sqrt2}\left(1-\frac\delta J+\frac1{2J^2}+O(J^{-3})\right),\\
 H^2&=\nu B J n\left(1+\frac1{\sqrt2\,J^2}+O(J^{-3})\right)
      \sim \frac{\nu B}{\sqrt2}J^3 .
\end{align*}
\Bi{Indeed, dividing \eqref{q:q2} by $4\nu B J n$ gives $(1+Q/J)/B+(1+2Q/J+\delta/J)/(4Bn)$. In the quotient $H/(\sqrt\nu\,\Cstar n^{3/4})$, the second parenthesis above enters with exponent $1/2$ and the first with exponent $-1/4$. The coefficient of $J^{-2}$ is $1/(2\sqrt2)-1/8+5/32$, giving \eqref{q:Hexp}. For the error we have}%
{具体地，将 \eqref{q:q2} 除以 $4\nu B J n$ 得 $(1+Q/J)/B+(1+2Q/J+\delta/J)/(4Bn)$。在比值 $H/(\sqrt\nu\,\Cstar n^{3/4})$ 中，上面第二个括号取 $1/2$ 次幂，第一个取 $-1/4$ 次幂。故 $J^{-2}$ 的系数为 $1/(2\sqrt2)-1/8+5/32$，得到 \eqref{q:Hexp}。对误差，有}
\begin{align*}
 M(x)-n&=\frac rj=\frac12\left(1+\frac QJ\right)
       =c_\mu+\frac{1}{4\sqrt2\,J^2}+O(J^{-4}),\\
 \frac1{8n}&=\frac{1}{4\sqrt2\,J^2}
                 \left(1+\frac\delta J+O(J^{-2})\right).
\end{align*}
\Bi{The terms of order $J^{-2}$ cancel. The first surviving term is larger than the unspecified remainder in \eqref{q:targets}}%
{两个 $J^{-2}$ 项相消。余下的首项大于 \eqref{q:targets} 中未规定的余项，其精确形式为}
\begin{equation}\label{q:survive}
 M(x)-M(X_\mu)=-\frac{\delta}{4\sqrt2\,J^3}+O(J^{-4}).
\end{equation}
\Bi{Thus $Z\sim \nu^2/(4\sqrt2\,J)$. The converse in Lemma~\ref{q:compare} gives $\ee^E\sim16J^7$. Since $H^2\sim \nu BJ^3/\sqrt2$, this is \eqref{q:Eexp}.}%
{所以 $Z\sim \nu^2/(4\sqrt2\,J)$。由引理~\ref{q:compare} 的反向结论得 $\ee^E\sim16J^7$。再用 $H^2\sim \nu BJ^3/\sqrt2$，即得 \eqref{q:Eexp}。}
\end{prf}

\begin{prf}[\Bi{Proof of \eqref{q:side}}{\eqref{q:side} 的证明}]
\Bi{By \eqref{q:q2}, the height condition is $L_0\le R_0$, where}%
{由 \eqref{q:q2}，高度条件为 $L_0\le R_0$，其中}
\begin{align*}
 L_0&=\frac{H^2}{\nu n}=J+Q+\frac{J+2Q+\delta}{4n},\\
 R_0&=B\sqrt{\sqrt2\, n}=B\sqrt{\sqrt{J^2+1}(J-\delta)} .
\end{align*}
\Bi{If $\delta=1$, then $\sqrt{J^2+1}(J-1)<(J+1)(J-1)<J^2$, so $R_0<BJ<L_0$. If $\delta=-1$, we have $R_0>B\sqrt{J(J+1)}>B(J+1/3)$. Since $Q<J$, $Q-J/\sqrt2<1/(2\sqrt2 J)$ and $n>J(J+1)/\sqrt2$,}%
{若 $\delta=1$，则 $\sqrt{J^2+1}(J-1)<(J+1)(J-1)<J^2$，从而 $R_0<BJ<L_0$。若 $\delta=-1$，则 $R_0>B\sqrt{J(J+1)}>B(J+1/3)$。又因 $Q<J$、$Q-J/\sqrt2<1/(2\sqrt2 J)$ 且 $n>J(J+1)/\sqrt2$，有}
\[
 L_0-BJ<\frac1{2\sqrt2 J}+\frac{3\sqrt2}{4(J+1)}
          <\frac{\sqrt2}{J}<\frac B3
\]
\Bi{for $J\ge7$. Hence $L_0<R_0$ precisely in the second case.}%
{其中最后一步用了 $J\ge7$。故恰在第二种情形下 $L_0<R_0$。}
\end{prf}

\subsection{\Bi{The elementary upper bound}{初等上界}}

\begin{prop}\label{q:elem}
\Bi{If $H=o(n)$ and the triples avoid $\Ex_1\cup\Ex_2$, then \eqref{q:ordinary} holds. Moreover $E-4h\to\Tfour$ precisely when every sufficiently late triple has $j=1$ and $r$ is $0$ or $1$ according as $x$ is closer to $\lambda$ or to $\mu$. The two branches may alternate.}%
{若 $H=o(n)$ 且三元组不属于 $\Ex_1\cup\Ex_2$，则 \eqref{q:ordinary} 成立。进一步，$E-4h\to\Tfour$ 当且仅当从某项起每个三元组都满足 $j=1$，且 $x$ 离 $\lambda$ 较近时 $r=0$，离 $\mu$ 较近时 $r=1$。允许两个分支交替出现。}
\end{prop}

\begin{prf}
\Bi{It suffices for the bound to take any subsequence on which $E-4h$ is bounded below. Pass to a fixed branch and apply Lemma~\ref{q:compare}. As}%
{为证上界，只需考察任意使 $E-4h$ 下有界的子列。固定分支并应用引理~\ref{q:compare}。由于}
\[
     \frac{4\sqrt2}{B^2c_\lambda}=32(\sqrt2-1),
\]
\Bi{our task is to show $\liminf Z\ge c_\lambda$. We may assume that $Z$ converges. If $j$ stays bounded, then $r$ also stays bounded and we may fix both. Thus $Z\to j|r-jc_\ell|$, and \eqref{q:norm} gives the claim including the equality cases.}%
{目标是证明 $\liminf Z\ge c_\lambda$。可设 $Z$ 收敛。若 $j$ 有界，则 $r$ 也有界，可将两者固定。于是 $Z\to j|r-jc_\ell|$，由 \eqref{q:norm} 即得所求以及等号情形。}

\Bi{Otherwise pass to $j\to\infty$ and $j^2/n\to\xi\in[0,\infty]$. By Proposition~\ref{q:zero}, $b\ne0$ eventually. Also $j=o(n)$ by \eqref{q:jasy}. If $\xi=\infty$, \eqref{q:a} gives $a=o(\sqrt n)$ and $K=o(n)$. Equation \eqref{q:ab} would give $b\to0$, impossible for nonzero integers.}%
{否则取子列使 $j\to\infty$ 且 $j^2/n\to\xi\in[0,\infty]$。由命题~\ref{q:zero}，最终 $b\ne0$。又由 \eqref{q:jasy} 有 $j=o(n)$。若 $\xi=\infty$，则 \eqref{q:a} 给出 $a=o(\sqrt n)$、$K=o(n)$。由 \eqref{q:ab} 将有 $b\to0$，与其为非零整数矛盾。}

\Bi{For finite $\xi$, fix $K\ne0$ and use \eqref{q:xi}. If $0\le\xi<1/5$, then}%
{对有限的 $\xi$，固定 $K\ne0$ 并用 \eqref{q:xi}。若 $0\le\xi<1/5$，则}
\[
 \lim Z\ge\frac{\sqrt2-1/5}{8}>c_\lambda.
\]
\Bi{If $\xi\ge1/5$, the nonzero integers $b$ tend to a nonnegative limit, hence to an integer at least one. It follows that}%
{若 $\xi\ge1/5$，则非零整数 $b$ 趋于非负极限，故极限是至少为一的整数。由此得}
\[
 \lim Z=\sqrt{(\xi/8)\lim b}\ge 1/\sqrt{40}>c_\lambda .
\]
\Bi{This proves the bound and the necessity for convergence to $\Tfour$. Conversely, if $j=1$ eventually, then $D(x)=-1/q^2$ implies $q\to\infty$ and $x$ approaches the set of roots. The stated choices of $r$ give $M(x)=n+O(1)$. Lemma~\ref{q:compare} in the converse direction now gives convergence to $\Tfour$ on either branch.}%
{这就证明了上界和收敛到 $\Tfour$ 的必要条件。反之，若最终 $j=1$，则 $D(x)=-1/q^2$ 蕴含 $q\to\infty$ 且 $x$ 趋近两根所成的集合。规定的 $r$ 值给出 $M(x)=n+O(1)$。由引理~\ref{q:compare} 的反向结论，在任一分支上均得收敛到 $\Tfour$。}
\end{prf}

\section{\Bi{Square-root height and the two sets of constants}{平方根高度与两层常数集}}\label{q:sqrt}

\Bi{Fix $C>0$. Let $\Sigma_i(C)$ be the set of all finite limits of $E-ih$ under $H\le C\sqrt n$, for $i=2,4$. We need a set of represented integers and, for positive $j$, a set of residue classes}%
{固定 $C>0$。对 $i=2,4$，记 $\Sigma_i(C)$ 为 $H\le C\sqrt n$ 下 $E-ih$ 的全部有限极限。引入本原表示的整数集，并对正 $j$ 定义剩余类集}
\begin{equation}\label{q:res}
 \begin{aligned}
 \Jset&=\{2q^2-s^2\mid s,q\in\Z,\ (s,q)=1\},\\
 \Rset_j&=\{q(s+2q)\bmod j\mid s,q\in\Z,\ s^2-2q^2=-j,\ (s,q)=1\}.
 \end{aligned}
\end{equation}
\Bi{In \eqref{q:res} the notation $(s,q)=1$ means coprimality. Put $d_\lambda=1-1/(2\sqrt2)$ and $d_\mu=1/(2\sqrt2)$.}%
{\eqref{q:res} 中 $(s,q)=1$ 表示互素。令 $d_\lambda=1-1/(2\sqrt2)$，$d_\mu=1/(2\sqrt2)$。}

\begin{thm}\label{q:finite}
\Bi{The two limit sets are given by}%
{两层极限集分别为}
\begin{equation}\label{q:S2}
 \Sigma_2(C)=\left\{\log\frac8{\lambda |j-t/B|}:
       j\in\Jset,\quad 0\le t\le C^2,\quad j\ne t/B\right\}
\end{equation}
\Bi{and}%
{以及}
\begin{equation}\label{q:S4}
 \Sigma_4(C)=\left\{\log\frac{4\sqrt2}{B^2j|r-jc_\ell|}:
 \begin{array}{l}
 j\in\Jset,\quad 1\le j\le C^2/B,\\
 \ell\in\{\lambda,\mu\},\quad r\in\Z,\\
 r\bmod j\in\Rset_j,\\
 j=C^2/B\ \Rightarrow\ r<j d_\ell
 \end{array}\right\}.
\end{equation}
\Bi{If $C<\Czero$, the sharp upper bound is}%
{若 $C<\Czero$，则最优上界为}
\begin{equation}\label{q:sharp2}
 \limsup(E-2h)\le\log\frac8{\lambda(1-C^2/B)} .
\end{equation}
\Bi{If $C\ge\Czero$, the sharp upper bound is \eqref{q:ordinary}. Throughout $H\le C\sqrt n$, the condition $E=4h+O(1)$ is equivalent to having $1\le j\le C^2/B$ eventually and $M(x)=n+O(1)$.}%
{若 $C\ge\Czero$，则最优上界为 \eqref{q:ordinary}。在整个 $H\le C\sqrt n$ 范围内，$E=4h+O(1)$ 等价于最终 $1\le j\le C^2/B$ 且 $M(x)=n+O(1)$。}
\end{thm}

\subsection{\Bi{The first cancellation}{第一次抵消}}

\begin{prf}[\Bi{Proof of \eqref{q:S2} and \eqref{q:sharp2}}{\eqref{q:S2} 和 \eqref{q:sharp2} 的证明}]
\Bi{Suppose $E-2h$ is bounded below. Then $x\to\ell$ on a subsequence, with $|x-X_\ell|=O(H^{-2})$. By \eqref{q:D}, $j$ stays bounded. Pass to fixed $j$ and $H^2/n\to t\in[0,C^2]$. We have}%
{设 $E-2h$ 下有界。取子列使 $x\to\ell$，此时 $|x-X_\ell|=O(H^{-2})$。由 \eqref{q:D}，$j$ 有界。继续取子列使 $j$ 固定，且 $H^2/n\to t\in[0,C^2]$。有}
\[
 H^2\big(D(x)-D(X_\ell)\big)
   \longrightarrow-\kappa_\ell^2 j+(\ell+1)t
   =-\kappa_\ell^2 (j-t/B).
\]
\Bi{Since $|D'(\ell)|=2\sqrt2$, \eqref{q:dist} gives}%
{由于 $|D'(\ell)|=2\sqrt2$，由 \eqref{q:dist} 得}
\begin{equation}\label{q:firstlim}
 \ee^{2h-E}\longrightarrow
      \frac{\kappa_\ell^2}{8|\ell|}|j-t/B|
      =\frac{\lambda}{8}|j-t/B|.
\end{equation}
\Bi{This proves necessity, as a finite limit of $E-2h$ requires $j\ne t/B$.}%
{若 $E-2h$ 具有有限极限，则须有 $j\ne t/B$，必要性得证。}

\Bi{For the converse choose coprime integers $s,q$ with $s^2-2q^2=-j$. Change both signs if necessary to have $s+q\sqrt2>0$. Multiply by increasing positive powers of $u=3+2\sqrt2$. This operation preserves the norm and coprimality. It gives $q\to+\infty$ and $x=(s+q)/q\to\lambda$. For $t>0$ take $n=\lceil H^2/t\rceil$, and for $t=0$ take $n=H^4$. The calculation leading to \eqref{q:firstlim} now applies directly, proving sufficiency.}%
{反之，取互素整数 $s,q$ 使 $s^2-2q^2=-j$。必要时同时变号，使 $s+q\sqrt2>0$。乘以 $u=3+2\sqrt2$ 的递增正整数次幂。这一操作保持范数与互素性，并使 $q\to+\infty$，$x=(s+q)/q\to\lambda$。当 $t>0$ 时取 $n=\lceil H^2/t\rceil$，当 $t=0$ 时取 $n=H^4$。此时可直接应用导出 \eqref{q:firstlim} 的计算，充分性得证。}

\Bi{If $C<\Czero$, then $|j-t/B|\ge1-C^2/B>0$. Equality holds for $j=1,t=C^2$, proving \eqref{q:sharp2} with attainment.}%
{若 $C<\Czero$，则 $|j-t/B|\ge1-C^2/B>0$，且由 $j=1,t=C^2$ 达到等号，故 \eqref{q:sharp2} 最优。}
\end{prf}

\subsection{\Bi{Residues and the exact height cutoff}{剩余类和精确高度截断}}

\begin{prf}[\Bi{Proof of \eqref{q:S4}}{\eqref{q:S4} 的证明}]
\Bi{If $E-4h$ is bounded below, \eqref{q:jasy} shows that eventually $1\le j\le C^2/B$ by integrality. Also $r$ stays bounded. Fix $j,r,\ell$ on a subsequence. The residue condition follows from \eqref{q:jr}. In \eqref{q:Z} we have $Z\to j|r-jc_\ell|>0$, giving the proposed limit.}%
{若 $E-4h$ 下有界，则由 \eqref{q:jasy} 和整性可知最终 $1\le j\le C^2/B$，且 $r$ 有界。取子列固定 $j,r,\ell$。由 \eqref{q:jr} 得剩余类条件。在 \eqref{q:Z} 中有 $Z\to j|r-jc_\ell|>0$，给出所列极限。}

\Bi{At $j=C^2/B$ the height condition reads}%
{当 $j=C^2/B$ 时，高度限制写成}
\begin{equation}\label{q:cut}
 r\le q(p+q)-H^2/B .
\end{equation}
\Bi{On the branch of $\lambda$ the right side equals $q^2(x-\lambda)(1-(x+\lambda)/B)$ eventually, since $H=p$. On the branch of $\mu$ it equals $q^2(x-\mu)$ eventually, since $H=q$. Using $q^2(x-\ell)=-j/(x-\ell')$, their limits are $jd_\lambda$ and $jd_\mu$ respectively. Both are irrational, so the limiting test is strict.}%
{在 $\lambda$ 分支上，最终 $H=p$，右端为 $q^2(x-\lambda)(1-(x+\lambda)/B)$。在 $\mu$ 分支上，最终 $H=q$，右端为 $q^2(x-\mu)$。由 $q^2(x-\ell)=-j/(x-\ell')$，两者分别趋于 $jd_\lambda$ 与 $jd_\mu$。二者均为无理数，极限判据因而用严格不等式。}

\Bi{For sufficiency choose a representation in \eqref{q:res} giving the required residue, with $q>0$ by a simultaneous sign change. Since $j>0$, $z=s+q\sqrt2>0$ and its conjugate is negative. Multiplication by $u$ on $(s,q)^{\mathsf T}$ acts by}%
{为证充分性，在 \eqref{q:res} 中选取给出指定剩余类的表示，同时调整符号使 $q>0$。因 $j>0$，$z=s+q\sqrt2$ 为正且共轭为负。乘以 $u$ 对应于作用在 $(s,q)^{\mathsf T}$ 上的矩阵}
\[
 U=\begin{pmatrix}3&4\\2&3\end{pmatrix}.
\]
\Bi{Choose $e\ge1$ with $U^e$ the identity modulo $j$, possible since $\det U=1$. Apply $U^{et}$ for $\ell=\lambda$ or $U^{-et}$ for $\ell=\mu$, with $t\to+\infty$ integral. Both choices preserve the residue, norm and primitivity, and give $q\to+\infty$, $x\to\ell$. Take}%
{因 $\det U=1$，可取 $e\ge1$ 使 $U^e$ 模 $j$ 为单位矩阵。当 $\ell=\lambda$ 时作用 $U^{et}$，当 $\ell=\mu$ 时作用 $U^{-et}$，其中整数 $t\to+\infty$。两者都保持剩余类、范数和本原性，并使 $q\to+\infty$、$x\to\ell$。取}
\[
           p=s+q,\qquad n=\frac{q(p+q)-r}{j}.
\]
\Bi{These indices are integers tending to positive infinity since $\ell+1>0$. We have $H^2/n\to Bj$, so the height restriction follows either from $Bj<C^2$ or from \eqref{q:cut} at equality. We have $M(x)=n+r/j$. Lemma~\ref{q:compare} gives the required limit.}%
{因 $\ell+1>0$，这些下标是趋于正无穷的整数。又有 $H^2/n\to Bj$，故由 $Bj<C^2$ 或等号处的 \eqref{q:cut} 得高度限制。此时 $M(x)=n+r/j$，由引理~\ref{q:compare} 得到所需极限。}
\end{prf}

\begin{prf}[\Bi{Completion of Theorem~\ref{q:finite}}{定理~\ref{q:finite} 的余下证明}]
\Bi{The necessity of the criterion for $E=4h+O(1)$ follows from \eqref{q:jasy}. Conversely the criterion gives bounded $j,r$ with $j>0$, so $D(x)=-j/q^2$ implies approach to the set of roots as $H\to\infty$. There are only finitely many triples $(j,r,\ell)$ to consider. For each, Lemma~\ref{q:compare} gives a positive finite limit of $\ee^{4h-E}$.}%
{$E=4h+O(1)$ 的判据之必要性由 \eqref{q:jasy} 得到。反之，判据给出 $j,r$ 有界且 $j>0$。由 $D(x)=-j/q^2$ 知，当 $H\to\infty$ 时 $x$ 趋近两根所成的集合。只需考虑有限多个 $(j,r,\ell)$ 组合，每种组合下，引理~\ref{q:compare} 均给出 $\ee^{4h-E}$ 的正有限极限。}

\Bi{The upper bound for $C\ge\Czero$ follows from Proposition~\ref{q:elem} and \eqref{q:Hexp}. For a direct extremizing sequence take}%
{当 $C\ge\Czero$ 时，上界由命题~\ref{q:elem} 和 \eqref{q:Hexp} 给出。直接构造达到上界的序列如下}
\begin{equation}\label{q:pell1}
 (p-q)+q\sqrt2=\lambda^{2i+1},\qquad n_0=q(p+q),\qquad i\to\infty.
\end{equation}
\Bi{Here $j=1$, $x$ approaches $\lambda$ from below, and at $n=n_0$ we have $r=0$. Also $H^2/n_0=x^2/(x+1)<B$. Thus the sequence works even for $C=\Czero$. At this threshold \eqref{q:cut} excludes $j=1,r=1$ on the $\mu$ branch.}%
{此时 $j=1$，$x$ 从下方趋于 $\lambda$，在 $n=n_0$ 时有 $r=0$。又 $H^2/n_0=x^2/(x+1)<B$，故即使 $C=\Czero$ 也可达到上界。在这个阈值处，\eqref{q:cut} 排除了 $\mu$ 分支上的 $j=1,r=1$。}
\end{prf}

\begin{exmp}\label{q:seven}
\Bi{To calculate $\Rset_j$, reduce $z=s+q\sqrt2$ by a power of $u$ to $[\sqrt j,u\sqrt j)$. Since $s=(z-j/z)/2$ and $q=(z+j/z)/(2\sqrt2)$, this amounts to $s\ge0$, $q>0$, $2q^2<9j$. Find primitive representations in this finite range and iterate $U$ modulo $j$ until return. This also decides the positive part of $\Jset$, and multiplication by $\lambda$ reverses the norm sign. For $j=7$ the reduced pairs are $(1,2)$ and $(5,4)$. They satisfy $s\equiv4q$ and $s\equiv3q$ modulo seven, respectively. The map $U$ acts on these two lines by the scalars $4$ and $2$. Both initial residues are $3$, and multiplying by the squares of these scalars gives $\Rset_7=\{3,5,6\}$.}%
{计算 $\Rset_j$ 时，用 $u$ 的整数次幂把 $z=s+q\sqrt2$ 约化到 $[\sqrt j,u\sqrt j)$。因 $s=(z-j/z)/2$，$q=(z+j/z)/(2\sqrt2)$，这等价于 $s\ge0$、$q>0$、$2q^2<9j$。在此有限范围内找出本原表示，再将 $U$ 模 $j$ 迭代到回返即可。这也判定了 $\Jset$ 的正数部分，乘以 $\lambda$ 则翻转范数符号。当 $j=7$ 时，约化所得的两对为 $(1,2)$ 和 $(5,4)$，模七分别满足 $s\equiv4q$ 和 $s\equiv3q$。矩阵 $U$ 在这两条直线上的作用分别为乘以 $4$ 和 $2$。初始剩余类均为 $3$，再乘以上述标量的平方，得到 $\Rset_7=\{3,5,6\}$。}
\end{exmp}

\subsection{\Bi{Filling the intervals}{实现区间内的全部指数}}

\begin{prf}[\Bi{Proof of Theorem~\ref{q:main} for $\alpha<1$}{定理~\ref{q:main} 在 $\alpha<1$ 下的证明}]
\Bi{The upper inclusions follow from Theorem~\ref{q:finite}, Proposition~\ref{q:elem} and \eqref{q:Hexp}--\eqref{q:Eexp}. In particular any limit greater than four forces $E-4h\to+\infty$, hence eventual membership in $\Ex_1\cup\Ex_2$. Equations \eqref{q:Hexp}--\eqref{q:Eexp} also realize $14/3$ in the asserted ranges, using $\Ex_1$ with odd $d$ when $\alpha=3/4$ and $C=\Cstar$.}%
{上界由定理~\ref{q:finite}、命题~\ref{q:elem} 和 \eqref{q:Hexp}--\eqref{q:Eexp} 得出。特别地，极限大于四必使 $E-4h\to+\infty$，因而三元组最终属于 $\Ex_1\cup\Ex_2$。\eqref{q:Hexp}--\eqref{q:Eexp} 还在所列范围内实现了 $14/3$，其中 $\alpha=3/4$、$C=\Cstar$ 时取 $\Ex_1$ 中 $d$ 为奇数的项。}

\Bi{To get the limit zero let $p=q+1$ with $q\to\infty$. For a prescribed $0<v\le2$, take successive convergents $p_{i-1}/q_{i-1},p_i/q_i$ of $\lambda=[2;2,2,\ldots]$. Set}%
{为实现极限零，取 $p=q+1$，令 $q\to\infty$。给定 $0<v\le2$，取 $\lambda=[2;2,2,\ldots]$ 的相邻渐近分数 $p_{i-1}/q_{i-1},p_i/q_i$。置}
\[
  A=\lceil q_i^{2/v-1}\rceil,\qquad
  (p,q)=A(p_i,q_i)+(p_{i-1},q_{i-1}).
\]
\Bi{The determinant is a unit, so $(p,q)=1$. As the continued fraction tail is again $\lambda$,}%
{因相邻渐近分数的行列式为正负一，故 $(p,q)=1$。又因连分数的尾仍为 $\lambda$，有}
\[
 |x-\lambda|
   =\frac{|A-\lambda|}{(Aq_i+q_{i-1})(\lambda q_i+q_{i-1})}
   \asymp q_i^{-2},\qquad H\asymp q_i^{2/v}.
\]
\Bi{Here $|A-\lambda|/A$ is bounded away from zero for positive integers $A$. For all these constructions choose $n$ sufficiently large that $n\ge H^4$ and $H\le Cn^\alpha$. Then \eqref{q:dist} gives $E/h\to v$ in the positive case.}%
{这里 $A$ 取正整数时，$|A-\lambda|/A$ 一致远离零。对上述各构造均把 $n$ 取得足够大，使 $n\ge H^4$ 且 $H\le Cn^\alpha$。于是当 $v>0$ 时，由 \eqref{q:dist} 得 $E/h\to v$。}

\Bi{For $2\le v\le4$ take \eqref{q:pell1} with the same fraction but with}%
{对 $2\le v\le4$，沿用 \eqref{q:pell1} 的分数，把下标改为}
\[
                  n=n_0+\lfloor n_0^{(4-v)/2}\rfloor .
\]
\Bi{Now $H\le\Czero\sqrt n$. Since $M(x)=n_0$ and $c_\lambda>0$, $|M(x)-M(X_\lambda)|\asymp n_0^{(4-v)/2}$. The values of $D$ at the two endpoints are negative of order $1/n_0$, so $|M'|\asymp n_0^2$ between them. It follows that $|x-X_\lambda|\asymp n_0^{-v/2}\asymp H^{-v}$. This gives the remaining limits.}%
{现在有 $H\le\Czero\sqrt n$。由 $M(x)=n_0$ 和 $c_\lambda>0$ 得 $|M(x)-M(X_\lambda)|\asymp n_0^{(4-v)/2}$。两个端点处 $D$ 均为负，绝对值与 $1/n_0$ 同阶，故其间 $|M'|\asymp n_0^2$。于是 $|x-X_\lambda|\asymp n_0^{-v/2}\asymp H^{-v}$，实现了余下全部极限。}
\end{prf}

\section{\Bi{Linear height and the closure of the fourth-order limits}{线性高度与四阶极限集的闭包}}\label{q:linear}

\Bi{Here we use Siegel's theorem in its usual form for an absolutely irreducible affine curve over a number field. Infinitely many integral points imply genus zero and at most two geometric points at infinity on the smooth model, counted as places where at least one affine coordinate has a pole. See \cite{ABP}, arXiv version 1, pp.~1--2, in particular the implication from (1) to (2) in Theorem~1.1.}%
{本节使用 Siegel 定理对数域上绝对不可约仿射曲线的通常表述。若有无穷多个整点，则曲线的亏格为零，且在光滑模型上至多有两个几何无穷远点。这里无穷远点指至少一个仿射坐标具有极点的赋值处。见 \cite{ABP} 的 arXiv 第 1 版第 1--2 页，特别是定理 1.1 中由 (1) 推出 (2) 的方向。}

\begin{prop}\label{q:linearprop}
\Bi{If $H=O(n)$, $E-4h$ is bounded below and the triples avoid $\Ex_1\cup\Ex_2$, then $j^2/n\to0$. Equivalently, $H=o(n^{3/4})$ under these hypotheses.}%
{若 $H=O(n)$、$E-4h$ 下有界且三元组不属于 $\Ex_1\cup\Ex_2$，则 $j^2/n\to0$。在这些条件下，这等价于 $H=o(n^{3/4})$。}
\end{prop}

\begin{prf}
\Bi{The equivalence follows from \eqref{q:jasy}. If the conclusion fails, pass to $x\to\ell$, $j\to\infty$ and $j^2/n\to\xi\in(0,\infty]$. We have $j=O(n)$ and $b\ne0$ eventually by Proposition~\ref{q:zero}.}%
{等价性来自 \eqref{q:jasy}。若结论不成立，取子列使 $x\to\ell$、$j\to\infty$ 且 $j^2/n\to\xi\in(0,\infty]$。此时 $j=O(n)$，且由命题~\ref{q:zero} 知最终 $b\ne0$。}

\say{Unbounded ratio.}{比值无界。}
\Bi{If $\xi=\infty$, \eqref{q:a} gives $a^2=o(n)$ and $K=O(n)$, so $b$ stays bounded by \eqref{q:ab}. Fix $b\ne0$. Now $K=a^2-8bn\sim-8bn$, forcing $j\asymp n$ by \eqref{q:a}. Hence $a=O(1)$ and we may fix $a$ too. Eliminating $k,K$ from \eqref{q:integers} and \eqref{q:ab} yields a curve in $(j,n)$}%
{若 $\xi=\infty$，由 \eqref{q:a} 得 $a^2=o(n)$ 和 $K=O(n)$，由 \eqref{q:ab} 知 $b$ 有界。固定 $b\ne0$。此时 $K=a^2-8bn\sim-8bn$，由 \eqref{q:a} 迫使 $j\asymp n$。于是 $a=O(1)$，也可固定。由 \eqref{q:integers} 和 \eqref{q:ab} 消去 $k,K$，得关于 $(j,n)$ 的曲线}
\begin{equation}\label{q:quartic1}
     (j-a)^2(j^2+a^2-8bn)-2(b+a^2n-8bn^2)^2=0.
\end{equation}
\Bi{Its highest homogeneous part is $j^4-128b^2 n^4$, irreducible over $\Q$. Indeed the square of the positive fourth root of $128b^2$ is $8|b|\sqrt2$, which generates $\Q(\sqrt2)$ and has no square root in this field. The rational part of any nonzero square there is positive. Thus the fourth root has degree four.}%
{最高次齐次部分 $j^4-128b^2 n^4$ 在 $\Q$ 上不可约。事实上，$128b^2$ 的正四次方根的平方为 $8|b|\sqrt2$，它生成 $\Q(\sqrt2)$，且在该域内没有平方根，因为其中非零平方的有理部分为正。故该四次方根的次数是四。}

\Bi{Consequently the polynomial in \eqref{q:quartic1} is irreducible over $\Q$. If it split over $\overline{\Q}$, its distinct geometric components would be conjugate, so a rational point on one would lie on all. Distinct components of a plane curve intersect in only finitely many points. As $n\to\infty$, our integer points force absolute irreducibility. In projective coordinates $[j:n:z]$ the four points at infinity are $[\rho:1:0]$ with $\rho^4=128b^2$. The partial derivative with respect to $j$ is $4\rho^3\ne0$ there. Thus each point is smooth and survives on the smooth model, with a pole of $n/z$. Siegel's theorem over $\Q$ rules out the sequence.}%
{因此 \eqref{q:quartic1} 中的多项式在 $\Q$ 上不可约。若它在 $\overline{\Q}$ 上分解，其不同几何分支互为共轭，落在其中一个分支上的有理点必在所有分支上。平面曲线的不同分支只有有限多个交点。由于 $n\to\infty$，我们的整点序列迫使曲线绝对不可约。在射影坐标 $[j:n:z]$ 中，四个无穷远点为 $[\rho:1:0]$，其中 $\rho^4=128b^2$。这些点处关于 $j$ 的偏导数为 $4\rho^3\ne0$。因此它们都是光滑点，在光滑模型上仍互异，且每点都是 $n/z$ 的极点。由 $\Q$ 上的 Siegel 定理得矛盾。}

\say{Finite positive ratio.}{比值趋于有限正数。}
\Bi{If $0<\xi<\infty$, fix $K\ne0$ and $b\ne0$ using \eqref{q:a} and \eqref{q:xi}. The identity $Kn=k(j-a)-b$ and \eqref{q:ab} give, on completing the square,}%
{若 $0<\xi<\infty$，由 \eqref{q:a}、\eqref{q:xi} 可固定 $K\ne0$ 和 $b\ne0$。利用 $Kn=k(j-a)-b$ 与 \eqref{q:ab} 配方得到}
\[
 y^2=8b^2j^2+8bKjk+K^3,\qquad y=Ka+4bk .
\]
\Bi{Put $u=j+\sqrt2 k$ and $v=yu$. They are algebraic integers in $\Q(\sqrt2)$, with $u\ne0$ of norm $-K$. Thus $2j=u-K/u$ and $2\sqrt2 k=u+K/u$, giving}%
{置 $u=j+\sqrt2 k$、$v=yu$。它们都是 $\Q(\sqrt2)$ 中的代数整数，且 $u\ne0$ 的范数为 $-K$。于是 $2j=u-K/u$、$2\sqrt2 k=u+K/u$，故}
\begin{equation}\label{q:quartic2}
 v^2=b(2b+\sqrt2 K)u^4+(K^3-4b^2K)u^2+b(2b-\sqrt2 K)K^2 .
\end{equation}
\Bi{Both the leading and constant coefficients are nonzero since $bK\ne0$ and $2b\ne\pm\sqrt2K$. As a quadratic in $u^2$ the right side has discriminant}%
{因 $bK\ne0$ 且 $2b\ne\pm\sqrt2K$，首项和常数项均非零。将右端视为 $u^2$ 的二次式，其判别式为}
\[
 K^2\big((K^2-4b^2)^2-4b^2(4b^2-2K^2)\big)=K^6 .
\]
\Bi{The quartic has four simple roots, so it is not a square in $\overline{\Q}(u)$ and the curve is absolutely irreducible. The double cover of the $u$-line branches simply at these four roots. In the coordinates $1/u,v/u^2$ it has two distinct unramified points above infinity. On the smooth model Riemann--Hurwitz gives $2g-2=-4+4=0$. We have infinitely many distinct integral points over the fixed field $\Q(\sqrt2)$ since $u$ determines $j$ and $j\to\infty$. This contradicts Siegel's theorem.}%
{四次式有四个单根，故在 $\overline{\Q}(u)$ 中不是平方，曲线绝对不可约。向 $u$ 射影直线的二重覆盖在四个单根处均简单分歧。用坐标 $1/u,v/u^2$ 可见无穷远上方有两个互异的不分歧点。在光滑模型上，Riemann--Hurwitz 公式给出 $2g-2=-4+4=0$。由于 $u$ 决定 $j$ 且 $j\to\infty$，我们在固定数域 $\Q(\sqrt2)$ 上得到了无穷多个互异的整点，与 Siegel 定理矛盾。}
\end{prf}

\begin{prf}[\Bi{Completion of Theorems~\ref{q:main} and \ref{q:sharp}}{定理~\ref{q:main} 和 \ref{q:sharp} 的余下证明}]
\Bi{Outside the exceptional families, any subsequence relevant to the upper bound in \eqref{q:ordinary} has $H=o(n^{3/4})$ by Proposition~\ref{q:linearprop}. Proposition~\ref{q:elem} applies, including its equality criterion. Attainment follows from \eqref{q:pell1}. On the two families the expansions \eqref{q:Hexp} and \eqref{q:Eexp} give all remaining assertions, with $\delta=-1$ for the appropriate parity at either exact cutoff. All the constructions for the lower inclusions have $H=o(n)$, so they work for $\alpha=1$ with every $C>0$.}%
{在两个例外族之外，证明 \eqref{q:ordinary} 的上界时只需处理 $E-4h$ 下有界的子列。由命题~\ref{q:linearprop}，这些子列满足 $H=o(n^{3/4})$，故命题~\ref{q:elem} 及其等号判据适用。\eqref{q:pell1} 达到上界。对于两个例外族，由展开式 \eqref{q:Hexp} 和 \eqref{q:Eexp} 即得余下断言，两个精确截断点处均按相应奇偶性选取 $\delta=-1$。所有实现下界的构造都满足 $H=o(n)$，故当 $\alpha=1$ 时对任意 $C>0$ 均适用。}
\end{prf}

\subsection{\Bi{All finite limits at exponent four}{指数四时的全部有限极限}}

\begin{thm}\label{q:closure}
\Bi{Let $\mathcal A=\bigcup_{C>0}\Sigma_4(C)$. The set of finite limits of $E-4h$ under $H=O(n)$ is $\overline{\mathcal A}$ in $\R$. The same set is obtained already with $H=o(n^{3/4})$. Every accumulation point of $\mathcal A$ is of the form}%
{令 $\mathcal A=\bigcup_{C>0}\Sigma_4(C)$。在 $H=O(n)$ 下，$E-4h$ 的所有有限极限组成 $\mathcal A$ 在 $\R$ 中的闭包 $\overline{\mathcal A}$。仅取 $H=o(n^{3/4})$ 即可得到同一个集合。$\mathcal A$ 的每个聚点都形如}
\begin{equation}\label{q:clusters}
             \log\frac{32}{B^2 |K|},\qquad K\in\Z\setminus\{0\}.
\end{equation}
\Bi{In particular \eqref{q:clusters} is an accumulation point whenever $K=m^2$ with $m=-p^2-2pq+q^2$ for some coprime integers $p,q$.}%
{特别地，若 $K=m^2$，其中 $m=-p^2-2pq+q^2$ 由某组互素整数 $p,q$ 给出，则 \eqref{q:clusters} 一定是聚点。}
\end{thm}

\begin{prf}
\Bi{A finite limit excludes the families \eqref{q:families} eventually by \eqref{q:Eexp}. By Proposition~\ref{q:linearprop}, $j^2/n\to0$. Hence on any fixed branch}%
{由 \eqref{q:Eexp}，若极限有限，三元组最终不属于 \eqref{q:families}。由命题~\ref{q:linearprop} 有 $j^2/n\to0$。故在任一固定分支上，}
\[
  Z=j|r-jc_\ell|+o(1),\qquad
  E-4h=\log\frac{4\sqrt2}{B^2 j|r-jc_\ell|}+o(1)
\]
\Bi{by \eqref{q:Z} and \eqref{q:norm}. For each triple the logarithm belongs to $\mathcal A$, using \eqref{q:S4} with any $C>\sqrt{Bj}$. Conversely, approximate an arbitrary point of $\overline{\mathcal A}$ by a sequence of elements of $\mathcal A$. For its $i$th element take a sufficiently late term of a realizing sequence with $H\le C_i\sqrt n$. We can require $n,H>i$, $H/n^{3/4}<1/i$ and error in $E-4h$ less than $1/i$. This proves the closure assertion.}%
{这里用了 \eqref{q:Z} 和 \eqref{q:norm}。对每一个三元组，取任意 $C>\sqrt{Bj}$ 应用 \eqref{q:S4}，可知右端对数属于 $\mathcal A$。反之，用 $\mathcal A$ 中的一列元素逼近 $\overline{\mathcal A}$ 中给定的一点。对第 $i$ 个元素，在实现它的 $H\le C_i\sqrt n$ 序列中取足够晚的一项，可同时要求 $n,H>i$、$H/n^{3/4}<1/i$ 且 $E-4h$ 与该元素之差的绝对值小于 $1/i$。由此得闭包结论。}

\Bi{A convergent sequence of distinct elements in \eqref{q:S4} with $C$ allowed to vary must have $j\to\infty$, since for bounded $j$ only finitely many $r$ can occur in any bounded interval of values. Then $j|r-jc_\ell|$ stays bounded and bounded away from zero. The integer $K=2(2r-j)^2-j^2$ stays bounded by \eqref{q:norm}. Fix $K$ and $\ell$ on a subsequence. Factoring the difference of squares as in Lemma~\ref{q:control} gives $j|r-jc_\ell|\to|K|/(4\sqrt2)$, proving \eqref{q:clusters}.}%
{在 \eqref{q:S4} 中允许 $C$ 变化。若一列互异的值收敛，必有 $j\to\infty$，因为 $j$ 有界时，任一有界值域内只可能出现有限多个 $r$。此时 $j|r-jc_\ell|$ 有界且远离零。由 \eqref{q:norm}，整数 $K=2(2r-j)^2-j^2$ 有界。取子列固定 $K$ 和 $\ell$，按引理~\ref{q:control} 中的平方差分解得 $j|r-jc_\ell|\to|K|/(4\sqrt2)$，从而得到 \eqref{q:clusters}。}

\Bi{For the stated family of accumulation points, start from the given primitive pair and iterate}%
{为得到所列的一族聚点，从给定的互素对出发，反复作用}
\[
      \binom{p}{q}\longmapsto
       \begin{pmatrix}0&1\\1&2\end{pmatrix}\binom{p}{q}.
\]
\Bi{For this construction only, use $j=-p^2+2pq+q^2$, $k=p^2+q^2$ and $r=(j+k)/2=q(p+q)$ at each step. The map preserves primitivity and sends $(j,k)$ to $(3j+4k,2j+3k)$. In particular $j+\sqrt2 k$ is multiplied by $3+2\sqrt2$ and $2k^2-j^2=m^2>0$ is unchanged. Thus $j\to+\infty$ and $k/j\to1/\sqrt2$. For all large steps $r$ has an admissible residue in \eqref{q:S4}. With $\ell=\mu$ we get}%
{仅在本构造中，每一步都取 $j=-p^2+2pq+q^2$、$k=p^2+q^2$ 和 $r=(j+k)/2=q(p+q)$。该映射保持本原性，并把 $(j,k)$ 变成 $(3j+4k,2j+3k)$。特别地，$j+\sqrt2 k$ 乘上 $3+2\sqrt2$，而 $2k^2-j^2=m^2>0$ 不变。故 $j\to+\infty$ 且 $k/j\to1/\sqrt2$。充分多步以后，$r$ 在 \eqref{q:S4} 中的剩余类均合法。取 $\ell=\mu$ 得}
\[
 j|r-jc_\mu|=\frac{m^2}{4(k/j+1/\sqrt2)}
          \longrightarrow\frac{m^2}{4\sqrt2}.
\]
\Bi{These values are eventually strictly increasing since $k/j=\sqrt{(1+m^2/j^2)/2}$ and $j$ grows strictly. The resulting distinct elements of $\mathcal A$ give the claimed accumulation point.}%
{由于 $k/j=\sqrt{(1+m^2/j^2)/2}$ 且 $j$ 严格增长，左端的值最终严格递增。相应的 $\mathcal A$ 中的互异元素给出所需聚点。}
\end{prf}

\subsection{\Bi{Changing the coefficient of the drift}{改变漂移的系数}}\label{q:drift}

\Bi{The two coefficients in \eqref{q:targets} can be varied separately. For fixed real numbers $\beta_\lambda,\beta_\mu$, take two new targets with}%
{可以单独改变 \eqref{q:targets} 中两支的系数。固定实数 $\beta_\lambda,\beta_\mu$，取两列新目标满足}
\begin{equation}\label{q:perturb}
 \widetilde X_{\ell,n}\longrightarrow\ell,\qquad
 M(\widetilde X_{\ell,n})=n+c_\ell+\frac{\beta_\ell}{n}+o(n^{-3/2}).
\end{equation}
\Bi{Write $\widetilde E$ for \eqref{q:E} with the new targets and the same weights. The original $E$ always uses \eqref{q:targets}.}%
{将 \eqref{q:E} 中的目标换成新目标，权重保持不变，所得的量记为 $\widetilde E$。原来的 $E$ 始终使用 \eqref{q:targets}。}

\begin{thm}\label{q:driftthm}
\Bi{Under $H=O(n^{3/4})$, outside $\Ex_1\cup\Ex_2$ we have $\widetilde E-E\to0$. On $\Ex_\nu$, if $\beta_\mu=1/8$ then \eqref{q:Eexp} holds with $\widetilde E$ in place of $E$. For $\beta_\mu\ne1/8$ one has instead}%
{在 $H=O(n^{3/4})$ 下，两个族 $\Ex_1\cup\Ex_2$ 之外有 $\widetilde E-E\to0$。在 $\Ex_\nu$ 上，若 $\beta_\mu=1/8$，则把 \eqref{q:Eexp} 中的 $E$ 换成 $\widetilde E$ 后结论仍成立。若 $\beta_\mu\ne1/8$，则有}
\begin{equation}\label{q:driftlim}
       \widetilde E-4h\longrightarrow
          \log\frac{4}{B^2\nu^2|\beta_\mu-1/8|}.
\end{equation}
\Bi{For $0<\alpha\le3/4$ the spectra in Theorem~\ref{q:main} are therefore unchanged except that $14/3$ is removed when $\beta_\mu\ne1/8$. For each $C>0$, the finite limits of $\widetilde E-4h$ under $H\le Cn^{3/4}$ form $\overline{\mathcal A}$ together with the values in \eqref{q:driftlim} for $\beta_\mu\ne1/8$ and $\sqrt{\nu}\,\Cstar\le C$.}%
{因此，对 $0<\alpha\le3/4$，定理~\ref{q:main} 中的谱只需在 $\beta_\mu\ne1/8$ 时删去 $14/3$。对每个 $C>0$，在 $H\le Cn^{3/4}$ 下，$\widetilde E-4h$ 的全部有限极限组成 $\overline{\mathcal A}$ 与 \eqref{q:driftlim} 中满足 $\beta_\mu\ne1/8$ 且 $\sqrt{\nu}\,\Cstar\le C$ 的值的并集。}
\end{thm}

\begin{prf}
\Bi{Since $1/M$ has a simple zero at each root, the two expansions imply $|\widetilde X_{\ell,n}-X_{\ell,n}|=O(n^{-3})$ by taking reciprocals and inverting near $\ell$. More precisely, the derivative of the local inverse of $1/M$ at zero is $-(\ell+1)/D'(\ell)=-\ell/2$. At arguments of size $O(1/n)$ the derivative differs by $O(1/n)$ from this value. Thus}%
{由于 $1/M$ 在每一根处有单零点，将两个展开式取倒数，再在 $\ell$ 附近求逆，得 $|\widetilde X_{\ell,n}-X_{\ell,n}|=O(n^{-3})$。更精确地，$1/M$ 的局部反函数在零点处的导数为 $-(\ell+1)/D'(\ell)=-\ell/2$。当自变量为 $O(1/n)$ 时，导数与该值相差 $O(1/n)$。因此}
\[
 \widetilde X_{\ell,n}-X_{\ell,n}
     =\frac{\ell(\beta_\ell-1/8)}{2n^3}+o(n^{-7/2}).
\]
\Bi{Write $a_1=|x-X_{\lambda,n}|$ and $a_2=w_n|x-X_{\mu,n}|$, and similarly for the new targets. Then}%
{记 $a_1=|x-X_{\lambda,n}|$ 和 $a_2=w_n|x-X_{\mu,n}|$，新目标也作相应定义。于是}
\[
  \ee^{-E}=\frac{\min(a_1,a_2)}{\max(a_1,a_2)},\qquad
  \left|\ee^{4h-\widetilde E}-\ee^{4h-E}\right|
          \ll H^4 n^{-3}.
\]
\Bi{Indeed the minimum and maximum change by $O(n^{-3})$ and both maxima are bounded below by a positive constant since the targets stay separated and $w_n\to\lambda$. This argument includes coincidences.}%
{这是因为最小值和最大值的变化均为 $O(n^{-3})$，且两列目标始终分离、$w_n\to\lambda$，所以两个最大值都有一致的正下界。这个估计包括分数与目标重合的情形。}

\Bi{Outside the two families, $\ee^{4h-E}$ is bounded away from zero by \eqref{q:ordinary}. On subsequences where $H/n^{3/4}\to0$ the difference above tends to zero. On subsequences where $H/n^{3/4}$ is bounded below by a positive constant, $\ee^{4h-E}\to\infty$, since any bounded subsequence would contradict Proposition~\ref{q:linearprop}. The difference is then $O(1)$ by the height hypothesis. In either case the quotient of the two exponentials tends to one. Every subsequence has a further subsequence of one of these types, proving the first assertion.}%
{在两个族之外，由 \eqref{q:ordinary} 知 $\ee^{4h-E}$ 一致远离零。若子列满足 $H/n^{3/4}\to0$，则上式中的差趋于零。若子列上 $H/n^{3/4}$ 有正下界，则 $\ee^{4h-E}\to\infty$，否则其有界子列与命题~\ref{q:linearprop} 矛盾。此时由高度假设，上式中的差为 $O(1)$。两种情形下两个指数式的比都趋于一。任意子列都有这两类之一的进一步子列，首项断言得证。}

\Bi{On $\Ex_\nu$ we have $x\to\mu$, $j=\nu J$ and $j^2/n\to\nu^2\sqrt2$. From \eqref{q:survive} we obtain}%
{在 $\Ex_\nu$ 上有 $x\to\mu$、$j=\nu J$ 和 $j^2/n\to\nu^2\sqrt2$。由 \eqref{q:survive} 得}
\[
 M(x)-M(\widetilde X_{\mu,n})=
     \frac{1/8-\beta_\mu}{n}-\frac{\delta}{4\sqrt2\,J^3}
        +o(J^{-3}).
\]
\Bi{The converse in Lemma~\ref{q:compare} still holds for the new targets, since it uses only $M(\widetilde X_{\ell,n})=n+O(1)$ and approach to the root. When the first term vanishes, the second gives \eqref{q:Eexp} as before. Otherwise, multiplying the absolute difference by $j^2$ gives the limit $\nu^2\sqrt2|\beta_\mu-1/8|$, and \eqref{q:Z} yields \eqref{q:driftlim}.}%
{引理~\ref{q:compare} 的反向结论仍适用，因为它对目标只用了 $M(\widetilde X_{\ell,n})=n+O(1)$ 和趋于相应的根。若首项为零，第二项仍给出 \eqref{q:Eexp}。否则将差的绝对值乘以 $j^2$，得到极限 $\nu^2\sqrt2|\beta_\mu-1/8|$，再由 \eqref{q:Z} 得 \eqref{q:driftlim}。}

\Bi{The constructions for $[0,2]$ and $[2,4]$ avoid the families eventually. Theorem~\ref{q:closure} realizes every point of $\overline{\mathcal A}$ with $H=o(n^{3/4})$, which also excludes the families eventually. Any other limit must be seen along a subsequence in a single family. Equations \eqref{q:Hexp} and \eqref{q:side} give the precise height test, including equality.}%
{实现 $[0,2]$ 和 $[2,4]$ 的构造最终避开两个族。定理~\ref{q:closure} 在 $H=o(n^{3/4})$ 下实现 $\overline{\mathcal A}$ 的每一点，因此也最终避开两个族。若有其他极限，必能在某一个族的子列上取得。\eqref{q:Hexp} 和 \eqref{q:side} 给出包括等号在内的精确高度判据。}
\end{prf}

\Bi{The remainder bound in \eqref{q:perturb} matters when $\beta_\mu=1/8$. With only $O(n^{-3/2})$, start with the original targets and on the indices of $\Ex_1$ with odd $d$ set $\widetilde X_{\mu,n}=p/q$ from that family. These indices increase strictly since $n=Q(J+1)$. By \eqref{q:survive} the modified targets obey the weaker condition, yet $\widetilde E=+\infty$ along this subsequence even at $H\le\Cstar n^{3/4}$.}%
{当 $\beta_\mu=1/8$ 时，\eqref{q:perturb} 中的小量条件有实质作用。若只要求余项为 $O(n^{-3/2})$，可从原目标出发，在 $\Ex_1$ 中 $d$ 为奇数的下标处，令 $\widetilde X_{\mu,n}$ 等于该族的 $p/q$。这些下标满足 $n=Q(J+1)$，故严格递增。由 \eqref{q:survive}，修改后的目标满足这一较弱条件，但在此子列上即使 $H\le\Cstar n^{3/4}$ 也有 $\widetilde E=+\infty$。}

\section{\Bi{An example from the arctangent continued fraction}{反正切连分数中的例子}}\label{q:rec}

\Bi{Consider two rational sequences $a_n,b_n$ given by}%
{考虑两列有理数 $a_n,b_n$，初值和递推为}
\begin{equation}\label{q:atan}
 \begin{gathered}
 a_0=0,\qquad a_1=b_0=b_1=1,\\
 n y_n=(2n-1)y_{n-1}+(n-1)y_{n-2}\qquad(n\ge2).
 \end{gathered}
\end{equation}
\Bi{Multiplying by $n!$ gives the canonical numerators and denominators of the convergents of the continued fraction for $\arctan 1$ with successive denominators $1,3,5,\ldots$ and partial numerators $1,1,4,9,\ldots$. Indeed the recurrence for $n!y_n$ has coefficients $2n-1,(n-1)^2$. See \cite{DLMF}, equations (4.25.4) and (1.12.5)--(1.12.6).}%
{乘以 $n!$ 后，两列分别给出 $\arctan 1$ 的连分数的渐近分数的标准分子和分母。其部分分母依次为 $1,3,5,\ldots$，部分分子为 $1,1,4,9,\ldots$。事实上，$n!y_n$ 的递推系数为 $2n-1,(n-1)^2$。见 \cite{DLMF} 的式 (4.25.4) 和 (1.12.5)--(1.12.6)。}

\begin{cor}\label{q:app}
\Bi{For a primitive integer pair $(P,Q)$ put $Y_m=P b_m-4Q a_m$. Let $(p,q)$ be the primitive integer direction of $(Y_n,Y_{n-1})$, choosing $q>0$ whenever possible. With $H$ the height of this direction, the limit and sharpness results for \eqref{q:targets} apply to}%
{取本原整数对 $(P,Q)$，令 $Y_m=P b_m-4Q a_m$。取 $(Y_n,Y_{n-1})$ 的本原整方向 $(p,q)$，在可能时选 $q>0$。以该方向的高度为 $H$，则对 \eqref{q:targets} 所证的极限与最优性结论都适用于}
\begin{equation}\label{q:appE}
       E=\left|2n\log\lambda+\log\left|
                   \frac{P-\pi Q}{P+3\pi Q}\right|\right|.
\end{equation}
\Bi{The pair $(P,Q)$ may vary with $n$, with no restriction on its own height.}%
{这里允许 $(P,Q)$ 随 $n$ 变化，其自身高度不受限制。}
\end{cor}

\begin{prf}
\Bi{The rational linear map $(P,Q)\mapsto(Y_n,Y_{n-1})$ has determinant of absolute value $4/n$ by \eqref{q:atan}. Thus any rational direction can be obtained by inversion and clearing denominators followed by division by the common factor. If $q=0$ then $H=1$, irrelevant to the limits.}%
{由 \eqref{q:atan}，有理线性映射 $(P,Q)\mapsto(Y_n,Y_{n-1})$ 的行列式绝对值为 $4/n$。因此，反解后清除分母再除去公因子，即可得到任意指定的有理方向。若 $q=0$，则 $H=1$，不影响所论极限。}

\Bi{Put $g=1-\sqrt2\cos\theta$ and}%
{记 $g=1-\sqrt2\cos\theta$，并置}
\[
 I_\lambda(m)=\int_{\pi/4}^{\pi} g^m\dd\theta,\qquad
 I_\mu(m)=\int_0^{\pi/4}g^m\dd\theta,\qquad
 X_\ell=\frac{I_\ell(n)}{I_\ell(n-1)} .
\]
\Bi{On both intervals the integral of the derivative of $\sqrt2\sin\theta\,g^{m-1}$ vanishes for $m\ge2$. This derivative is $-m g^m+(2m-1)g^{m-1}+(m-1)g^{m-2}$, proving \eqref{q:atan} for each moment sequence. Since $I_\lambda(0)=3\pi/4$, $I_\mu(0)=\pi/4$, $I_\lambda(1)=3\pi/4+1$ and $I_\mu(1)=\pi/4-1$, comparison of the initial values gives}%
{在两段区间上，当 $m\ge2$ 时，$\sqrt2\sin\theta\,g^{m-1}$ 的导数积分都为零。该导数为 $-m g^m+(2m-1)g^{m-1}+(m-1)g^{m-2}$，故两个矩序列均满足 \eqref{q:atan}。再由 $I_\lambda(0)=3\pi/4$、$I_\mu(0)=\pi/4$、$I_\lambda(1)=3\pi/4+1$、$I_\mu(1)=\pi/4-1$ 比较初值得}
\begin{equation}\label{q:identity}
 \pi Y_m=(P-\pi Q)I_\lambda(m)+(P+3\pi Q)I_\mu(m).
\end{equation}

\Bi{To verify \eqref{q:targets} set $\vartheta=\ell/(\ell-\ell')=1-c_\ell\in(0,1)$. The substitution $g=\ell(1-u)$, with the endpoints ordered according to the sign of $\ell$, gives}%
{为核对 \eqref{q:targets}，令 $\vartheta=\ell/(\ell-\ell')=1-c_\ell\in(0,1)$。取 $g=\ell(1-u)$ 作代换，依 $\ell$ 的符号调整积分端点次序，得到}
\begin{equation}\label{q:beta}
 I_\ell(m)=\ell^m\sqrt\vartheta\int_0^1 (1-u)^m u^{-1/2}
                               (1-\vartheta u)^{-1/2}\dd u .
\end{equation}
\Bi{Indeed $\dd\theta=\dd g/\sqrt{(\lambda-g)(g-\mu)}$. Take expectation $\EE$ with respect to the probability density proportional to $u^{-1/2}(1-u)^{n-1}$ on $(0,1)$. Define}%
{这里用了 $\dd\theta=\dd g/\sqrt{(\lambda-g)(g-\mu)}$。以 $(0,1)$ 上正比于 $u^{-1/2}(1-u)^{n-1}$ 的概率密度取期望 $\EE$。记}
\[
 f(u)=(1-\vartheta u)^{-1/2},\qquad W_\ell=\EE f(u),\qquad
 X_\ell=\ell\left(1-\frac{\EE[u f(u)]}{W_\ell}\right).
\]

\Bi{The beta integral gives $\EE u^j=(1/2)_j/(n+1/2)_j$, with $(a)_j=a(a+1)\cdots(a+j-1)$. Since $\vartheta<1$, Taylor's formula gives a uniform expansion on $[0,1]$}%
{由贝塔积分得 $\EE u^j=(1/2)_j/(n+1/2)_j$，其中 $(a)_j=a(a+1)\cdots(a+j-1)$。由于 $\vartheta<1$，在 $[0,1]$ 上有一致的 Taylor 展开}
\[
 f(u)=1+\frac{\vartheta u}2+\frac{3\vartheta^2 u^2}8+O(u^3).
\]
\Bi{Thus $W_\ell=1+O(n^{-1})$. Substitution of the first three moments, with $\EE u^4=O(n^{-4})$, gives}%
{于是 $W_\ell=1+O(n^{-1})$。代入前三阶矩，并用 $\EE u^4=O(n^{-4})$，得到}
\begin{align*}
 W_\ell
 &=1+\frac{\vartheta}{4n}+\frac{9\vartheta^2-4\vartheta}{32n^2}+O(n^{-3}),\\
 \EE[u f(u)]&=\frac1{2n}+\frac{3\vartheta-2}{8n^2}
                +\frac{45\vartheta^2-48\vartheta+8}{64n^3}+O(n^{-4}),\\
 \frac{\EE[u f(u)]}{W_\ell}
 &=\frac1{2n}+\frac{\vartheta-1}{4n^2}
       +\frac{1-5\vartheta+4\vartheta^2}{8n^3}+O(n^{-4}).
\end{align*}
\Bi{Writing $A_\ell=\ell/(8(\ell+1))$, we conclude using $\ell^2=2\ell+1$ that}%
{记 $A_\ell=\ell/(8(\ell+1))$。利用 $\ell^2=2\ell+1$ 化简得}
\begin{align*}
 X_\ell&=\ell-\frac{\ell}{2n}+\frac{A_\ell}{n^2}
           -\frac{\ell(1-5\vartheta+4\vartheta^2)}{8n^3}+O(n^{-4}),\\
 D(X_\ell)&=-\frac{\ell+1}{n}+\frac{\ell+1}{2n^2}
                                +\frac{A_\ell}{n^3}+O(n^{-4}).
\end{align*}
\Bi{Division of $-(X_\ell+1)$ by the second line yields \eqref{q:targets}, including the common coefficient $1/8$.}%
{将 $-(X_\ell+1)$ 除以第二行，即得 \eqref{q:targets}，包括两支共有的系数 $1/8$。}

\Bi{Finally \eqref{q:beta} gives}%
{最后，由 \eqref{q:beta} 得}
\[
 \frac{|I_\mu(n-1)|}{|I_\lambda(n-1)|}
       =\lambda^{1-2n}\frac{W_\mu}{W_\lambda}.
\]
\Bi{Both coefficients in \eqref{q:identity} are nonzero since $\pi$ is irrational. For $q>0$ we have $x=Y_n/Y_{n-1}$. Subtracting $X_\mu Y_{n-1}$ and $X_\lambda Y_{n-1}$ in turn from $Y_n$ gives}%
{由 $\pi$ 的无理性，\eqref{q:identity} 中的两个系数均非零。对 $q>0$ 有 $x=Y_n/Y_{n-1}$。从 $Y_n$ 中依次减去 $X_\mu Y_{n-1}$ 和 $X_\lambda Y_{n-1}$，得到}
\[
 \frac{|x-X_\mu|}{|x-X_\lambda|}
    =\left|\frac{P-\pi Q}{P+3\pi Q}\right|
       \lambda^{2n-1}\frac{W_\lambda}{W_\mu}.
\]
\Bi{Taking $w_n=\lambda W_\mu/W_\lambda$ in \eqref{q:E} proves \eqref{q:appE}.}%
{在 \eqref{q:E} 中取 $w_n=\lambda W_\mu/W_\lambda$ 即得 \eqref{q:appE}。}
\end{prf}

\section{\Bi{Scope and further questions}{适用范围与未决问题}}

\Bi{The realization argument uses the freedom to choose a new pair $(P,Q)$ at each index. No estimate for approximation to $\pi$ in terms of the height of $(P,Q)$ follows from these constructions alone. The targets in \eqref{q:targets} require neither a recurrence nor any algebraicity hypothesis. Theorem~\ref{q:driftthm} treats two independent coefficients through height $O(n^{3/4})$. For the targets in \eqref{q:perturb} the range $n^{3/4}=o(H)$ with $H=O(n)$ remains open here. In that range the error $O(H^4/n^3)$ in the comparison can grow without bound.}%
{上述实现过程依赖于逐个下标重新选择 $(P,Q)$ 的自由。单凭这些构造，得不到用 $(P,Q)$ 自身高度表示的对 $\pi$ 的逼近估计。\eqref{q:targets} 对目标既不要求递推关系，也不要求代数性。定理~\ref{q:driftthm} 在 $H=O(n^{3/4})$ 下处理了两个独立系数。对 \eqref{q:perturb} 的目标，本文尚未解决 $n^{3/4}=o(H)$ 且 $H=O(n)$ 的范围。在这个范围内，用于比较的误差界 $O(H^4/n^3)$ 可以无界增长。}

\Bi{Theorem~\ref{q:closure} determines the fourth-order limits by a closure operation. A finer arithmetic question remains. Which absolute values $|K|$ in \eqref{q:clusters} occur for unbounded $j$ with the primitive residue condition \eqref{q:res}? The square construction gives a sufficient condition. The proofs require no numerical certificates.}%
{定理~\ref{q:closure} 用取闭包确定了全部四阶极限。尚有一个更细的算术问题。满足本原剩余类条件 \eqref{q:res} 且 $j$ 无界时，\eqref{q:clusters} 中的哪些绝对值 $|K|$ 可以出现？文中的平方构造给出了一个充分条件。以上证明均不需要数值证书。}

\Bi{The accompanying Lean proofs cover Proposition~\ref{q:zero}, the strict side of the cutoff in \eqref{q:side}, the two expansions \eqref{q:Hexp} and \eqref{q:Eexp}, and the limit \eqref{q:driftlim}. They verify attainment at each family's own cutoff. The arguments outside these families, including the use of Siegel's theorem, the full spectra and the recurrence application remain paper proofs.}%
{配套 Lean 证明覆盖命题~\ref{q:zero}、\eqref{q:side} 中每项严格位于临界值的哪一侧、两式 \eqref{q:Hexp} 和 \eqref{q:Eexp} 以及极限 \eqref{q:driftlim}，也验证了在各族自身的临界常数下可达到相应极限。族外论证（包括 Siegel 定理的应用）、完整谱和递推应用仍为书面证明。}

\appendix
\section{\Bi{A uniform remainder at the height cutoff}{临界高度处的一致余项}}\label{q:uniform}

\Bi{The sign test \eqref{q:side} needs only a comparison. For a quantitative estimate on either family, put
$F=H/(\sqrt\nu\,\Cstar n^{3/4})$, $u=\delta/J$, $c=1/\sqrt2$ and $A=(1+8\sqrt2)/32$. For every $d\ge1$ we have}%
{判别 \eqref{q:side} 中的不等号只需作比较。为在两族上定量估计，令
$F=H/(\sqrt\nu\,\Cstar n^{3/4})$，$u=\delta/J$，$c=1/\sqrt2$，$A=(1+8\sqrt2)/32$。对每个 $d\ge1$ 都有}
\[
 \left|F-1-\frac u4-Au^2\right|<\frac45|u|^3 .
\]
\Bi{To prove this, write $s_0=\sqrt{1+u^2}$, so $Q/J=cs_0$ and $n/J^2=cs_0(1-u)$. Dividing \eqref{q:q2} by $4\nu BJn$ and using $s_0-1=u^2/(1+s_0)$ gives}%
{为此记 $s_0=\sqrt{1+u^2}$，则 $Q/J=cs_0$ 且 $n/J^2=cs_0(1-u)$。将 \eqref{q:q2} 除以 $4\nu BJn$ 并用 $s_0-1=u^2/(1+s_0)$ 得}
\begin{align*}
 \frac{H^2}{\nu BJn}&=1+u^2W,\\
 W&=\frac1B\left(\frac c{1+s_0}+\frac{c(1+u)}{2s_0(1-u)}+\frac1{2(1-u)}\right)\\
 &=\frac c{1-u}-\frac{cu^2}B\left(\frac1{2(1+s_0)^2}+
     \frac{1+u}{2s_0(1-u)(1+s_0)}\right).
\end{align*}
\Bi{With $t=|u|\le1/7$ this yields $0<W<1$ and}%
{令 $t=|u|\le1/7$，于是 $0<W<1$，且}
\[
 |W-c|\le ct\left(\frac1{1-t}+\frac tB
           \left(\frac18+\frac{1+t}{4(1-t)}\right)\right)<t.
\]
\Bi{Now $F=ZXY$, with $Z=\sqrt{1+u^2W}$, $X=(1+u^2)^{-1/8}$ and $Y=(1-u)^{-1/4}$. Rationalizing $Z-1$ twice and applying Taylor's theorem to $X$ gives}%
{将 $F$ 写成 $ZXY$，其中 $Z=\sqrt{1+u^2W}$，$X=(1+u^2)^{-1/8}$，$Y=(1-u)^{-1/4}$。对 $Z-1$ 作两次有理化，对 $X$ 用泰勒公式，得}
\[
 |Z-1-cu^2/2|\le t^3/2+t^4/8,\qquad
 |X-1+u^2/8|\le9t^4/128.
\]
\Bi{Since $|Z-1|\le t^2/2$ and $|X-1|\le t^2/8$, it follows for $a=c/2-1/8$ that $|ZX-1-au^2|<9t^3/16$. The binomial coefficients of $Y$ are positive and decreasing, so $|Y-1|\le7t/24$ and $|Y-1-u/4-5u^2/32|\le(15/128)(7/6)t^3$. Using $A=a+5/32$ and $0<a<1/4$, the error in $F$ is bounded by}%
{由 $|Z-1|\le t^2/2$ 与 $|X-1|\le t^2/8$，取 $a=c/2-1/8$ 得 $|ZX-1-au^2|<9t^3/16$。$Y$ 的二项式展开系数为正且递减，故 $|Y-1|\le7t/24$ 且 $|Y-1-u/4-5u^2/32|\le(15/128)(7/6)t^3$。由 $A=a+5/32$ 和 $0<a<1/4$，$F$ 的误差至多为}
\[
 \left(\frac9{16}\frac{25}{24}+\frac14\frac7{24}
             +\frac{15}{128}\frac76\right)t^3=\frac{611}{768}t^3<\frac45t^3 .
\]
\Bi{Finally $W=c+cu+O(u^2)$, so keeping the cubic term gives
$F=1+u/4+Au^2+(11+40\sqrt2)u^3/128+O(u^4)$. The explicit bound and cubic term in this appendix are paper estimates.}%
{最后，由 $W=c+cu+O(u^2)$，保留三次项可得
$F=1+u/4+Au^2+(11+40\sqrt2)u^3/128+O(u^4)$。本附录的显式界与三次项为书面估计。}

\Disclosure

\clearpage
\begin{sources}
\bibitem{HH} Eli Hawkins and Alan Haynes. Deformation quantization and irrational numbers.
\emph{Journal of Symplectic Geometry} \textbf{12} (2014), 1–22. \RefArxiv{1105.5541v1}.
\bibitem{DH} Kavita Dhanda and Alan Haynes. Accumulation points of normalized approximations.
\emph{Journal of Number Theory} \textbf{268} (2025), 1–38. \DOI{10.1016/j.jnt.2024.09.002}. \RefArxiv{2310.00173v2}.
\bibitem{MR} Gilbert Michaud and Felipe A. Ramírez. Toward Khintchine's theorem with a moving target: extra divergence or finitely centered target.
\emph{Mathematika} \textbf{72} (2026), e70058. \DOI{10.1112/mtk.70058}. \RefArxiv{2506.04187v2}.
\bibitem{ABP} Paraskevas Alvanos, Yuri Bilu and Dimitrios Poulakis. Characterizing algebraic curves with infinitely many integral points.
\emph{International Journal of Number Theory} \textbf{5} (2009), 585–590. \DOI{10.1142/S1793042109002274}. \RefArxiv{0907.2097v1}.
\bibitem{DLMF} F. W. J. Olver, A. B. Olde Daalhuis, D. W. Lozier, B. I. Schneider, R. F. Boisvert, C. W. Clark, B. R. Miller, B. V. Saunders, H. S. Cohl and M. A. McClain (eds.).
\emph{NIST Digital Library of Mathematical Functions}. Release 1.2.9 of 2026-12-15, equations (1.12.5), (1.12.6) and (4.25.4).
\end{sources}
\end{document}
