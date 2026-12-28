\def\VersionDate{2026-12-28}
\def\PaperName{\Bi{Palindromic Dirichlet series and recovery of digit couplings}{回文数狄利克雷级数与数字配对律的恢复}}
\def\DisplayTitle{\Bi{Palindromic Dirichlet series\\and recovery of digit couplings}{回文数狄利克雷级数与数字配对律的恢复}}
\def\ShortName{\Bi{Recovering digit couplings from residues}{从留数恢复数字配对律}}
\def\FieldName{\Bi{ANALYTIC NUMBER THEORY}{解析数论}}
\newcommand{\Res}{\operatorname{Res}}
\newcommand{\E}{\mathbb E}
\newcommand{\la}{\lambda}
\newcommand{\sgrid}{s_{q,k}}
\begin{document}
\Front{\Bi{Can the ordinary residues of a Dirichlet series identify a dependence between distant digits when both marginals are uniform? For independent mirrored pairs in base $b$ we recover the full joint law from $b-1$ vertical lines, even with errors of controlled mean size. This depth is optimal. A permutation takes just one line. A second argument by digit products shows how diagonal mixed cumulants produce poles of unbounded order. For ordinary palindromes we determine every pole, its top coefficient, and the limiting planar distribution of zeros.}%
{若左右数字各自均匀，能否从狄利克雷级数的普通留数识别远处数字间的依赖？在各镜像数字对独立的模型中，只需 $b-1$ 条竖线上的留数即可恢复联合分布，并允许一定的平均误差。这个深度最优。置换只需一条线。另用数字乘积证明对角混合累积量如何产生无界阶的极点。对普通回文数，本文确定全部极点、最高阶系数和零点在平面上的极限分布。}}%
{\Bi{palindromes, Dirichlet series, residues, inverse problems, cumulants}{回文数，狄利克雷级数，留数，反问题，累积量}}

\section{\Bi{What the residues determine}{留数能确定什么}}
\Bi{Fix an integer $b\ge2$, write $L=\log b$ and let $P$ be a doubly stochastic matrix indexed by $0,\ldots,b-1$. Draw the outside digits $(A,Y)$ with probability $P_{ay}/b$ at $(a,y)$, and proceed inwards with independent copies. An unpaired centre is independent and uniform. Write $N_n$ for the integer obtained from $n$ digits, including possible leading zeros. Put $x_n=N_n/b^n$, $x_0=0$. Let $\mu_n$ be its law and $\nu_n$ its submeasure obtained by retaining draws with first digit nonzero, without renormalising. Put $w_0=1,w_1=\sqrt b$ and extend with period two.}%
{固定整数 $b\ge2$，写 $L=\log b$。设 $P$ 为行列均编号 $0,\ldots,b-1$ 的双随机矩阵。最外两位 $(A,Y)$ 取 $(a,y)$ 的概率为 $P_{ay}/b$，向内各对按同一规律独立抽取。落单的中心位独立均匀。记允许前导零的 $n$ 位串表示的整数为 $N_n$，令 $x_n=N_n/b^n$，$x_0=0$。其分布记为 $\mu_n$，仅保留首位非零的样本所得的子测度记为 $\nu_n$，不重新归一化。令 $w_0=1,w_1=\sqrt b$，以二为周期延拓。}
\begin{equation}\label{def}
 D_P(s)=\sum_{n\ge1} w_n b^{n(1/2-s)}\nu_n(x^{-s}),\qquad
 s_{q,k}=\tfrac12-q+\frac{\pi\ii k}{L}.
\end{equation}
\Bi{Here $k\in\Z$ and $q\in\frac12\Z_{\ge0}$. The mass of $\nu_n$ is $1-1/b$ and its support lies in $[1/b,1]$. Thus the abscissa of absolute convergence is $1/2$. Each word of positive leading digit has weight $\prod P_{ay}$ over its pairs in the ordinary Dirichlet series. For a permutation $Y=\sigma(A)$ it has weight zero or one. This rule is directed. Imposing the rule in both directions restricts the paired alphabet to $\sigma^2(a)=a$ and the centre to fixed points. That different model is outside our theorems. The identity gives $D_b$, the series of positive base-$b$ palindromes.}%
{这里 $k\in\Z$，$q\in\frac12\Z_{\ge0}$。$\nu_n$ 的质量为 $1-1/b$，支集包含在 $[1/b,1]$ 内，故绝对收敛横坐标是 $1/2$。在通常的狄利克雷级数中，首位非零的每个字串权重等于所有数字对的 $P_{ay}$ 之积。置换 $Y=\sigma(A)$ 的权重为零或一。这是有向规则。若两向同时施加规则，配对字母表将收缩到 $\sigma^2(a)=a$，中心位限于不动点。本文的定理不涵盖这种变化。恒等置换给出正回文数的级数 $D_b$。}

\begin{thm}\label{inv}
\Bi{$D_P$ extends meromorphically to the plane with possible poles only at \eqref{def}. Write $R_{q,k}(P)$ for its ordinary residue, zero at regular points. Suppose for two tables $P,P'$ and each integer $1\le q\le Q$ that}%
{$D_P$ 可亚纯延拓至全平面，仅在式~\eqref{def} 的格点可能有极点。以 $R_{q,k}(P)$ 记普通留数，正则点取零。若两表 $P,P'$ 对每个整数 $1\le q\le Q$ 均满足}
\begin{equation}\label{noise}
 \sum_{|k|\le K}|R_{q,k}(P)-R_{q,k}(P')|=o(K^{2q}),
\end{equation}
\Bi{then the first $Q$ conditional moments of $Y$ coincide in every row. Thus $Q=b-1$ identifies the table, and $Q=1$ identifies a permutation. For each $1\le Q\le b-1$ distinct strictly positive tables can agree in \emph{all} principal parts to the right of $\Re s=1/2-Q$ while differing in a moment of order $Q$.}%
{则每一行中 $Y$ 的前 $Q$ 阶条件矩相同。因此 $Q=b-1$ 足以确定整张表，$Q=1$ 足以确定置换。对每个 $1\le Q\le b-1$，存在两张不同的严格正表，在 $\Re s=1/2-Q$ 以右的全部主部相同，却有不同的 $Q$ 阶条件矩。}
\end{thm}
\Bi{One may discard any finite set of frequencies on each line. The hypothesis uses only coefficients of $(s-s_{q,k})^{-1}$, even at multiple poles. In particular, permuting the right digits can preserve the covariance and all the highest coefficients in the next theorem while changing the ordinary residues. For example, the base-three images $(1,0,2)$ and $(0,2,1)$ both give covariance $1/3$.}%
{每条线都可任意删掉有限个频率。即使在重极点，条件也只用 $(s-s_{q,k})^{-1}$ 的系数。特别地，改变右侧的置换可以保持协方差及下述最高阶系数，普通留数却会变化。例如三进制的两个像列 $(1,0,2)$ 和 $(0,2,1)$ 都有协方差 $1/3$。}

\begin{thm}\label{pal}
\Bi{For $D_b$ the poles are exactly $s_{r,k}$ with $r\in\Z_{\ge0}$, of order $r+1$. Let $C=(b^2-1)/(12b)$, $\eps=(-1)^k$, $s_*=s_{r,k}$ and $(s)_j=s(s+1)\cdots(s+j-1)$ with $(s)_0=1$. Then}%
{$D_b$ 的极点恰是 $r\in\Z_{\ge0}$ 的 $s_{r,k}$，阶为 $r+1$。令 $C=(b^2-1)/(12b)$，$\eps=(-1)^k$，$s_*=s_{r,k}$，$(s)_j=s(s+1)\cdots(s+j-1)$，$(s)_0=1$。则}
\begin{equation}\label{leading}
 A_{r,k}=\lim_{s\to s_*}(s-s_*)^{r+1}D_b(s)
 =\frac{(1+\eps\sqrt b)C^r}{(2L)^{r+1}}
 (s_*)_{2r}\frac{b^{s_*+2r-1}-1}{s_*+2r-1}.
\end{equation}
\Bi{For general $P$ with nonzero covariance the same integer lines have these orders with $C$ replaced by $\operatorname{Cov}(A,Y)/b$. Additional half steps are allowed.}%
{对协方差非零的一般表 $P$，把 $C$ 换成 $\operatorname{Cov}(A,Y)/b$，同样的整数列有相同阶数。另可能出现半步列。}
\end{thm}

\say{Background.}{背景。}
\Bi{For a fixed missing-digit alphabet Burnol \cite[Prop.~7.2]{Burnol} relates real residues to a generating function. Its quotient recovers the power sums of the allowed digits when the alphabet size is known. Here even the two marginal laws are fixed. We use the ordinary residues at nonreal points to see the dependence within a pair. The covariance condition for digit permutations also occurs in discrepancy estimates for scrambled Hammersley sets \cite{Kritzinger}. Section~\ref{prod} identifies what replaces covariance when it vanishes.}%
{对于固定的缺位数字表，Burnol~\cite[命题~7.2]{Burnol} 把实轴留数与一个生成函数联系起来。已知字母表大小时，用其商式即可恢复允许数字的幂和。本文中两侧边缘分布都已固定，利用非实点的普通留数识别一对数字内的依赖。置换的协方差条件也出现在扰乱的 Hammersley 点集的差异估计中~\cite{Kritzinger}。第~\ref{prod} 节说明协方差消失之后哪个量起作用。}


\section{\Bi{Counting and the first line}{计数与第一列}}
\Bi{Let $P_b(x)$ count positive palindromes up to real $x\ge1$. We recall the prefix count \cite{Count,Races}. Put $d=1+\lfloor\log_b x\rfloor$, $m=\lfloor d/2\rfloor$, $h=\lfloor x/b^m\rfloor$. Reflect $h$ without repeating the centre when $d$ is odd. Write $e=1$ if the resulting palindrome is at most $x$, and $e=0$ otherwise. Each of the lengths $2j-1,2j$ contributes $(b-1)b^{j-1}$. There are $2b^m-2$ shorter words for odd $d$, and $b^m+b^{m-1}-2$ for even $d$. Add the smaller prefixes and $e$ to get}%
{设 $P_b(x)$ 计数不超过实数 $x\ge1$ 的正回文数。回顾前缀计数~\cite{Count,Races}。令 $d=1+\lfloor\log_b x\rfloor$，$m=\lfloor d/2\rfloor$，$h=\lfloor x/b^m\rfloor$。镜像 $h$，奇长度时不重复中心。若所得回文数不超过 $x$，取 $e=1$，否则取零。长度 $2j-1,2j$ 各有 $(b-1)b^{j-1}$ 个。长度小于 $d$ 的个数，奇数情形为 $2b^m-2$，偶数情形为 $b^m+b^{m-1}-2$。加上较小前缀数和 $e$ 得}
\[
 P_b(x)=b^m+h-2+e=\sqrt x F(\log_{b^2}x)-E(x),\quad
 E(x)=2+\{x/b^m\}-e\in[1,3).
\]
\Bi{Indeed $m$ is the nearest integer to $\log_{b^2}x$ with ties rounded up, so $F(t)=2\cosh(L\operatorname{dist}(t,\Z))$. This includes powers of $b$. Integrating on $[-1/2,1/2]$ gives the coefficients in the basis $\exp(2\pi\ii kt)$,}%
{事实上 $m$ 是离 $\log_{b^2}x$ 最近的整数，平局向上取，故 $F(t)=2\cosh(L\operatorname{dist}(t,\Z))$。这也涵盖进制幂。在 $[-1/2,1/2]$ 上积分得基 $\exp(2\pi\ii kt)$ 下的系数}
\[
 c_k=\frac{2(-1)^k(b-1)L}{\sqrt b(L^2+4\pi^2 k^2)}.
\]
\Bi{Absolute summability and uniqueness give uniform convergence to $F$ including the corners. Every phase is approached by $\lfloor b^{2(j+t)}\rfloor$ as $j\to\infty$. Thus the cluster set of $P_b(n)/\sqrt n$ is $[2,\sqrt b+1/\sqrt b]$. Under $dx/(x\log X)$ on $[1,X]$, the phase tends to uniform measure modulo one and the mean scaled error is at most $6/\log X$. The limiting law is $2\cosh(LU)$ with $U$ uniform on $[0,1/2]$. Its distribution function inside this interval of values, density, mean and second moment are respectively}%
{绝对可和性与唯一性给出到 $F$ 的一致收敛，包括折点。取 $\lfloor b^{2(j+t)}\rfloor$，令 $j\to\infty$，可逼近每个相位。故 $P_b(n)/\sqrt n$ 的聚点集是 $[2,\sqrt b+1/\sqrt b]$。在 $[1,X]$ 的测度 $dx/(x\log X)$ 下，相位模一趋向均匀分布，缩放后的误差均值至多 $6/\log X$。极限律是 $2\cosh(LU)$，其中 $U$ 在 $[0,1/2]$ 均匀。值域内部的分布函数、密度、均值与二阶矩依次为}
\[
 \frac{2\operatorname{arcosh}(y/2)}L,\quad \frac{2}{L\sqrt{y^2-4}},\quad
 \frac{2(b-1)}{\sqrt b L},\quad 2+\frac{b-b^{-1}}L.
\]
\Bi{For $\Re s>1/2$, integrate $sP_b(x)x^{-1-s}$ from one to infinity. Absolute convergence permits both interchanges. The result}%
{对 $\Re s>1/2$，将 $sP_b(x)x^{-1-s}$ 从一积到无穷。绝对收敛允许两次交换。所得等式}
\[
 D_b(s)=s\sum_k\frac{c_k}{s-s_{0,k}}-s\int_1^\infty E(x)x^{-s-1}\dd x
\]
\Bi{continues normally away from poles to $\Re s>0$, with residues $s_{0,k}c_k=(-1)^k(b-1)/(\sqrt b(L-2\pi\ii k))$.}%
{在 $\Re s>0$ 避开极点后局部正规收敛，留数为 $s_{0,k}c_k=(-1)^k(b-1)/(\sqrt b(L-2\pi\ii k))$。}

\section{\Bi{An expansion in distributions}{分布意义下的展开}}\label{expand}
\Bi{For $t\ge0$ integral put $m_t(a)=\E(Y^t\mid A=a)/t!$. A superscript $+$ on a digit sum deletes $a=0$ while keeping the divisor $b$. Define}%
{对非负整数 $t$ 令 $m_t(a)=\E(Y^t\mid A=a)/t!$。数字和上标 $+$ 表示删去 $a=0$ 并保留除数 $b$。定义}
\[
 T_t f(x)=b^{-1}\sum_a m_t(a) f^{(t)}((a+x)/b),\quad T=T_0,\qquad
 J_j(f)=\int_0^1 f^{(j)}(x)\dd x .
\]
\Bi{As $x_{n+2}=(A+x_n)/b+b^{-n-2}Y$ in distribution, for each $h\ge0$}%
{由分布恒等式 $x_{n+2}=(A+x_n)/b+b^{-n-2}Y$，对每个 $h\ge0$ 有}
\begin{equation}\label{taylor}
 \mu_{n+2}=\sum_{t=0}^h b^{-(n+2)t}\mu_n T_t+e_{n,h},\qquad
 |e_{n,h}(f)|\le\frac{((b-1)b^{-n-2})^{h+1}}{(h+1)!}\|f^{(h+1)}\|_\infty .
\end{equation}
\Bi{For $\nu_{n+2}$ use $T_t^+$ and the corresponding remainder with the same bound. Taylor segments lie in $[1/b,1]$ in this case.}%
{对 $\nu_{n+2}$ 换用 $T_t^+$ 及同界的相应余项。这时泰勒线段均在 $[1/b,1]$ 内。}

\begin{lem}\label{dist}
\Bi{For each parity $p$ and integer $H\ge0$ we have, as $n\equiv p\bmod 2$ tends to infinity,}%
{固定奇偶性 $p$ 和整数 $H\ge0$。沿 $n\equiv p\bmod 2$ 趋于无穷时有}
\[
 (\mu_n,\nu_n)=\sum_{j=0}^H b^{-jn/2}(M_{pj}(n),U_{pj}(n))
       +O_H(b^{-(H+1/2)n/2}).
\]
\Bi{The bound holds in the dual norm of $C^{H+2}$ on the respective intervals. The coefficients are polynomials in $n$ of degree at most $\lfloor j/2\rfloor$. The terms at $j=0$ are Lebesgue measure on each interval. At fixed parity, suppressing $p$,}%
{误差以各自区间上 $C^{H+2}$ 的对偶范数计。系数为关于 $n$ 次数至多 $\lfloor j/2\rfloor$ 的多项式，零层是各区间的勒贝格测度。固定奇偶性，略去 $p$，有}
\begin{equation}\label{rec}
 M_j(n+2)=\sum_{2t\le j}b^{j-2t} M_{j-2t}(n)T_t .
\end{equation}
\Bi{For $U_j(n+2)$ keep $M$ on the right and use $T_t^+$.}%
{对 $U_j(n+2)$，右侧仍用 $M$，将算子换为 $T_t^+$。}
\end{lem}
\begin{prf}
\Bi{Let $p_0=1$, $p_d'=p_{d-1}$ and $J_0(p_d)=0$ for $d>0$. Then $J_i(p_d)=\delta_{id}$, $J_iT=b^{-i}J_i$ and $Tp_d=b^{-d}p_d$ by integration and differentiation. A complex function of mean zero has supremum bounded by the supremum of its derivative, by integrating differences. Thus $\|p_d\|_{C^a}\le1$ in the maximum norm. With $a=H+2$, $\Pi_i=p_iJ_i$ and $Q_a=I-\sum_{i<a}\Pi_i$, the derivatives below order $a$ of $T^uQ_af$ all have zero mean. Hence}%
{令 $p_0=1$，$p_d'=p_{d-1}$，$d>0$ 时 $J_0(p_d)=0$。积分和求导给出 $J_i(p_d)=\delta_{id}$，$J_iT=b^{-i}J_i$，$Tp_d=b^{-d}p_d$。对零均值复函数积分函数差，其上确界范数不超过导数的上确界范数。故用最大范数有 $\|p_d\|_{C^a}\le1$。记 $a=H+2$，$\Pi_i=p_iJ_i$，$Q_a=I-\sum_{i<a}\Pi_i$，则 $T^uQ_af$ 低于 $a$ 阶的各导数均为零均值。因此}
\[
 \|T^uQ_a\|_{C^a\to C^a}\le b^{-au},\qquad
 V(z)=(I-z^2T)^{-1}=\sum_{i<a}\frac{\Pi_i}{1-z^2 b^{-i}}
               +\sum_{u\ge0}z^{2u} T^u Q_a
\]
\Bi{in $|z|<b^{a/2}$, by the top derivative and a norm convergent geometric series. Put $G(z)=\sum_{n\ge0}z^n\mu_n$. For $h=\lfloor H/2\rfloor$, summation of \eqref{taylor} gives}%
{在 $|z|<b^{a/2}$ 成立，这里只用了最高阶导数和范数收敛的几何级数。令 $G(z)=\sum_{n\ge0}z^n\mu_n$。取 $h=\lfloor H/2\rfloor$，对式~\eqref{taylor} 求和得}
\begin{equation}\label{G}
 G(z)=\left(\mu_0+z\mu_1+z^2\sum_{n\ge0}z^ne_{n,h}
     +z^2\sum_{t=1}^h b^{-2t}G(z/b^t)T_t\right)V(z).
\end{equation}
\Bi{Induct on $H$. The remainder is holomorphic for $|z|<b^{h+1}$. The smaller argument uses level $H-2t$ and $H-2t+2+t\le H+2$ derivatives. Thus all products are continuous compositions in Banach spaces and give a meromorphic continuation to $|z|<b^{(H+1)/2}$. Different levels agree on smooth tests by uniqueness from $|z|<1$. At $\pm b^{j/2}$ the pole order is at most $1+\lfloor j/2\rfloor$, since each scaling consumes at least two indices and $V$ adds at most one order. The outer sum follows from \eqref{taylor} with $T_t^+$, now including $t=0$ with no further inverse.}%
{对 $H$ 归纳。余项在 $|z|<b^{h+1}$ 全纯。缩小后的自变量调用 $H-2t$ 层，只用 $H-2t+2+t\le H+2$ 阶导数。因此各乘积都是巴拿赫空间中的连续复合，在 $|z|<b^{(H+1)/2}$ 给出亚纯延拓。不同层对光滑测试在 $|z|<1$ 相同，由唯一性彼此相容。在 $\pm b^{j/2}$ 处极点至多 $1+\lfloor j/2\rfloor$ 阶，因为每次缩放至少消耗两个指标，$V$ 至多增加一阶。外层直接用式~\eqref{taylor} 的 $T_t^+$ 版本，包括 $t=0$，无须再取逆。}

\Bi{Subtract the principal parts and use Cauchy's estimate on $|z|=b^{(H+1/2)/2}$. The binomial series gives exactly the asserted polynomials. The uniform left half of the digits gives weak convergence to Lebesgue measure by Riemann sums. Uniqueness of the expansion on each parity gives \eqref{rec} by comparison.}%
{减去各主部，在 $|z|=b^{(H+1/2)/2}$ 上用柯西估计。二项展开恰给出所述多项式。左半数字均匀，由黎曼和知弱极限为勒贝格测度。每种奇偶性下展开唯一，比较系数即得式~\eqref{rec}。}
\end{prf}


\say{All principal parts.}{全部主部。}
\Bi{Write $U_{pj}(n)=\sum_l n^l U_{pj,l}$ and put $s_*=s_{j/2,k}$. Substituting Lemma~\ref{dist} into \eqref{def} gives a holomorphic remainder for $\Re s>1/2-(H+1/2)/2$ by local uniform convergence. For $u=s-s_*$ the coefficient of $u^{-d}$, $d\ge1$, is}%
{写 $U_{pj}(n)=\sum_l n^l U_{pj,l}$，取 $s_*=s_{j/2,k}$。将引理~\ref{dist} 代入式~\eqref{def}，由局部一致收敛，余项在 $\Re s>1/2-(H+1/2)/2$ 全纯。令 $u=s-s_*$，则 $u^{-d}$ 的系数为（$d\ge1$）}
\begin{equation}\label{pp}
 a_{j/2,k,d}=\sum_{p=0}^1 w_p(-1)^{pk}
 \sum_{l\ge d-1}\frac{l!\ U_{pj,l}\big(x^{-s_*}(-\log x)^{l+1-d}\big)}
 {2L^{l+1}(l+1-d)!}.
\end{equation}
\Bi{Indeed summing $n^l e^{-nLu}$ along one parity amounts to applying $(-L^{-1}\partial_u)^l$ to a geometric series with principal part $1/(2Lu)$. Formula \eqref{G} computes $U$ by taking principal parts of the length series. In particular \eqref{pp} includes variation of the test function. The recursion involves convergent series of functionals. It does not put all lower coefficients in a field generated by elementary constants.}%
{事实上，按一种奇偶性求和 $n^l e^{-nLu}$，相当于对主部为 $1/(2Lu)$ 的几何级数施加 $(-L^{-1}\partial_u)^l$。由式~\eqref{G} 取长度级数的主部可计算 $U$。特别是式~\eqref{pp} 计入了测试函数的变化。递推涉及收敛的泛函级数，尚未确定全部低阶系数能否用初等常数表示。}

\begin{prf}[\Bi{First proof of Theorem~\ref{pal}}{定理~\ref{pal} 的第一种证明}]
\Bi{Let $C_P=\operatorname{Cov}(A,Y)/b$. The leading coefficient of $n^r$ in $M_{2r}$ equals $h_rJ_{2r}$. Indeed a functional fixed by $b^jT$ on the right is proportional to $J_j$, by the projection and contraction above. The same argument shows that polynomial solutions of the homogeneous recurrence are constant multiples of $J_j$ by comparing the next coefficient on $p_j$. Here $h_0=1$. Comparing $n^{r-1}$ on $p_{2r}$ in \eqref{rec} gives}%
{令 $C_P=\operatorname{Cov}(A,Y)/b$。$M_{2r}$ 的 $n^r$ 系数等于 $h_rJ_{2r}$。事实上由上述投影和收缩估计，右乘 $b^jT$ 不变的泛函必为 $J_j$ 的倍数。再将下一项系数作用在 $p_j$ 上，可知齐次递推的多项式解只能是 $J_j$ 的常数倍。这里 $h_0=1$。在式~\eqref{rec} 中比较 $p_{2r}$ 上 $n^{r-1}$ 项得}
\[
 2r h_r=b^{2r-2}h_{r-1}J_{2r-2}(T_1p_{2r})=C_P h_{r-1}.
\]
\Bi{In the last equality the derivative leaves $p_1((a+x)/b)$, of mean $(a-(b-1)/2)/b$. Terms with $t\ge2$ have lower degree. Thus $h_r=(C_P/2)^r/r!$, and for $U_{2r}$ the integral of the derivative is simply restricted to $[1/b,1]$. Now \eqref{pp} gives \eqref{leading}. For $r\ge1$ the last two factors simplify to $(s_*)_{2r-1}(\eps b^{r-1/2}-1)$. All factors are nonzero when $C_P\ne0$.}%
{最后一步中求导留下 $p_1((a+x)/b)$，其均值为 $(a-(b-1)/2)/b$。$t\ge2$ 的项次数更低。因此 $h_r=(C_P/2)^r/r!$，在 $U_{2r}$ 中只须把导数积分限于 $[1/b,1]$。由式~\eqref{pp} 得式~\eqref{leading}。当 $r\ge1$ 时最后两个因子化为 $(s_*)_{2r-1}(\eps b^{r-1/2}-1)$。当 $C_P\ne0$ 时各因子均非零。}

\Bi{For palindromes use the padded variable $x_n+b^{-n}/2$. Complementing all digits reflects it about $1/2$. In \eqref{taylor} replace $Y$ by $Y-(b-1)/2$ for the padded recurrence and by $Y-b/2$ for the uncentred outer measure. For the padded law the new $T_t$ preserve reflection symmetry by the substitution $a\mapsto b-1-a$. Symmetrising the test removes all odd projections since $p_j(1-x)=(-1)^jp_j(x)$. The outer formula can shift only by even indices. This excludes all odd $j$, and $C_P=C$.}%
{对回文改用补零变量 $x_n+b^{-n}/2$。逐位取补使它关于 $1/2$ 对称。式~\eqref{taylor} 的补零递推把 $Y$ 换为 $Y-(b-1)/2$，未中心化的外层则换为 $Y-b/2$。在补零递推中，换元 $a\mapsto b-1-a$ 可见新算子 $T_t$ 保持反射对称性。又 $p_j(1-x)=(-1)^jp_j(x)$，故对称化测试函数消去全部奇投影。外层公式只平移偶数个指标。这就排除了所有奇 $j$，而 $C_P=C$。}
\end{prf}

\section{\Bi{Recovering the joint law}{恢复联合分布}}\label{inverse}
\begin{prf}[\Bi{Proof of Theorem~\ref{inv}}{定理~\ref{inv} 的证明}]
\Bi{Induct on $q$. For all integers $0\le t<q$ suppose both the row moments and the polynomials $M_{p,2t}$ agree. This holds initially. Fix a parity, set $B=b^q$, $d_a=m_q(a)-m'_q(a)$ and write $R(n)$ for the difference of the two $M_{p,2q}(n)$. By \eqref{rec},}%
{对 $q$ 归纳。设所有整数 $0\le t<q$ 的行矩和多项式 $M_{p,2t}$ 均相同。初始情形成立。固定奇偶性，令 $B=b^q$，$d_a=m_q(a)-m'_q(a)$，$R(n)$ 为两表的 $M_{p,2q}(n)$ 之差。由式~\eqref{rec}，}
\begin{align}
 R(n+2)&=B^2 R(n)T+H,\label{diff}\\
 H(f)&=\sum_a d_a\left(f^{(q-1)}((a+1)/b)-f^{(q-1)}(a/b)\right).\nonumber
\end{align}
\Bi{Only even indices enter. Taking the difference at step two gives a homogeneous recurrence. Thus $R(n)=n c J_{2q}+\beta$, with $c,\beta$ possibly depending on parity. The outer difference at length $n$ is}%
{这里只有偶指标。对步长二取差，得到齐次递推，故 $R(n)=n c J_{2q}+\beta$，其中 $c,\beta$ 可依赖奇偶性。长度 $n$ 的外层差为}
\[
 (n-2)c B^2 J_{2q}T^+ + B^2\beta T^+ + H^+ .
\]
\Bi{The first term is supported on the endpoints of $[1/b,1]$, and the last on the digit boundaries.}%
{第一项仅支持于 $[1/b,1]$ 两端，末项仅支持于数字格分点。}

\say{Localising the residues.}{留数的局部化。}
\Bi{On the circle of length two form a distribution $\mathcal D$ by summing over $p,l$ the differences of $U_{p,2q,l}$ applied to}%
{在周长二的圆上构造分布 $\mathcal D$，把两表的 $U_{p,2q,l}$ 之差作用在下式上，再对 $p,l$ 求和，}
\[
 w_p x^{q-1/2}(-\log_b x)^l\varphi(p-\log_b x).
\]
\Bi{By \eqref{pp}, $\mathcal D(e^{\pi\ii k u})=2L(R_{q,k}(P)-R_{q,k}(P'))$. The open half circles separate the parities. For any $\psi\in C_c^\infty(0,1)$, $m\ge1$, put $\la=b^{-m}$. Choose $\varphi$ supported on the half circle of the chosen parity by requiring}%
{由式~\eqref{pp}，$\mathcal D(e^{\pi\ii k u})=2L(R_{q,k}(P)-R_{q,k}(P'))$。两个开半圆分开了奇偶性。任取 $\psi\in C_c^\infty(0,1)$，$m\ge1$，令 $\la=b^{-m}$。在所选半圆上如下定义 $\varphi$，其余处取零，}
\[
 w_p x^{q-1/2}\varphi(p-\log_b x)
       =\psi(1-(1-x)/\la),\qquad 1/b\le x\le1 .
\]
\Bi{Its support has length $O(\la)$ and derivatives of order $i$ are $O_i(\la^{-i})$. Its Fourier coefficients are bounded by $C_N\la(1+\la|k|)^{-N}$ by integration by parts. Sum first over $|k|\le1/\la$, then over successive dyadic shells. With $N>2q$, \eqref{noise} gives $\mathcal D(\varphi)=o(\la^{1-2q})$ as $m\to\infty$. The Fourier expansion is legitimate in every fixed smooth norm.}%
{其支集长度为 $O(\la)$，$i$ 阶导数为 $O_i(\la^{-i})$。分部积分使傅里叶系数以 $C_N\la(1+\la|k|)^{-N}$ 为上界。先求和 $|k|\le1/\la$，再按倍增区间求和。取 $N>2q$，由式~\eqref{noise} 得 $m\to\infty$ 时 $\mathcal D(\varphi)=o(\la^{1-2q})$。傅里叶展开在任意固定光滑范数中均合法。}

\Bi{Only the last open digit cell is tested. One application of the outer formula, then $m-1$ applications of \eqref{diff} to $\beta$ while the support still lies in that cell, give exactly}%
{测试只落在最后一个开数字格内。先用一次外层公式，再趁支集仍在该格内对 $\beta$ 用 $m-1$ 次式~\eqref{diff}，恰得}
\[
 \mathcal D(\varphi)=(B^2/b)^m\beta(\psi)=\la^{1-2q}\beta(\psi).
\]
\Bi{All endpoint terms disappear at each pullback, including the logarithmic term coming from the double pole. Thus $\beta$ is supported on $\{0,1\}$.}%
{每次拉回时端点项均消失，包括二阶极点产生的对数项。故 $\beta$ 仅支持在 $\{0,1\}$。}

\say{The endpoint equations.}{端点方程。}
\Bi{A finite-order functional supported there is a finite sum of endpoint derivatives. Indeed, a smooth function whose jets through that order vanish can be cut off near the endpoints with error tending to zero in the corresponding norm by Taylor's formula. Let $u,v$ multiply the derivatives of order $q-1$ at $0,1$ in $\beta$. Compare that order in $\beta+2cJ_{2q}=B^2\beta T+H$. Since $2q-1\ne q-1$ we obtain}%
{支集在两端的有限阶泛函是有限个端点导数的线性组合。事实上，若光滑函数至该阶的端点导数全为零，用泰勒公式可知在端点附近截去该函数的对应范数误差趋零。设 $\beta$ 中两端 $q-1$ 阶导数的系数分别为 $u,v$。在 $\beta+2cJ_{2q}=B^2\beta T+H$ 中比较该阶。由于 $2q-1\ne q-1$，得}
\[
 (1-B)u=-d_0,\quad (1-B)v=d_{b-1},\quad
 d_a-d_{a-1}=B(u+v)\quad(1\le a<b).
\]
\Bi{The progression has common difference $B(d_0-d_{b-1})/(B-1)$, necessarily zero. Column sums give $\sum d_a=0$. Hence $H=0$ and $R(n)=c'_p J_{2q}$. Now the residue difference times $2L$ equals}%
{该等差数列的公差为 $B(d_0-d_{b-1})/(B-1)$，只能为零。由列和得 $\sum d_a=0$。故 $H=0$，$R(n)=c'_p J_{2q}$。此时留数差乘 $2L$ 等于}
\[
 (c'_0+(-1)^k\sqrt b c'_1)
 (s_{q,k})_{2q-1}\big((-1)^k b^{q-1/2}-1\big).
\]
\Bi{On each parity of $k$ the last two factors together have magnitude comparable to $(1+|k|)^{2q-1}$. Thus \eqref{noise} forces both constants to vanish. This closes the induction. Interpolation at $0,\ldots,b-1$ recovers each row from its first $b$ moments including mass. For a permutation, equality of the conditional means already forces $\E\operatorname{Var}(Y\mid A)=0$ since those means have the same law as $Y$.}%
{在 $k$ 的每种奇偶性上，末两因子乘积的模与 $(1+|k|)^{2q-1}$ 同阶。由式~\eqref{noise} 知两常数皆为零，归纳闭合。在 $0,\ldots,b-1$ 上插值，由含质量在内的前 $b$ 个矩恢复每一行。若一张表是置换，则条件均值与 $Y$ 同分布，故另一张表只要条件均值相同就有 $\E\operatorname{Var}(Y\mid A)=0$。}

\say{Optimal depth.}{最优深度。}
\Bi{Put $v_a=(-1)^a\binom Qa$, taking zero for $a>Q$. Perturb the flat table to $P_{ay}=1/b+\theta v_a v_y$ for sufficiently small nonzero real $\theta$. Finite differences preserve all mixed moments of total degree below $2Q$, hence all moments of $x_n$ below that degree, for every $n$. Also each row moment of order less than $Q$ is unchanged. Induct in \eqref{rec} over every $j<2Q$. The difference is homogeneous, hence a constant multiple of $J_j$, and testing $x^j$ makes it zero. The outer coefficients agree as well. At order $Q$ the row moments differ since $\sum v_a a^Q=(-1)^Q Q!$. This proves sharpness.}%
{令 $v_a=(-1)^a\binom Qa$，$a>Q$ 时取零。将均匀表扰动为 $P_{ay}=1/b+\theta v_a v_y$，其中实数 $\theta$ 非零且充分小。由有限差分知，总次数低于 $2Q$ 的混合矩不变，故每个 $n$ 的 $x_n$ 低于该次数的矩不变。每行低于 $Q$ 阶的矩也不变。对所有 $j<2Q$ 在式~\eqref{rec} 中归纳。差满足齐次式，故为 $J_j$ 的常数倍，用 $x^j$ 测试即为零。外层系数也一致。由于 $\sum v_a a^Q=(-1)^Q Q!$，第 $Q$ 阶行矩不同。这证明了最优性。}
\end{prf}


\section{\Bi{Digit products and delayed multiple poles}{数字乘积与重极点的推迟}}\label{prod}
\Bi{We give an independent proof of continuation for the Dirichlet series. In particular it does not infer a meromorphic function from formal moments. Define the mixed cumulants by}%
{以下独立证明狄利克雷级数的延拓，避免从形式矩直接推断亚纯性。定义混合累积量}
\[
 g(u,v)=\log\frac{\E e^{-uA-vY}}{\E e^{-uA}\E e^{-vY}}
 =\sum_{a,c\ge1}\frac{(-1)^{a+c}\kappa_{ac}}{a!c!}u^a v^c
\]
\Bi{near zero. Let $d$ be the least $a\ge1$ with $\kappa_{aa}\ne0$, or $\infty$ if none exists.}%
{其中展开取在原点附近。令 $d$ 为使 $\kappa_{aa}\ne0$ 的最小正整数 $a$，若不存在则取 $\infty$。}

\begin{thm}\label{cum}
\Bi{At $s_{j/2,k}$ the order is at most $1+\lfloor j/(2d)\rfloor$, interpreted as one if $d=\infty$. For finite $d$ and each $m\ge1$ the order at $s_*=s_{md,k}$ is exactly $m+1$, with leading coefficient}%
{在 $s_{j/2,k}$ 处阶数至多为 $1+\lfloor j/(2d)\rfloor$，$d=\infty$ 时上界取一。若 $d$ 有限，则每个 $m\ge1$ 对应的 $s_*=s_{md,k}$ 处恰有 $m+1$ 阶极点，其最高系数为}
\[
 \frac{1+(-1)^k\sqrt b}{(2L)^{m+1}}
 \left(\frac{\kappa_{dd}}{b^d(d!)^2}\right)^m
 \int_{1/b}^1 (x^{-s_*})^{(2md)}\dd x .
\]
\Bi{Thus all poles are simple if and only if every diagonal mixed cumulant vanishes.}%
{因此，全部极点均为单极点当且仅当所有对角混合累积量消失。}
\end{thm}
\begin{prf}
\Bi{Write $n=2h+p\ge2$, $p=0,1$, $w=b^{-n/2}$ and $u_i=t b^{-i}$, $v_i=t b^{i-n-1}$, $t\ge0$. Define $g_+$ by replacing the joint numerator and the first marginal in $g$ by the corresponding expectations restricted to $A>0$, leaving the $Y$ marginal unchanged. Relative to independent uniform digits the exact Laplace transform is}%
{写 $n=2h+p\ge2$，$p=0,1$，$w=b^{-n/2}$，$u_i=t b^{-i}$，$v_i=t b^{i-n-1}$，$t\ge0$。把 $g$ 的联合期望和第一个边缘期望限于 $A>0$，保持 $Y$ 边缘期望不变，所得函数记为 $g_+$。以独立均匀数字为参照，拉普拉斯变换恰为}
\begin{equation}\label{lap}
 \nu_n(e^{-tx})=I(t)\frac{tw^2}{1-e^{-tw^2}}
 \exp\left(g_+(u_1,v_1)+\sum_{i=2}^h g(u_i,v_i)\right),\quad
 I(t)=\int_{1/b}^1 e^{-tx}\dd x .
\end{equation}
\Bi{At $t=0$ use the continuous value. The prefactor is the sum over the left endpoints of the independent digit grid, each with mass $b^{-n}$.}%
{在 $t=0$ 取连续值。前因子来自独立数字网格的左端点和，每点质量 $b^{-n}$。}

\say{Uniform truncation.}{一致截断。}
\Bi{Fix $J\ge1$. On $0\le t\le n^2$ the logarithm of the ratio to $I(t)$ admits an expansion in $w$ through order $J$ with error $O_J(w^{J+1}(1+n+|t|)^{C_J})$. The same holds on a fixed small complex disc about $t=0$. Here are details that keep the outer digits, for which $u_i$ need not be small. Expand in $v$ only through degree $J$. The coefficients and remainder constants are bounded uniformly for $u\ge0$, since the ratio uses the Laplace transform of $Y$ under a positive tilt of $A$ and $0\le Y<b$. For complex $t$ near zero all denominators stay away from zero. Also $\sum v_i^{J+1}=O_J((tw)^{J+1})$ on the real range. The first pair and the grid correction have ordinary expansions in $w^2$.}%
{固定 $J\ge1$。当 $0\le t\le n^2$ 时，左端与 $I(t)$ 之比的对数可按 $w$ 展开至 $J$ 次，误差为 $O_J(w^{J+1}(1+n+|t|)^{C_J})$。在 $t=0$ 附近的固定小复圆盘亦成立。说明如下。外侧的 $u_i$ 未必小，先只对 $v$ 展开到 $J$ 次。当 $u\ge0$ 时，系数和余项常数一致有界，因为比式用到给 $A$ 施加正权后的 $Y$ 的拉普拉斯变换，且 $0\le Y<b$。复数 $t$ 靠近零时各分母与零有正距离。在实区间上还有 $\sum v_i^{J+1}=O_J((tw)^{J+1})$。第一对和网格修正均按 $w^2$ 作通常展开。}

\Bi{For $1\le c\le J$ write $[v^c]g(u,v)$ as its Taylor polynomial at $u=0$ through degree $J$ plus $r_c(u)$. The latter contributes}%
{对 $1\le c\le J$，将 $[v^c]g(u,v)$ 写成在 $u=0$ 处的 $J$ 次泰勒多项式加 $r_c(u)$。后者贡献}
\[
 w^{2c}(t/b)^c\sum_{i=2}^{\infty} b^{ic}r_c(tb^{-i})
       +O_J((1+|t|)^{J+1+c} w^{J+1+c}).
\]
\Bi{Indeed $|r_c(u)|\ll_J |u|^{J+1}$ globally on the positive ray and locally on the disc. The omitted tail starts at $h+1$ and $b^{-h}=b^{p/2}w$. This proves normal convergence and polynomial growth of each coefficient. For the polynomial terms use}%
{事实上，在正实轴以及小圆盘内均有 $|r_c(u)|\ll_J |u|^{J+1}$。补入的尾项从 $h+1$ 开始，且 $b^{-h}=b^{p/2}w$。这也证明各系数的局部正规收敛及多项式增长。多项式部分用}
\[
 \sum_{i=2}^h u_i^a v_i^c
 =t^{a+c} b^{-c}w^{2c}\sum_{i=2}^h b^{(c-a)i}.
\]
\Bi{Off the diagonal this gives powers $2c$ and $a+c$ of $w$. On the diagonal the last sum is $(n-p)/2-1$. Thus the only terms containing $n$ explicitly in the logarithm are}%
{非对角时仅有 $w$ 的 $2c$ 和 $a+c$ 次幂。对角时末和为 $(n-p)/2-1$。故在对数中显含 $n$ 的项只有}
\[
 \frac n2\sum_{2a\le J}\frac{\kappa_{aa}}{b^a(a!)^2}t^{2a}w^{2a}.
\]
\Bi{Exponentiation preserves the error form, with a larger $C_J$ since the log tends uniformly to zero on the specified range. At degree $j$ the polynomial degree in $n$ is at most $\lfloor j/(2d)\rfloor$. At $j=2md$ its top term in the ratio is exactly the $m$th power of the first displayed diagonal term divided by $m!$.}%
{由于对数在指定范围一致趋零，取指数后只须增大 $C_J$，误差形式不变。在 $j$ 次项中，关于 $n$ 的次数至多为 $\lfloor j/(2d)\rfloor$。当 $j=2md$ 时，比式中的最高次项恰为上述首个非零对角项的 $m$ 次幂除以 $m!$。}

\say{Passage to complex powers.}{转到复幂。}
\Bi{Apply the normalised Mellin integral $\Gamma(s)^{-1}\int_0^\infty t^{s-1}(\cdot)\dd t$ termwise, initially for $\Re s>0$. The output on the left is $\nu_n(x^{-s})$. Each coefficient including $I(t)$ decays exponentially, and the true transform is at most $e^{-t/b}$. The tail beyond $n^2$ is negligible to every order. At zero subtract a Taylor polynomial of degree $M$ on a fixed short interval $[0,\delta]$ and integrate its monomials as $\delta^{s+i}/(s+i)$. The reciprocal gamma factor cancels their poles. Cauchy's estimate on a slightly larger disc gives the same error bound times $O(t^{M+1})$ for the subtracted remainder. Thus on any compact set, taking $M$ sufficiently large, the error is $O(w^{J+1}(1+n)^{C_J})$, with a compact-dependent constant.}%
{逐项施加归一化梅林积分 $\Gamma(s)^{-1}\int_0^\infty t^{s-1}(\cdot)\dd t$，先取 $\Re s>0$。左端成为 $\nu_n(x^{-s})$。计入 $I(t)$ 后各系数指数衰减，真实变换也至多 $e^{-t/b}$。超出 $n^2$ 的尾项小于任意固定阶。在零点附近的固定短区间 $[0,\delta]$ 减去 $M$ 次泰勒多项式，其各单项式的积分写成 $\delta^{s+i}/(s+i)$，伽马函数的倒数消去相应极点。在稍大圆盘上用柯西估计，减去多项式的余项界可另乘 $O(t^{M+1})$。故在任意紧集上，取充分大的 $M$，误差为 $O(w^{J+1}(1+n)^{C_J})$，常数可依赖紧集。}

\Bi{Summing in $n$ now gives meromorphic continuation by differentiated geometric series, with the stated orders. The transform of $t^{2md}I(t)$ is the integral in the theorem. The factor $m!$ cancels on summing $n^m$ and the integral is nonzero as in \eqref{leading}. For palindromes the invariance under simultaneous digit complementation gives $g(-u,-v)=g(u,v)$ near zero, so every off-diagonal term of odd total degree vanishes. This rules out the extra half steps independently and reproves Theorem~\ref{pal}.}%
{对 $n$ 求和，由几何级数求导即得亚纯延拓与所述阶数。$t^{2md}I(t)$ 的变换是定理中的积分。对 $n^m$ 求和消掉 $m!$，该积分如式~\eqref{leading} 中一样非零。对回文，同时取补的不变性使原点附近 $g(-u,-v)=g(u,v)$，所以非对角的奇数总次项消失。这独立排除了额外的半步列，并再次证明定理~\ref{pal}。}
\end{prf}

\begin{exmp}
\Bi{The sharpness tables of Section~\ref{inverse} have $d=Q$ for $\theta\ne0$ since their first changed mixed coefficient in the logarithm is $\theta u^Qv^Q/b$. A long delay occurs even for a deterministic permutation. In base nine, the images in order}%
{第~\ref{inverse} 节最优性例中 $\theta\ne0$ 时 $d=Q$，因为对数中首个变化的混合项是 $\theta u^Qv^Q/b$。即使是置换也会出现较长推迟。在九进制中依次取像}
\[
 (1,2,7,6,4,8,5,0,3)
 \quad\Longrightarrow\quad
 (\kappa_{11},\kappa_{22},\kappa_{33},\kappa_{44})
 =(0,0,0,282160/9).
\]
\Bi{To check, truncate $M=\sum_{a=0}^8\exp(au+\sigma(a)v)/9$ modulo $(u^5,v^5)$ and use $\sum_{i=1}^8(-1)^{i+1}(M-1)^i/i$ for its log. The first double poles have real part $-7/2$. In contrast, the base-four images $(1,3,0,2)$ give $\kappa_{11}=0$ and $\kappa_{22}=-1$, hence first double poles at $-3/2$.}%
{核对时将 $M=\sum_{a=0}^8\exp(au+\sigma(a)v)/9$ 按理想 $(u^5,v^5)$ 截断，取对数用 $\sum_{i=1}^8(-1)^{i+1}(M-1)^i/i$。首列二阶极点的实部为 $-7/2$。四进制置换 $(1,3,0,2)$ 则有 $\kappa_{11}=0$ 和 $\kappa_{22}=-1$，首列二阶极点实部为 $-3/2$。}
\end{exmp}


\section{\Bi{A sparse change with a natural boundary}{稀疏改动造成的自然边界}}
\begin{thm}\label{boundary}
\Bi{Number pairs from the outside, starting at one. Copy the left digit on the right, except at positions $i=2^j$, $j\ge1$, where the copy interchanges zero and one. Leave the centre free. The counting function differs from $P_b(x)$ by at most one at every $x$. The new series has the same principal parts as $D_b$ in $\Re s>-1/2$, but no meromorphic continuation across any point of the boundary line.}%
{从外向内给数字对编号，从一开始。把左侧数字复制到右侧，唯在 $i=2^j$，$j\ge1$ 的位置复制时交换零和一。中心位自由。所得计数函数在每个 $x$ 处与 $P_b(x)$ 相差至多一。新级数在 $\Re s>-1/2$ 和 $D_b$ 的主部完全相同，却无法跨过边界线上的任一点作亚纯延拓。}
\end{thm}
\begin{prf}
\Bi{For either rule each allowed left half, including any centre, determines a unique word. Only the prefix straddling the threshold can change the count. To compare the transforms, make the switches one pair at a time. At length $n=2h+p$ put $u=b^{-i}$, $v=b^{i-1-n}$. Write $Z$ for the contribution to $x_n$ of all other digits and $J$ for the nonzero leading digit indicator. For $f(x)=x^{-s}$ the change in the restricted expectation is}%
{两种规则中每个允许的左半串（含可能的中心）都恰有一种补全。只有临界前缀会改变计数。比较变换时每次只改一对。对长度 $n=2h+p$ 令 $u=b^{-i}$，$v=b^{i-1-n}$。以 $Z$ 记其余数字对 $x_n$ 的贡献，$J$ 为首位非零的指标。取 $f(x)=x^{-s}$，受限期望的改变量是}
\[
 \frac1b\E J\big(f(Z+u)+f(Z+v)-f(Z)-f(Z+u+v)\big)
 =-b^{-n-2}\E J f''(Z+uU+vV)
\]
\Bi{using independent uniform $U,V$ on $[0,1]$. Terms with $J=0$ are taken as zero. Couple the other leading digits to an infinite uniform expansion with digit $i$ set to zero, of value $Z_i$. The first $h$ digits agree, so $|Z-Z_i|\le b^{-h}$. Dropping $vV$ as well changes the last expectation by $O_K(b^{-h})$ on each compact $s$-set $K$. This bound is independent of earlier switches. Put}%
{其中 $U,V$ 在 $[0,1]$ 上独立均匀。$J=0$ 时项值约定为零。取一个无限均匀数字展开，将第 $i$ 位清零，并让前 $h$ 位与 $Z$ 相同，记其值为 $Z_i$。于是 $|Z-Z_i|\le b^{-h}$。同时删去 $vV$ 后，最后的期望在任意 $s$ 紧集 $K$ 上只改变 $O_K(b^{-h})$，此界与此前改动无关。记}
\[
 I_s=\int_{1/b}^1 f''(x)\dd x,\qquad
 E_i(s)=\E Jf''(Z_i+uU)-I_s=O_K(b^{-i}).
\]
\Bi{The estimate follows by replacing $U$ by an independent uniform digit. Thus $B(s)=\sum_{i=2^j,\ j\ge1}E_i(s)$ is entire with tail $O_K(b^{-h})$ beyond $h$. With $z=b^{-1/2-s}$ the difference of the new series and $D_b$ equals}%
{估计只需把 $U$ 换成独立均匀数字。因此 $B(s)=\sum_{i=2^j,\ j\ge1}E_i(s)$ 整，在 $h$ 之后的尾和为 $O_K(b^{-h})$。写 $z=b^{-1/2-s}$，新级数减去 $D_b$ 等于}
\[
 -\frac{1+\sqrt b z}{b^2(1-z^2)}
   \left(I_s\sum_{j\ge1} z^{2^{j+1}}+B(s)\right)+H(s).
\]
\Bi{Indeed each switch appears at all lengths $n\ge2i$. The errors, including the adjustment for the first few lengths, define $H$ holomorphic for $|z|<\sqrt b$ by the bound $O_K((n+1)b^{-n/2})$ after removing $b^{-n-2}$. At every root of unity of order a power of two the lacunary sum diverges radially, since all but finitely many phases equal one. These points are dense, so even meromorphic continuation across an arc is impossible. The multiplier is meromorphic and not identically zero, and $s\mapsto z$ is locally invertible. This proves the claim.}%
{事实上每个改动出现在所有 $n\ge2i$ 的长度中。去掉 $b^{-n-2}$ 后误差为 $O_K((n+1)b^{-n/2})$，连同前几项的调整给出在 $|z|<\sqrt b$ 全纯的 $H$。在阶为二的幂的每个单位根处，稀疏幂级数除有限项外相位均为一，径向发散。这些点稠密，故连跨过一段弧的亚纯延拓也不可能。乘子亚纯且不恒为零，$s\mapsto z$ 局部可逆。结论得证。}
\end{prf}

\section{\Bi{Growth, zeros and smoothing for palindromes}{回文级数的增长、零点与平滑求和}}\label{growth}
\begin{thm}
\Bi{The Nevanlinna characteristic satisfies $T(R,D_b)=2LR^3/(9\pi)+O_b(R^2)$. The zeros $\rho$ of $D_b$, counted with multiplicity, satisfy against continuous compactly supported tests on the plane}%
{奈望林纳特征函数满足 $T(R,D_b)=2LR^3/(9\pi)+O_b(R^2)$。对平面上连续紧支测试函数，$D_b$ 的零点 $\rho$ 按重数计满足}
\[
 R^{-3}\sum_\rho \delta_{\rho/R}
  \longrightarrow \frac L\pi(-\Re z)_+\,\dd A(z).
\]
\Bi{Here $A$ is planar area and $v_+=\max(v,0)$. In particular the number in $|s|\le R$ is asymptotic to $2LR^3/(3\pi)$.}%
{这里 $A$ 为平面面积，$v_+=\max(v,0)$。特别地，$|s|\le R$ 内零点个数渐近于 $2LR^3/(3\pi)$。}
\end{thm}
\begin{prf}
\Bi{The pole grid has cells of width one and height $\pi/L$. Integrating $1$ and $(-\Re s)_+$ over the left half disc and dividing by the cell area gives counts $LR^2/2+O_b(R)$ and $2LR^3/(3\pi)+O_b(R^2)$ without and with multiplicity. Indeed the boundary layer has bounded width and the weight differs from $r+1$ by a bounded amount in each cell. Integration of the second count against $\dd R/R$ gives the asserted main term for the integrated pole count.}%
{极点格的单元宽一、高 $\pi/L$。在左半圆盘积分 $1$ 和 $(-\Re s)_+$ 再除以格面积，分别得到不计重数与计重数的极点数 $LR^2/2+O_b(R)$ 和 $2LR^3/(3\pi)+O_b(R^2)$。因为边缘层宽度有界，且格内权与 $r+1$ 只差有界量。第二式对 $\dd R/R$ 积分即得积分极点数的主项。}

\Bi{For $|s|\le R+2$ at distance at least $c_b R^{-2}$ from the poles we claim $\log^+|D_b(s)|=O_b(R^2)$, $R\ge2$, for a fixed sufficiently small $c_b>0$. Use the centred version of \eqref{G} with $H=2q$, $q=\lceil R+4\rceil$, and the two arguments $\pm b^{1/2-s}$ to impose parity weights. After a cumulative scaling $b^{-a}$ the argument $u$ satisfies $|u|\le b^{q-a+1/2}$ at level $2(q-a)$. Only even projections occur. Each scalar denominator has modulus at least a constant times $R^{-2}$, by reducing the imaginary part modulo $\pi/L$ near a simple zero and using the reverse triangle inequality far away. The norm of $V$ is $O_b((q+1)R^2)$, its tail a geometric series of ratio at most $1/b$. The remainder sum inside \eqref{G} before the $u^2$ factor is bounded since $|u|b^{-(q-a+1)}\le b^{-1/2}$.}%
{在 $|s|\le R+2$ 且与极点距离至少为 $c_b R^{-2}$ 时有 $\log^+|D_b(s)|=O_b(R^2)$，这里 $R\ge2$，$c_b>0$ 为充分小的固定常数。用式~\eqref{G} 的中心化版本，取 $H=2q$，$q=\lceil R+4\rceil$，用两个自变量 $\pm b^{1/2-s}$ 配出奇偶权。累计缩放 $b^{-a}$ 后，层数为 $2(q-a)$，自变量满足 $|u|\le b^{q-a+1/2}$。只出现偶投影。各标量分母的模至少是常数乘 $R^{-2}$，这是因为在简单零点附近可将虚部模 $\pi/L$，远处用反三角不等式。$V$ 的范数为 $O_b((q+1)R^2)$，其尾部公比至多 $1/b$。式~\eqref{G} 中余项和在乘 $u^2$ 之前有界，因为 $|u|b^{-(q-a+1)}\le b^{-1/2}$。}

\Bi{Since $b^{-2t}\|T_t\|\le b^{-t}/t!$ between the indicated spaces, each level increases the maximum of one and all earlier norms by at most $\exp(O_b(q))$. There are $q+1$ levels. The outer formula has the same bounds and the required derivatives of $x^{-s}$ through order $2q+2$ cost at most $\exp(O_b(q\log q))$. This proves the claim. Some circle of radius $R'\in[R,R+1]$ avoids the excluded discs, by the unweighted count. Monotonicity of the characteristic now bounds it above by its value at $R'$ and below by the integrated pole count at $R$. For monotonicity multiply by a polynomial cancelling exactly the poles in a larger disc and apply Jensen's formula to the circular means of the log maximum of the two holomorphic moduli.}%
{在相应空间之间 $b^{-2t}\|T_t\|\le b^{-t}/t!$，每层使一与此前各范数的最大值至多乘上 $\exp(O_b(q))$，共有 $q+1$ 层。外层有同样界，$x^{-s}$ 至 $2q+2$ 阶的导数代价至多 $\exp(O_b(q\log q))$。这就证明了估计。由不计重数的计数，有半径 $R'\in[R,R+1]$ 的圆避开全部排除小盘。特征函数的上界取其在 $R'$ 的值，下界取 $R$ 处积分极点数。单调性可在更大盘中用恰好消去极点的多项式，把两个全纯函数模之最大值取对数，用詹森公式与次调和圆平均得到。}

\Bi{For the zeros form the entire function and comparison potential}%
{为研究零点，构造整函数和比较函数}
\[
 \Phi(s)=D_b(s)\prod_{r\ge0}(1-b^{1-2s-2r})^{r+1},
 \qquad V_0(s)=\tfrac L3(-\Re s)_+^3 .
\]
\Bi{The product converges locally normally and cancels exactly the poles. In $|s|\le R$ its log modulus is bounded above by}%
{乘积局部正规收敛，恰好消去极点。在 $|s|\le R$ 内，乘积的对数模上界为}
\[
 2L\sum_{r\ge0}(r+1)(1/2-\Re s-r)_++O_b(R^2)
 =V_0(s)+O_b(R^2),
\]
\Bi{by $\log(1+e^t)\le t_++e^{-|t|}$. Thus $\log|\Phi|\le V_0+O_b(R^2)$ everywhere, using the maximum principle inside the excluded discs. At each pole $s_*=s_{r,k}$ the opposite bound holds with the same error. The cancelled factor contributes $(2L)^{r+1}A_{r,k}$, whose log modulus is $O_b(R\log(2+R))$ by \eqref{leading} and the half-integer real parts. The remaining factors have moduli $|1-b^{2(r-j)}|^{j+1}$ for $j\ne r$, giving the stated sum up to $O_b(r+1)$. In particular $\log\max_{|s|\le R}|\Phi(s)|=LR^3/3+O_b(R^2)$ by taking $r=\lfloor R+1/2\rfloor$, $k=0$.}%
{这里用到 $\log(1+e^t)\le t_++e^{-|t|}$。在排除小盘内用最大值原理，得到处处 $\log|\Phi|\le V_0+O_b(R^2)$。在各极点 $s_*=s_{r,k}$ 处，反向估计有相同误差。消去极点后该因子贡献 $(2L)^{r+1}A_{r,k}$，由式~\eqref{leading} 和半整数实部，其对数模为 $O_b(R\log(2+R))$。其余因子模为 $|1-b^{2(r-j)}|^{j+1}$，$j\ne r$，得到上述和，误差 $O_b(r+1)$。特别地，取 $r=\lfloor R+1/2\rfloor$，$k=0$ 可知 $\log\max_{|s|\le R}|\Phi(s)|=LR^3/3+O_b(R^2)$。}

\Bi{Cover the disc by $O_b(R^2)$ discs of fixed radius centred on pole sites and on a unit mesh sufficiently far to the right where $\Phi$ is uniformly close to one. On each disc $V_0$ varies by $O_b(R^2)$. The submean inequality at the centre and the pointwise upper bound imply $\int |\log|\Phi|-V_0|\dd A=O_b(R^2)$ there. Scaling gives $R^{-3}\log|\Phi(Rz)|\to V_0(z)$ in local $L^1$. Apply the distributional Laplacian divided by $2\pi$. A zero of order $m$ contributes $m$ point masses by the fundamental solution $\log|z|$, whereas $\Delta V_0=2L(-\Re z)_+$. Positivity and smooth cutoffs extend convergence to continuous tests and to discs with null boundary measure.}%
{以极点格以及充分靠右、$\Phi$ 一致接近一的区域中的单位网格为中心，用 $O_b(R^2)$ 个固定半径的盘覆盖大盘。在每个小盘上 $V_0$ 的变化为 $O_b(R^2)$。由中心的次平均不等式与逐点上界，小盘内 $\int |\log|\Phi|-V_0|\dd A=O_b(R^2)$。缩放得 $R^{-3}\log|\Phi(Rz)|\to V_0(z)$ 在局部 $L^1$ 中收敛。施加分布拉普拉斯算子再除以 $2\pi$。由基本解 $\log|z|$，每个 $m$ 阶零点贡献 $m$ 个点质量，而 $\Delta V_0=2L(-\Re z)_+$。由正性和光滑截断可推广到连续测试及边界零测的圆盘。}
\end{prf}


\say{Smooth sums.}{平滑求和。}
\Bi{For $W\in C_c^\infty(0,\infty)$ put $\widehat W(s)=\int W(x)x^{s-1}\dd x$. For any integer $M\ge0$ and $0<\delta<1$, as $X\to\infty$ we have}%
{对 $W\in C_c^\infty(0,\infty)$ 令 $\widehat W(s)=\int W(x)x^{s-1}\dd x$。任给整数 $M\ge0$ 和 $0<\delta<1$，当 $X\to\infty$ 时有}
\begin{align*}
 \sum_{n\ {\rm pal.}} W(n/X)
 &=\sum_{r=0}^M X^{1/2-r}\sum_{j=0}^r (\log X)^j F_{r,j}(\log_{b^2}X)
   +O_{M,\delta,W,b}(X^{1/2-M-\delta}),\\
 F_{r,j}(u)&=\sum_{k\in\Z}\ee^{2\pi\ii ku}
 \sum_{d=j+1}^{r+1}\frac{a_{r,k,d}\widehat W^{(d-1-j)}(s_{r,k})}{j!(d-1-j)!}.
\end{align*}
\Bi{Indeed Fourier inversion in $\log x$ gives the Mellin integral of $D_b(s)\widehat W(s)X^s$ on $\Re s=1$, divided by $2\pi\ii$. Absolute convergence permits summation. On every fixed strip away from fixed small pole discs, \eqref{G} gives polynomial growth by compactness of the scaled arguments and the finite derivative bound. Cauchy integration on the disc boundaries gives polynomial growth in $k$ for all principal coefficients at fixed $r$. Integration by parts gives rapid decay of $\widehat W$ and all its derivatives on this strip. Moving to $\Re s=1/2-M-\delta$ along heights $\pm(N+1/2)\pi/L$ therefore kills the horizontal integrals and bounds the new vertical integral as stated. The residue series converge absolutely with every derivative. In particular the top log coefficient at frequency $k$ is $A_{r,k}\widehat W(s_{r,k})/r!$.}%
{事实上对 $\log x$ 用傅里叶反演，得到 $D_b(s)\widehat W(s)X^s$ 在 $\Re s=1$ 的梅林积分除以 $2\pi\ii$，绝对收敛允许求和。在固定竖带内避开固定小极点盘后，由缩放自变量的紧性和有限阶导数界，式~\eqref{G} 给出多项式增长。在小盘周界作柯西积分，固定 $r$ 时主部各系数至多按 $k$ 多项式增长。分部积分使 $\widehat W$ 及其各阶导数在该带快速衰减。因此沿高度 $\pm(N+1/2)\pi/L$ 移到 $\Re s=1/2-M-\delta$，水平积分趋零，新竖线给出所写余项。留数级数连同各阶导数绝对收敛。特别地，最高对数次在频率 $k$ 的系数为 $A_{r,k}\widehat W(s_{r,k})/r!$。}

\section{\Bi{Special values and arithmetic}{特殊值与算术}}
\begin{prop}\label{neg}
\Bi{For every integer $m\ge0$ the value $D_b(-m)$ is a rational function of $b$ over $\Q$. Its denominator at an integer $b$ divides}%
{对每个整数 $m\ge0$，$D_b(-m)$ 是 $b$ 的有理系数有理函数。在整数 $b$ 处其分母整除}
\[
 \prod_{r=0}^m (b^{2r+1}-1)^{1+\min(r,m-r)} .
\]
\Bi{For each prime $\ell\mid b$ these numbers, as $m$ varies, are the moments of one bounded $\Z_\ell$-valued measure on $\Z_\ell$.}%
{对每个素数 $\ell\mid b$，让 $m$ 变化，所得各值是 $\Z_\ell$ 上同一个有界 $\Z_\ell$ 值测度的矩。}
\end{prop}
\begin{prf}
\Bi{Let $P_m(t)$ generate by length the sums of $N_n^m$ over padded palindromes, including the empty word and taking $0^0=1$. Put $S_j=\sum_{a=0}^{b-1}a^j$. Adding the outside pair sends $N_n$ to $bN_n+a(1+b^{n+1})$, giving}%
{以 $P_m(t)$ 为按长度生成的补零回文 $N_n^m$ 的和，计入空串，规定 $0^0=1$。令 $S_j=\sum_{a=0}^{b-1}a^j$。外加一对后 $N_n$ 变成 $bN_n+a(1+b^{n+1})$，故}
\begin{align*}
 (1-b^{m+1}t^2)P_m(t)&=\mathbf1_{m=0}+t S_m\\
 &\quad+t^2\sum_{j<m}\binom mj b^j S_{m-j}
                 \sum_{i=0}^{m-j}\binom{m-j}i b^iP_j(b^it).
\end{align*}
\Bi{The positive-word series is $(1-b^m t^2)P_m(t)-\mathbf1_{m=0}(1+t)$ by deleting the zero pair. Its rational continuation at $t=1$ is $D_b(-m)$. Indeed weighting \eqref{def} by $t^n$ replaces the two length arguments by $\pm t b^{1/2-s}$. The centred proof gives possible divisors $1-t^2b^{1-2s-2r}=0$, none through $(-m,1)$. On $s=-m$ and on $t=1$ the continuations therefore give the same value by uniqueness from the respective convergence regions. Since $S_j$ is polynomial in $b$ over $\Q$, rationality follows. In particular}%
{删去零对，正回文的生成函数为 $(1-b^m t^2)P_m(t)-\mathbf1_{m=0}(1+t)$。它在 $t=1$ 的有理延拓值就是 $D_b(-m)$。事实上给式~\eqref{def} 加权 $t^n$，只须把两个长度变量换成 $\pm t b^{1/2-s}$。中心化证明只允许奇异集 $1-t^2b^{1-2s-2r}=0$，均不经过 $(-m,1)$。故沿 $s=-m$ 与沿 $t=1$ 从各自收敛域作唯一延拓，在此得到同一值。由于 $S_j$ 是 $b$ 的有理系数多项式，有理性得证。特别地，}
\[
 D_b(0)=-2,\qquad D_b(-1)=-\frac{b(b^2+b+2)}{2(b^2+b+1)}.
\]
\Bi{For the sharper denominator centre at $(b^n-1)/2$. Odd sums vanish. Denote the centred series at power $2j$ by $F_{2j}$. Expanding about the centre gives terms $F_{2j}(b^i t)$ with $0\le i\le m-2j$. The same recursion with centred digit $a-(b-1)/2$ divides by $1-b^{2(j+i)+1}t^2$ and descends to $(l,i+d)$ with $l<j$, $0\le d\le2(j-l)$. For fixed $r=j+i$, a descending path can visit only $0\le j\le\min(r,m-r)$, each at most once. Thus the indicated product with factors $1-b^{2r+1}t^2$ clears the variable denominators. The resulting polynomial has integer coefficients because its original power series does.}%
{为改进分母界，以 $(b^n-1)/2$ 为中心。奇次和消失，记中心 $2j$ 次级数为 $F_{2j}$。围绕中心展开得到 $F_{2j}(b^i t)$，其中 $0\le i\le m-2j$。用中心数字 $a-(b-1)/2$ 作同一递推，除以 $1-b^{2(j+i)+1}t^2$ 后降到 $(l,i+d)$，$l<j$，$0\le d\le2(j-l)$。固定 $r=j+i$，下降路径只能经过 $0\le j\le\min(r,m-r)$，且各至多一次。所以上述乘积换用因子 $1-b^{2r+1}t^2$ 即清去变元分母。所得多项式的原幂级数系数为整数，故多项式系数亦为整数。}

\Bi{For each residue class modulo $\ell^k$ sum its positive palindrome counts in order of length in $\Z_\ell$. Take $t_0=\lceil k/v_\ell(b)\rceil$. For $n\ge2t_0$ each final block of $t_0$ digits ending in a nonzero digit has $b^{\lceil n/2\rceil-t_0}$ completions and determines the residue. The counts tend to zero $\ell$-adically. These compatible sums define an integral on locally constant functions of norm at most one, extending by uniform approximation. The length truncations enjoy the same bound, so converge on continuous functions. At $x^m$, multiply the length identity by the clearing polynomial and specialise at one, where the polynomial is a unit. This gives the asserted moments.}%
{对模 $\ell^k$ 每个余类，在 $\Z_\ell$ 中按长度求和正回文计数。取 $t_0=\lceil k/v_\ell(b)\rceil$。当 $n\ge2t_0$ 时，每个末位非零的 $t_0$ 位尾块有 $b^{\lceil n/2\rceil-t_0}$ 种补全，且决定余类。故计数在 $\ell$ 进意义下趋零。这些相容的和在局部常值函数上给出范数至多一的积分，由一致逼近延拓。按长度截断也有相同界，故在连续函数上收敛。对 $x^m$ 将长度恒等式乘上清分母多项式，在一处代入，此时多项式值为单位，遂得所述各矩。}
\end{prf}

\begin{prop}
\Bi{Every $A_{r,k}$ is transcendental. Over $F=\overline{\Q}$ the field of all these coefficients is $F(L,\pi)$. That of all $c_k$ is $F(L,\pi^2)$.}%
{每个 $A_{r,k}$ 都是超越数。在 $F=\overline{\Q}$ 上，所有这些系数生成的域为 $F(L,\pi)$，全部 $c_k$ 生成的域为 $F(L,\pi^2)$。}
\end{prop}
\begin{prf}
\Bi{For $k=0$ use the transcendence of the logarithm of $b$ by Lindemann's theorem. Otherwise $u=\pi\ii k/L$ is transcendental by the Gelfond--Schneider theorem, since $u$ is nonreal and $b^u=\pm1$. For $r\ge1$ pair the opposite real shifts in $(s_*)_{2r-1}$, leaving $1/2-r+u$ times a nonzero real factor. Thus $A_{r,k}/\overline{A_{r,k}}$ is a nonconstant fractional linear function of $u$ with rational coefficients. The same holds for $r=0$ by the residue formula. This rules out an algebraic value. The coefficients at $r=0$, $k=0,1$ recover $L,\pi$ successively. The Fourier pair $c_0,c_1$ recovers $L,\pi^2$. The reverse inclusions follow from the formulas.}%
{当 $k=0$ 时，用林德曼定理知 $b$ 的对数超越。否则 $u=\pi\ii k/L$ 非实且 $b^u=\pm1$，由格尔丰德与施奈德定理知 $u$ 超越。对 $r\ge1$，将 $(s_*)_{2r-1}$ 中实部互为相反数的因子配对，剩下 $1/2-r+u$ 乘非零实数。故 $A_{r,k}/\overline{A_{r,k}}$ 是 $u$ 的有理系数非常数分式线性函数。$r=0$ 的留数公式也有此性质，因而排除了代数值。取 $r=0$，$k=0,1$ 依次恢复 $L,\pi$。傅里叶系数 $c_0,c_1$ 可恢复 $L,\pi^2$。反向包含由公式直接得到。}
\end{prf}

\say{With an external independence input.}{采用外部独立性输入时。}
\Bi{Assume that logarithms of algebraic numbers linearly independent over $\Q$ are algebraically independent. This is the precise special case used here, see \cite{Logs}. We have not rebuilt that external project. Taking $\pi\ii$ and logs of multiplicatively independent bases gives transcendence degree two for either field above, and rank plus one jointly over any nonempty finite set of bases, where rank is the rational rank of their prime valuation vectors. Indeed dependent base logs are rational linear combinations. Any two $c_k$ with different absolute indices already generate $F(L,\pi^2)$ since their signed reciprocals are affine in $k^2$ with intercept proportional to $L$ and slope proportional to $\pi^2/L$. They are therefore algebraically independent under this input. None of these arguments settles irrationality of $D_{10}(1)$, a reciprocal sum of the kind studied in \cite{Reciprocal}.}%
{假定代数数的对数只要在 $\Q$ 上线性无关就代数无关。这是这里所用的精确特例，见文献~\cite{Logs}。本项目未重编该外部工程。取 $\pi\ii$ 及乘法独立的进制的对数，得上述两个域的超越次数均为二。对任意非空有限进制族，联合超越次数为秩加一，秩取各进制的素赋值向量的有理秩，因为其余进制的对数均为这些对数的有理线性组合。任意两个绝对指标不同的 $c_k$ 已生成 $F(L,\pi^2)$，因为按奇偶调整符号后的倒数是 $k^2$ 的仿射函数，截距和斜率分别正比于 $L$ 和 $\pi^2/L$。故在此输入下这两个系数代数无关。以上论证均未解决文献~\cite{Reciprocal} 所研究的倒数和中 $D_{10}(1)$ 的无理性。}

\say{Verification.}{核验范围。}
\Bi{The accompanying Lean module \code{Palindrome} proves the finite endpoint and moment recovery steps, the padded second moment, nonvanishing of \eqref{leading} and the order of a meromorphic germ given that limit. The existence of the limit, the analytic arguments and the arithmetic results are written proofs.}%
{随文的 Lean 模块 \code{Palindrome} 证明有限端点方程和矩的恢复、补零二阶矩、式~\eqref{leading} 的非消去，以及已知该极限时亚纯函数芽的阶数。极限的存在、解析论证与算术结果为书面证明。}


\Disclosure
\begin{sources}
\bibitem{Count} P. N. Phunphayap and P. Pongsriiam.
A complete comparison for the number of palindromes in different bases.
\emph{AIMS Math.} \textbf{8} (2023), 9924--9932. \DOI{10.3934/math.2023502}.
\bibitem{Races} P. N. Phunphayap and P. Pongsriiam.
Extremal orders and races between palindromes in different bases.
\emph{AIMS Math.} \textbf{7} (2022), 2237--2254. \DOI{10.3934/math.2022127}.
\bibitem{Reciprocal} P. Phunphayap and P. Pongsriiam.
\href{https://cs.uwaterloo.ca/journals/JIS/VOL22/Pongsriiam/pong32.pdf}{Reciprocal Sum of Palindromes}.
\emph{J. Integer Seq.} \textbf{22} (2019), 19.8.6.
\bibitem{Burnol} J.-F. Burnol. On the analytic continuation of Dirichlet series with missing digits. \RefArxiv{2602.19727v2}.
\bibitem{Kritzinger} R. Kritzinger.
$L_p$- and $S^r_{p,q}B$-discrepancy of the symmetrized van der Corput sequence and modified Hammersley point sets in arbitrary bases. \RefArxiv{1507.01684v3}.
\bibitem{Logs} OpenAI. \href{https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean#L15-L25}{Algebraic independence of logarithms}.
Lean declaration \code{algebraicIndependent_logarithms}, commit 0364b3e06d1c.
\end{sources}
\end{document}
