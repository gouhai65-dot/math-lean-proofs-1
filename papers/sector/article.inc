\def\VersionDate{2026-12-27}
\def\PaperName{\Bi{Sharp bounds for two samples of three rotating phases}{三个复相位两次采样的最优界}}
\def\ShortName{\Bi{Two samples of three rotating phases}{三个复相位的两次采样}}
\def\FieldName{\Bi{TRIGONOMETRIC SUMS}{三角和}}
\newcommand{\Un}{\{w\in\C:\abs{w}=1\}}
\newcommand{\Arg}{\operatorname{Arg}}
\newcommand{\dist}{\operatorname{dist}}
\begin{document}
\Front{\Bi{We compare $a+bz+dv$ and $s(a+bz^N)+dv^N$ for unit complex numbers $z,v,s$ with $\Re s\ge0$ and a positive even integer $N$. With positive weights, the largest ratio $b/a$ allowing both sums to vanish is $\cos\gamma/\sin\theta$, where $\theta=\pi/(2(N+1))$ and $\gamma$ is $0$ or $2\theta$ according as $N$ is $2$ or $0$ modulo four. A quarter-turn attains this ratio. For nonnegative weights of sum one with $b\ge Ra$, we determine the minimum of the larger modulus for every real $R$. At and above the threshold we classify all minimizers. The proof reduces exact cancellation to two pairs of root equations. For approximate cancellation we choose a projection direction that accounts for the constraint on the weights.}%
{设 $z,v,s$ 为单位复数，$\Re s\ge0$，$N$ 为正偶数。考察 $a+bz+dv$ 与 $s(a+bz^N)+dv^N$。当三权均为正时，使两式同时为零的最大权比 $b/a$ 为 $\cos\gamma/\sin\theta$。这里 $\theta=\pi/(2(N+1))$，$N$ 模四余二时 $\gamma=0$，被四整除时 $\gamma=2\theta$。乘子取四分之一圈旋转即可达到最大值。对总和为一且满足 $b\ge Ra$ 的非负权，我们求出任意实数 $R$ 下两式模的较大者的最小值，并在临界点及临界点以上给出全部极小构型。精确相消可归结为两组根方程。处理近似相消时，我们按权重限制选择投影方向。}}%
{\Bi{power sums, roots of unity, extremal weights, simultaneous cancellation, doubling map}%
{幂和，单位根，极值权重，同时相消，倍角映射}}

\section{\Bi{Two observations}{两次观测}}\label{s:intro}
\Bi{Let $\mathbb T=\Un$. Consider three vectors of lengths $a,b,d\ge0$ with directions $1,z,v\in\mathbb T$. At the second observation we multiply each angle by $N$ and allow a further common rotation $s\in\mathbb T$ of the first two vectors. Write}%
{记 $\mathbb T=\Un$。三个向量的长度为 $a,b,d\ge0$，方向依次为 $1,z,v\in\mathbb T$。第二次观测时把每个辐角乘以 $N$，并允许前两个向量共同再旋转一个角度，乘子记为 $s\in\mathbb T$。设}
\begin{equation}\label{s:sums}
 A=a+bz+dv,\qquad B=s(a+bz^N)+dv^N,\qquad
 \rho=\max\{\abs A,\abs B\}.
\end{equation}
\Bi{Except where stated otherwise, $N$ is a positive even integer and $\Re s\ge0$. The directions $z$ and $v$ vary independently.}%
{除特别说明外，$N$ 为正偶数且 $\Re s\ge0$。方向 $z$ 与 $v$ 可以独立选取。}

\Bi{At the first observation, $A$ can vanish precisely when no length exceeds the sum of the other two. This allows an arbitrarily large ratio $b/a$. For two observations even the first doubling changes the answer. With $N=2$, the weights $1,2,\sqrt3$ give $A=B=0$ for $z=\exp(2\pi\ii/3)$, $v=-\ii$, $s=\ii$. Increasing the second weight beyond $2$ makes simultaneous cancellation impossible, even if we change the third weight and all three phases.}%
{只观测一次时，三条边能围成闭合三角形的充要条件是每条边的长度不超过另外两边长度之和，允许退化。此时权比 $b/a$ 可以任意大。观测两次，第一次倍角就会改变答案。取 $N=2$，权为 $1,2,\sqrt3$，令 $z=\exp(2\pi\ii/3)$、$v=-\ii$、$s=\ii$，便有 $A=B=0$。若把第二权增至大于 $2$，即使重新选择第三权和全部相位，也无法同时相消。}

\Bi{For general $N$ define}%
{对一般的正偶数 $N$，记}
\begin{equation}\label{s:angles}
 \theta=\frac{\pi}{2(N+1)},\qquad
 \gamma=\begin{cases}
 0&N\equiv2\pmod4,\\
 2\theta&N\equiv0\pmod4,
 \end{cases}
 \qquad P_N=\frac{\cos\gamma}{\sin\theta}.
\end{equation}

\begin{thm}\label{s:peak}
\Bi{Among positive weights and admissible phases with $A=B=0$, the maximum of $b/a$ is $P_N$. It is attained with $s=\ii$.}%
{在满足 $A=B=0$ 的正权与允许相位中，$b/a$ 的最大值为 $P_N$，可取 $s=\ii$ 达到。}
\end{thm}

\Bi{To measure how close the sums can come to zero, fix $R\in\R$ and set}%
{为度量两个和能同时接近零到什么程度，固定 $R\in\R$，令}
\begin{equation}\label{s:min}
 \Delta_N(R)=
 \min_{\substack{a,b,d\ge0,\ a+b+d=1,\ b\ge Ra\\
 z,v,s\in\mathbb T,\ \Re s\ge0}}\rho .
\end{equation}
\Bi{The domain is compact and contains $(a,b,d)=(0,0,1)$ with any admissible phases. In particular the constraint still makes sense when $a=0$.}%
{取值域紧，并包含权为 $(0,0,1)$、相位任取的所有允许构型。即使 $a=0$，权重约束也有意义。}

\begin{thm}\label{s:gap}
\Bi{For $R\le P_N$ one has $\Delta_N(R)=0$. For $R\ge P_N$ put}%
{若 $R\le P_N$，则 $\Delta_N(R)=0$。对 $R\ge P_N$，记}
\begin{equation}\label{s:params}
 m=R\sin\theta-\cos\gamma,\qquad D_0=R\cos\theta+\sin\gamma,\qquad
 T=1+R+D_0 .
\end{equation}
\Bi{Then}%
{此时}
\begin{equation}\label{s:formula}
 \Delta_N(R)=\frac{m}{\sqrt{T^2+m^2}}.
\end{equation}
\Bi{For $R>P_N$ the unique minimizer up to simultaneous complex conjugation is}%
{当 $R>P_N$ 时，在把同时取共轭的情形视为相同后，唯一的极小构型为}
\begin{equation}\label{s:equality}
 \begin{aligned}
 s&=\ii,\qquad z=\ii\ee^{\ii(\theta-\gamma)},\qquad
 v=-z\ee^{-\ii\theta},\\
 a:b:d&=1:R:(D_0+m^2/T).
 \end{aligned}
\end{equation}
\Bi{At $R=P_N$ the same description holds with one additional choice when $4\mid N$. In that case one may also replace $\gamma$ by $-\gamma$ throughout \eqref{s:params} and \eqref{s:equality}. These are all equality cases in Theorem~\ref{s:peak} after normalization.}%
{在 $R=P_N$ 时上述描述仍成立，惟有 $4\mid N$ 时还多一种选择，可在~\eqref{s:params} 和~\eqref{s:equality} 中同时将 $\gamma$ 换成 $-\gamma$。这就列出了定理~\ref{s:peak} 归一化后的全部取等情形。}
\end{thm}

\Bi{For instance, the exact gap after one doubling, for $R>2$, is}%
{例如，一次倍角时，$R>2$ 对应的精确间隔为}
\begin{equation}\label{s:two}
 \Delta_2(R)=
 \frac{R-2}{\sqrt{\bigl(2+(2+\sqrt3)R\bigr)^2+(R-2)^2}} .
\end{equation}
\Bi{Simply increasing the second weight in the opening example and dividing all weights by their sum gives $(R-2)/(1+R+\sqrt3)$. Its right derivative at $2$ is twice the optimal one. The third weight must change as well.}%
{若只把开头例子的第二权增至 $R$，再将三权同除以总和，所得值为 $(R-2)/(1+R+\sqrt3)$。它在 $2$ 处的右导数是最优值右导数的两倍。要取到最小值还需调整第三权。}

\subsection{\Bi{Related questions}{相关问题}}
\Bi{If $s=1$, the two sums are the first and $N$th moments of a positive measure on the circle. In the terminology of weighted harmonic designs, one weight function works at both degrees. Hirao, Nozaki, Tasaka and Wakatsuki~\cite{HNTW}, equations (1.2)–(1.3) and the discussion on page 3, distinguish this from allowing the weights to depend on the degree. For $N=2$, vanishing of the first two moments already gives the classical three-node Szeg\H{o} quadrature rule for uniform measure. Indeed, after normalization, $1,w,w^2$ are orthonormal for the atomic measure, so its support has three points. With the node $1$ fixed, the rule uses the cube roots of unity with equal weights. See Peherstorfer~\cite{P}, equations (4) and (9), with $\Phi_2(w)=w^2$. We recover this case in Section~\ref{s:dyadic}.}%
{当 $s=1$ 时，两式是圆周上一个正测度的一阶矩和 $N$ 阶矩。用球面加权设计的术语说，这两个次数共用同一个权函数。Hirao、Nozaki、Tasaka 与 Wakatsuki~\cite{HNTW} 在式 (1.2)–(1.3) 及第 3 页的讨论中区分了这种条件和允许权重依次数而变的条件。$N=2$ 时，前两阶矩为零已经给出均匀测度的经典三点 \mbox{\reftext Szegő} 求积公式。事实上，归一化后 $1,w,w^2$ 关于这个离散测度标准正交，故支集确有三个点。固定结点 $1$ 后，结点为三次单位根，权重相等。见 Peherstorfer~\cite{P} 的式 (4) 和 (9)，其中取 $\Phi_2(w)=w^2$。第~\ref{s:dyadic} 节也将直接推出这一特例。}

\Bi{Andersson~\cite{A}, equation (4) and Theorem 3, studies lower bounds for the maximum modulus of a positive weighted power sum over an interval of consecutive exponents. Here only two exponents are sampled, and for $s\ne1$ one summand has a relative phase shift. For trigonometric trinomials Neuwirth~\cite{N}, Theorem 1.4, optimizes the maximum modulus on the whole circle over coefficient phases. Our two samples give a bound at $x$ and $Nx$ for a class of trinomials, as explained in Section~\ref{s:dyadic}. The use of triangle geometry for zeros of three-term sums is classical. For the related problem of counting roots of a trinomial in a disk, see the account of Bohl's theorem by Barrera, Barrera and Navarrete~\cite{BBN}, Theorem 1.1. All formula and theorem numbers in this discussion refer to the cited preprint versions.}%
{Andersson~\cite{A} 的式 (4) 和定理 3 考察正权幂和在连续一段指数上最大模的下界。本文只取两个指数，且当 $s\ne1$ 时有一项带相对相移。关于三角三项式，Neuwirth~\cite{N} 的定理 1.4 对系数相位作优化，目标量为整个圆周上的最大模。本文的两次采样给出一类三项式在 $x$ 与 $Nx$ 两点的界，详见第~\ref{s:dyadic} 节。用三角形几何处理三项和的零点是经典方法。对于相关的圆盘内三项式根计数问题，可参看 Barrera、Barrera 与 Navarrete~\cite{BBN} 定理 1.1 对 Bohl 定理的叙述。本段及上段所引公式和定理编号均按所列预印本。}

\section{\Bi{Exact cancellation}{精确相消}}\label{s:exact}
\Bi{With positive weights divide by $a$ and write $(a,b,d)=(1,r,u)$. A triangle with a fixed base and given side lengths has at most two orientations. This accounts for the two exponents in the next criterion.}%
{三权均为正时，同除以 $a$ 后写成 $(a,b,d)=(1,r,u)$。固定底边和三边长度的三角形至多有两种定向，这就给出下列判据中的两个指数。}

\begin{lem}\label{s:roots}
\Bi{Let $N\ge1$ be any integer, $s\in\mathbb T$ arbitrary, $r,u>0$ and $1+rz+uv=0$. Then $B=0$ if and only if there exists a single $L\in\{N-1,N+1\}$ for which}%
{设 $N\ge1$ 为任意整数，$s\in\mathbb T$ 任取，$r,u>0$ 且 $1+rz+uv=0$。则 $B=0$ 当且仅当存在同一个 $L\in\{N-1,N+1\}$ 使得}
\begin{equation}\label{s:pair}
 z^L=1,\qquad v^L=s.
\end{equation}
\end{lem}

\begin{prf}
\Bi{At a common zero, $\abs{1+rz}=\abs{1+rz^N}=u$. Squaring gives $\Re z=\Re(z^N)$, so $z^N=z$ or $z^N=\bar z$. Subtracting $sA$ in the first case and $s\bar A$ in the second from $B$ gives $v^N=sv$ or $v^N=s\bar v$, respectively. The same identities give the converse. When $N=1$ the choice $L=0$ requires only $s=1$.}%
{若两式同时为零，则 $\abs{1+rz}=\abs{1+rz^N}=u$。平方得 $\Re z=\Re(z^N)$，故 $z^N=z$ 或 $z^N=\bar z$。前者从 $B$ 减去 $sA$，后者从 $B$ 减去 $s\bar A$，相应得到 $v^N=sv$ 或 $v^N=s\bar v$。反向代入同样成立。$N=1$ 时，取 $L=0$ 只要求 $s=1$。}
\end{prf}

\Bi{Return to even $N$ and $\Re s\ge0$. Both choices of $L$ are positive and odd. For any positive odd $L$ define}%
{以下恢复 $N$ 为正偶数及 $\Re s\ge0$ 的条件。两种 $L$ 都是正奇数。对任意正奇数 $L$，定义}
\begin{equation}\label{s:order}
 \theta_L=\frac{\pi}{2L},\qquad
 F(L)=\frac{1}{\sin\theta_L}
 \begin{cases}
 \cos(2\theta_L)&L\equiv1\pmod4,\\
 1&L\equiv3\pmod4.
 \end{cases}
\end{equation}

\begin{prop}\label{s:vertex}
\Bi{Suppose $1+rz+uv=0$ with $r,u>0$, and \eqref{s:pair} holds for a positive odd $L$. Then $r\le F(L)$. The case $L=1$ is impossible. For each $L\ge3$ equality occurs with $s=\ii$.}%
{设 $1+rz+uv=0$，其中 $r,u>0$，且~\eqref{s:pair} 对某个正奇数 $L$ 成立。则 $r\le F(L)$。$L=1$ 不可能出现。每个奇数 $L\ge3$ 都可取 $s=\ii$ 达到等号。}
\end{prop}

\begin{prf}
\Bi{Set $h=\theta_L$ and $w=-v\bar z$. Then $uw=r+\bar z$ and $w^L=-s$. The absolute value $\tau$ of the principal argument of $w$ is at least $h$, since $\tau<h$ would give $\Re(w^L)>0$. Expanding $u\sin(\tau-h)\ge0$ yields}%
{令 $h=\theta_L$，$w=-v\bar z$。则 $uw=r+\bar z$ 且 $w^L=-s$。设 $\tau$ 为 $w$ 的主辐角的绝对值，则 $\tau\ge h$，否则 $\Re(w^L)>0$。展开 $u\sin(\tau-h)\ge0$ 得}
\begin{equation}\label{s:proj}
 r\sin h\le\abs{\Im z}\cos h-\Re z\sin h=\Re Y,\qquad
 Y=-\ii Z\ee^{-\ii h},
\end{equation}
\Bi{where $Z$ is $z$ or $\bar z$ with nonnegative imaginary part. Always $\Re Y\le1$. If $L\equiv1\pmod4$, then $Y^L=-1$, hence $\abs{\Arg Y}\ge\pi/L$ and $\Re Y\le\cos(2h)$. This proves the bound, including $F(1)=-1$.}%
{其中 $Z$ 是 $z$ 和 $\bar z$ 中虚部非负的一个。总有 $\Re Y\le1$。若 $L\equiv1\pmod4$，则 $Y^L=-1$，故 $\abs{\Arg Y}\ge\pi/L$，从而 $\Re Y\le\cos(2h)$。上界得证，特别地 $F(1)=-1$。}

\Bi{For $L\ge3$ take}%
{当 $L\ge3$ 时，取}
\begin{equation}\label{s:attain}
 z=\begin{cases}
 \ii\ee^{-\ii h}&L\equiv1\pmod4,\\
 \ii\ee^{\ii h}&L\equiv3\pmod4,
 \end{cases}
 \qquad v=-z\ee^{-\ii h},\qquad r=F(L),\quad u=\cot h.
\end{equation}
\Bi{Now $z^L=1$, $v^L=\ii$, and both weights are positive. Also $\Im z=\cos h$ and $r+\Re z=\cos^2h/\sin h$, so $r+\bar z=u\ee^{-\ii h}$. Multiplication by $z$ gives the first cancellation.}%
{此时 $z^L=1$，$v^L=\ii$，两权均为正。又有 $\Im z=\cos h$ 和 $r+\Re z=\cos^2h/\sin h$，故 $r+\bar z=u\ee^{-\ii h}$。乘以 $z$ 即得首式相消。}
\end{prf}

\begin{prf}[\Bi{Proof of Theorem~\ref{s:peak}}{定理~\ref{s:peak} 的证明}]
\Bi{The preceding results identify the maximum as $\max\{F(N-1),F(N+1)\}$. To compare the two terms, put $g(x)=1/\sin(\pi/(2x))$. For $x\ge3$ and $h=\pi/(2x)$,}%
{以上两条结果表明最大值为 $\max\{F(N-1),F(N+1)\}$。为比较这两项，置 $g(x)=1/\sin(\pi/(2x))$。当 $x\ge3$ 且 $h=\pi/(2x)$ 时，}
\[
 g'(x)=\frac{2}{\pi}\left(\frac{h}{\sin h}\right)^2\cos h
 \ge \frac{\sqrt3}{\pi}>\frac12 .
\]
\Bi{Thus $g(L+2)-g(L)>1$ for $L\ge3$, while $0\le g(L)-F(L)\le 2\sin\theta_L\le1$ for odd $L\ge3$. Since $F(1)=-1$ and $F(3)=2$, the odd values increase strictly. The maximum is $F(N+1)=P_N\ge2$.}%
{所以对 $L\ge3$ 有 $g(L+2)-g(L)>1$，而奇数 $L\ge3$ 满足 $0\le g(L)-F(L)\le 2\sin\theta_L\le1$。又 $F(1)=-1$、$F(3)=2$，故 $F$ 在正奇数上严格递增。于是最大值为 $F(N+1)=P_N\ge2$。}
\end{prf}

\subsection{\Bi{A first uniform bound}{一个初步的一致界}}
\Bi{The positive threshold in \eqref{s:min} can already be proved without optimizing the gap. A short estimate also handles all faces of the simplex. Set}%
{无须求得精确最小值，就能判定~\eqref{s:min} 何时为正。下面的简短估计也适用于单纯形的各个面。设}
\begin{equation}\label{s:wy}
 w=-v\bar z,\qquad y=-\bar s w^N.
\end{equation}
\Bi{Since $N$ is even,}%
{由于 $N$ 为偶数，}
\begin{equation}\label{s:rotate}
 A\bar z=b+a\bar z-dw,\qquad
 \bar s B\overline{z^N}=b+a\overline{z^N}-dy,\qquad w^N/y=-s.
\end{equation}

\begin{prop}\label{s:coarse}
\Bi{For all nonnegative weights, $\rho+a\ge b\sin\theta$. On the domain of \eqref{s:min}, with $q=\sin\theta$ and $Rq>1$,}%
{对任意非负权均有 $\rho+a\ge b\sin\theta$。在~\eqref{s:min} 的约束下，令 $q=\sin\theta$。若 $Rq>1$，则}
\begin{equation}\label{s:explicit}
 \rho\ge\frac{Rq-1}{2(R+1)+(Rq-1)} .
\end{equation}
\Bi{For every real $R$, $\Delta_N(R)>0$ if and only if $R>P_N$.}%
{对任意实数 $R$，有 $\Delta_N(R)>0$ 当且仅当 $R>P_N$。}
\end{prop}

\begin{prf}
\Bi{Suppose $\rho+a<b\sin\theta$. Then $b>0$ and $\abs{b-dW}<b\sin\theta$ for both $W=w,y$. Use the identities}%
{假设 $\rho+a<b\sin\theta$。则 $b>0$，且对 $W=w,y$ 都有 $\abs{b-dW}<b\sin\theta$。展开并配方，得}
\[
 \abs{b-dW}^2=b^2+d^2-2bd\Re W
 =b^2\bigl(1-(\Re W)^2\bigr)+(d-b\Re W)^2
\]
\Bi{to get first $\Re W>0$ and then $\Re W>\cos\theta$. Hence $\abs{N\Arg w-\Arg y}<(N+1)\theta=\pi/2$, contrary to $\Re(w^N/y)\le0$.}%
{右边的两个表达式依次给出 $\Re W>0$ 与 $\Re W>\cos\theta$。从而 $\abs{N\Arg w-\Arg y}<(N+1)\theta=\pi/2$，与 $\Re(w^N/y)\le0$ 矛盾。}

\Bi{Under normalization, $d\le a+b+\rho$ gives $1\le2(a+b)+\rho$. If $Rq>1$, combine this with $\rho\ge bq-a$ and}%
{归一化后，由 $d\le a+b+\rho$ 得 $1\le2(a+b)+\rho$。当 $Rq>1$ 时，把它与 $\rho\ge bq-a$ 及下式合用，}
\[
 (R+1)(bq-a)-(Rq-1)(a+b)=(q+1)(b-Ra)\ge0
\]
\Bi{to obtain \eqref{s:explicit}.}%
{即得~\eqref{s:explicit}。}

\Bi{For $R>P_N$, a common zero would have $b>0$, since $b=0$ forces $a=0,d=1$. Then $a\ge bq>0$, and $b>a$ rules out $d=0$. This contradicts Theorem~\ref{s:peak}. The minimum is attained, hence is positive. For $R\le P_N$ normalize the example \eqref{s:attain} with $L=N+1$.}%
{当 $R>P_N$ 时，若两式同时为零，则必有 $b>0$，因为 $b=0$ 会迫使 $a=0,d=1$。于是 $a\ge bq>0$，且 $b>a$ 排除了 $d=0$。这与定理~\ref{s:peak} 矛盾。由于最小值能取到，故它为正。若 $R\le P_N$，只需归一化~\eqref{s:attain} 中 $L=N+1$ 的例子。}
\end{prf}

\Bi{At $N=2$ the estimate \eqref{s:explicit} gives $(R-2)/(5R+2)$ for $R>2$. When $4\mid N$, it leaves the interval $P_N<R\le1/\sin\theta$ without an explicit positive bound. We next keep the direction of the term of length $a$ in each projection. This recovers the factor $\cos\gamma$ and gives the exact minimum.}%
{$N=2$ 且 $R>2$ 时，估计~\eqref{s:explicit} 给出 $(R-2)/(5R+2)$。当 $4\mid N$ 时，它未能在 $P_N<R\le1/\sin\theta$ 内给出显式正下界。下面在两次投影中都保留长度为 $a$ 的向量的方向，由此恢复因子 $\cos\gamma$，并求得精确最小值。}

\section{\Bi{A bound with a variable projection angle}{投影角度可变的下界}}\label{s:support}
\Bi{A small value of $\rho$ constrains the arguments of $w$ and $y$. Their relation $w^N/y=-s$ forces a weighted sum of angles to reach at least $\pi/2$ in absolute value. To use this information with a tilted projection we need an affine upper bound for each angle. The following elementary inequality gives such a bound on the full interval of possible deviations.}%
{当 $\rho$ 很小时，$w$ 与 $y$ 的辐角受到限制，而关系 $w^N/y=-s$ 又迫使两角的某个加权和的绝对值至少为 $\pi/2$。要在倾斜投影中利用这一信息，需要给每个角度一个仿射上界。下面的初等不等式使这个上界对全部可能的偏差都有效。}

\begin{lem}\label{s:tangent}
\Bi{Let $t\ge0$, $0\le\eta\le\pi/6$ and $0\le U\le\pi/5$. Put}%
{设 $t\ge0$，$0\le\eta\le\pi/6$，$0\le U\le\pi/5$，令}
\[
 K=\frac{t\sin U}{\cos\eta},\qquad H(u)=\eta-K(u-U).
\]
\Bi{Assume $K\le7/20$, which holds in particular for $t\le1/2$. Then $0\le K<1$ and for $0\le u\le\pi$ we have $\abs{H(u)}<\pi/2$ and}%
{假设 $K\le7/20$，当 $t\le1/2$ 时这自动成立。则 $0\le K<1$，且对 $0\le u\le\pi$ 有 $\abs{H(u)}<\pi/2$ 以及}
\begin{equation}\label{s:tangentineq}
 \sin H(u)\ge\sin\eta+t(\cos u-\cos U).
\end{equation}
\Bi{If $t>0$, equality holds only at $u=U$.}%
{当 $t>0$ 时，仅在 $u=U$ 取等号。}
\end{lem}

\begin{prf}
\Bi{The case $t=0$ is immediate. Otherwise $\sin(\pi/5)<3/5$ and $\cos(\pi/6)>6/7$ give $0\le K<7t/10$. The assumed bound $K\le7/20$ gives $-7\pi/20\le H(u)\le\pi/6+7\pi/100$. Let $D$ be the left side of \eqref{s:tangentineq} minus the right side. Then $D(U)=D'(U)=0$ and}%
{$t=0$ 时显然。若 $t>0$，由 $\sin(\pi/5)<3/5$ 和 $\cos(\pi/6)>6/7$ 得 $0\le K<7t/10$。再由假设 $K\le7/20$ 得 $-7\pi/20\le H(u)\le\pi/6+7\pi/100$。令 $D$ 为~\eqref{s:tangentineq} 的左端减右端。则 $D(U)=D'(U)=0$，且}
\[
 D'(u)=t\sin u-K\cos H(u),\qquad
 D''(u)=t\cos u-K^2\sin H(u).
\]
\Bi{Since $K^2\le(7/20)(7t/10)<t/2$, $D$ is strictly convex on $[0,\pi/3]$ and strictly concave on $[2\pi/3,\pi]$. In between, $D'(u)\ge t\sqrt3/2-K>0$. It suffices to show $D(\pi)>0$. The sine function is $1$-Lipschitz, so}%
{因 $K^2\le(7/20)(7t/10)<t/2$，$D$ 在 $[0,\pi/3]$ 上严格凸，在 $[2\pi/3,\pi]$ 上严格凹。中间一段有 $D'(u)\ge t\sqrt3/2-K>0$。只需再证 $D(\pi)>0$。由正弦函数的 $1$-Lipschitz 性，}
\[
 D(\pi)\ge t(1+\cos U)-K(\pi-U).
\]
\Bi{The function $(\pi-u)\sin u$ is increasing up to $\pi/5$, as its derivative there is positive. Using $\cos(\pi/5)>4/5$, we obtain}%
{函数 $(\pi-u)\sin u$ 在 $[0,\pi/5]$ 上导数为正。再用 $\cos(\pi/5)>4/5$，得到}
\[
 \frac{K(\pi-U)}{t}
 \le\frac{4\pi}{5}\frac{\sin(\pi/5)}{\cos(\pi/6)}
 <\frac{14\pi}{25}<\frac95<1+\cos U.\qedhere
\]
\end{prf}

\begin{prop}\label{s:tilt}
\Bi{For all $a,b,d\ge0$ and $0\le\sigma\le\theta/2$ we have}%
{对任意 $a,b,d\ge0$ 和 $0\le\sigma\le\theta/2$ 均有}
\begin{equation}\label{s:tilted}
 \rho\ge Q:= b\sin(\theta-\sigma)+d\sin\sigma-a\cos(\gamma-\sigma).
\end{equation}
\Bi{If all three weights vanish, every admissible triple of phases gives equality. Otherwise let $g=\gamma$, allowing also $g=-\gamma$ when $\sigma=0$ and $4\mid N$. Put}%
{若三权全为零，任意允许的相位组均取等号。其余情形下取 $g=\gamma$，在 $\sigma=0$ 且 $4\mid N$ 时另允许 $g=-\gamma$。置}
\[
 Y=b\sin\theta-a\cos\gamma,\qquad H_0=b\cos\theta+a\sin g.
\]
\Bi{Equality holds exactly when $b>0$, $Y\ge0$ and there is an allowed $g$ for which $d=H_0+Y\tan\sigma$ and, up to simultaneous conjugation,}%
{取等号的充要条件是 $b>0$、$Y\ge0$，且存在允许的 $g$ 使 $d=H_0+Y\tan\sigma$，并在允许同时取共轭的意义下有}
\begin{equation}\label{s:only}
 s=\ii,\qquad v=-z\ee^{-\ii\theta},\qquad
 \bigl(a>0\ \Longrightarrow\ z=\ii\ee^{\ii(\theta-g)}\bigr).
\end{equation}
\Bi{For $a=0$, the direction $z$ is free on $\mathbb T$.}%
{当 $a=0$ 时，$z$ 可在 $\mathbb T$ 中任取。}
\end{prop}

\begin{prf}
\Bi{Suppose $\rho\le Q$. Set $\eta=\theta-\sigma$ and $U=\abs{\gamma-\sigma}$. If $N\equiv2\pmod4$ we have $U=\sigma\le\pi/12$, and if $4\mid N$ we have $U\le2\theta\le\pi/5$. Since $d\le a+b+\rho$ and $\sin x\le x$ for $x\ge0$,}%
{假定 $\rho\le Q$。令 $\eta=\theta-\sigma$，$U=\abs{\gamma-\sigma}$。若 $N\equiv2\pmod4$ 则 $U=\sigma\le\pi/12$，若 $4\mid N$ 则 $U\le2\theta\le\pi/5$。由 $d\le a+b+\rho$ 和 $x\ge0$ 时的 $\sin x\le x$ 可得}
\[
 a(\cos U-\sigma)+(1-\sigma)\rho\le b\theta .
\]
\Bi{Now $\cos U>4/5$ and $\theta\le\pi/6<21/40$ imply $\cos U-\sigma>\theta$, so $a\le b$. If $b=0$, then $a=\rho=d=0$. For $b>0$ put $t=a/b$. When $N\ge4$, the stronger bound $\theta\le\pi/10<63/200$ gives $\cos U-\sigma>2\theta$, hence $t<1/2$. When $N=2$, we have $t\le1$ and $\sin U\le\pi/12$, so $K\le7\pi/72<7/20$. Thus Lemma~\ref{s:tangent} applies in both cases.}%
{由 $\cos U>4/5$ 和 $\theta\le\pi/6<21/40$ 得 $\cos U-\sigma>\theta$，故 $a\le b$。若 $b=0$，则 $a=\rho=d=0$。设 $b>0$，令 $t=a/b$。当 $N\ge4$ 时，利用更强的估计 $\theta\le\pi/10<63/200$ 得到 $\cos U-\sigma>2\theta$，因此 $t<1/2$。当 $N=2$ 时有 $t\le1$ 和 $\sin U\le\pi/12$，故 $K\le7\pi/72<7/20$。两种情形均可用引理~\ref{s:tangent}。}

\say{Choosing arguments.}{选取辐角。}
\Bi{For $W=w,y$ from \eqref{s:wy}, use \eqref{s:rotate} to get}%
{对~\eqref{s:wy} 中的 $W=w,y$，由~\eqref{s:rotate} 可得}
\begin{align*}
 \abs{b-dW}&\le\rho+a\le b\sin\eta+d\sin\sigma+a(1-\cos U)\\
 &\le 3b/4+d/2<\sqrt{b^2+d^2}.
\end{align*}
\Bi{Here we used $a\le b$, $\cos U>4/5$ and $(3/4)^2+(1/2)^2<1$. Thus $d>0$ and both real parts are positive. Write}%
{这里用到 $a\le b$、$\cos U>4/5$ 和 $(3/4)^2+(1/2)^2<1$。因此 $d>0$，且两个实部都为正。写成}
\[
 w=\ee^{-\ii p_1},\qquad y=\ee^{\ii p_2},\qquad
 \abs{p_j}<\pi/2,\qquad S=Np_1+p_2 .
\]
\Bi{Since $\ee^{-\ii S}=-s$, we have $\cos S\le0$. Simultaneous conjugation reverses $S$, so we can assume $S\ge\pi/2$. There is no reduction of $S$ modulo $2\pi$ here.}%
{由 $\ee^{-\ii S}=-s$ 得 $\cos S\le0$。同时取共轭会将 $S$ 变号，故可设 $S\ge\pi/2$。这里没有对 $S$ 作模 $2\pi$ 的化简。}

\say{Projecting both sums.}{同时投影。}
\Bi{Set $z=\ee^{\ii\alpha}$, $\psi_1=\alpha-p_1$ and $\psi_2=-N\alpha-p_2$. For $j=1,2$ take respectively $A\bar z$ and the complex conjugate of $\bar s B\overline{z^N}$. Multiply the $j$th expression by $\ee^{\ii(p_j-\sigma)}$. Its imaginary part is at most $\rho$, so}%
{令 $z=\ee^{\ii\alpha}$，$\psi_1=\alpha-p_1$，$\psi_2=-N\alpha-p_2$。第一式取 $A\bar z$，第二式取 $\bar s B\overline{z^N}$ 的共轭。把第 $j$ 式乘以 $\ee^{\ii(p_j-\sigma)}$。所得虚部至多为 $\rho$，故}
\begin{equation}\label{s:im}
 b\sin(p_j-\sigma)-a\sin(\psi_j+\sigma)+d\sin\sigma\le\rho .
\end{equation}
\Bi{Write $\langle x\rangle=\dist(x,2\pi\Z)$ and let $u_j=\langle\psi_j+\sigma-\pi/2\rangle$. Then $\sin(\psi_j+\sigma)=\cos u_j$. Our assumption on $\rho$ and Lemma~\ref{s:tangent} give}%
{记 $\langle x\rangle=\dist(x,2\pi\Z)$，令 $u_j=\langle\psi_j+\sigma-\pi/2\rangle$。于是 $\sin(\psi_j+\sigma)=\cos u_j$。由对 $\rho$ 的假定和引理~\ref{s:tangent} 得}
\[
 \sin(p_j-\sigma)\le\sin\eta+t(\cos u_j-\cos U)\le\sin H(u_j).
\]
\Bi{If $p_j-\sigma<-\pi/2$ then $p_j-\sigma<H(u_j)$ already. Otherwise we use monotonicity of sine on $[-\pi/2,\pi/2]$. In either case}%
{若 $p_j-\sigma<-\pi/2$，则自然有 $p_j-\sigma<H(u_j)$。否则利用正弦在 $[-\pi/2,\pi/2]$ 上的单调性。两种情形均得}
\begin{equation}\label{s:aff}
 p_j\le\theta-K(u_j-U).
\end{equation}
\Bi{Both inequalities are strict if $\rho$ is strictly below the proposed bound.}%
{若 $\rho$ 严格小于待证下界，则这两个不等式均严格成立。}

\say{Combining the angles.}{合并角度。}
\Bi{From $N\psi_1+\psi_2=-S$, the triangle inequality on the circle gives}%
{由 $N\psi_1+\psi_2=-S$ 及圆周上的三角不等式，}
\begin{align}
 Nu_1+u_2
 &\ge \langle S+(N+1)(\pi/2-\sigma)\rangle\notag\\
 &\ge (N+1)U-(S-\pi/2).\label{s:dist}
\end{align}
\Bi{For the second line, changing $S$ to $\pi/2$ changes the distance by at most $S-\pi/2$. At $\pi/2$ the argument of the distance is congruent to $-(N+1)\sigma$ if $N\equiv2\pmod4$ and to $\pi-(N+1)\sigma$ if $4\mid N$. In both cases the distance is $(N+1)U$. Summing \eqref{s:aff} with coefficients $N,1$ now yields}%
{第二行用到将 $S$ 换成 $\pi/2$ 时距离的改变量至多为 $S-\pi/2$。换后，若 $N\equiv2\pmod4$，括号内角度与 $-(N+1)\sigma$ 同余。若 $4\mid N$，则与 $\pi-(N+1)\sigma$ 同余。两种情形下距离都是 $(N+1)U$。因此把~\eqref{s:aff} 按系数 $N,1$ 相加，得到}
\[
 S\le\frac\pi2-K\bigl(Nu_1+u_2-(N+1)U\bigr)
 \le\frac\pi2+K(S-\pi/2).
\]
\Bi{Since $K<1$ and $S\ge\pi/2$, we have $S=\pi/2$ and equality in both instances of \eqref{s:aff}. This rules out strict failure of \eqref{s:tilted}.}%
{因 $K<1$ 且 $S\ge\pi/2$，必有 $S=\pi/2$，且~\eqref{s:aff} 中两式均取等号。这就排除了~\eqref{s:tilted} 严格反向的情形。}

\say{Equality.}{取等条件。}
\Bi{We have $s=\ii$. For $a=0$, the slope $K$ vanishes, so $p_1=p_2=\theta$ and $v=-z\ee^{-\ii\theta}$ with no restriction on $z\in\mathbb T$. For $a>0$, equality in \eqref{s:aff} forces equality in \eqref{s:tangentineq}, so $u_1=u_2=U$ and $p_1=p_2=\theta$. Represent $\psi_j+\sigma-\pi/2$ by $\eps_j\in[-\pi,\pi]$ modulo $2\pi$. Then $\abs{\eps_j}=U$ and}%
{此时 $s=\ii$。若 $a=0$，斜率 $K$ 为零，故 $p_1=p_2=\theta$ 且 $v=-z\ee^{-\ii\theta}$，对 $z\in\mathbb T$ 无其他限制。若 $a>0$，由~\eqref{s:aff} 取等号可知~\eqref{s:tangentineq} 也取等号，故 $u_1=u_2=U$ 且 $p_1=p_2=\theta$。取 $\eps_j\in[-\pi,\pi]$ 代表 $\psi_j+\sigma-\pi/2$ 模 $2\pi$ 的同余类，则 $\abs{\eps_j}=U$，且}
\[
 N\eps_1+\eps_2\equiv -(N+2)\pi/2+(N+1)\sigma\pmod{2\pi}.
\]
\Bi{The distance of this class from zero is $(N+1)U$, the largest possible absolute value of the left side. Thus $\eps_1=\eps_2$. For $(N+1)U<\pi$ their common value is $\sigma-\gamma$. The only remaining case is $\sigma=0$, $4\mid N$, where both $+\gamma$ and $-\gamma$ are possible. Recovering $\alpha=\psi_1+p_1$ and $v=-zw$ gives \eqref{s:only} and the stated alternative.}%
{这个同余类到零的距离为 $(N+1)U$，恰为左端绝对值的最大可能值。因此 $\eps_1=\eps_2$。若 $(N+1)U<\pi$，两者都等于 $\sigma-\gamma$。余下只有 $\sigma=0$ 且 $4\mid N$ 的情况，此时两者可以同取 $+\gamma$ 或同取 $-\gamma$。由 $\alpha=\psi_1+p_1$ 和 $v=-zw$ 就得到~\eqref{s:only} 及所述的另一种可能。}

\Bi{Conversely, consider any phases in \eqref{s:only}. For $a>0$ we have $z^{N+1}=1$ and $v^{N+1}=\ii$, so $B=\ii\overline A$ and $\ee^{\ii\theta}\bar z A=H_0-d+\ii Y$. For $a=0$, the moduli in \eqref{s:rotate} are those of $b-d\ee^{\pm\ii\theta}$. In either case}%
{反过来，考虑~\eqref{s:only} 中的任意一组相位。若 $a>0$，则 $z^{N+1}=1$ 且 $v^{N+1}=\ii$，所以 $B=\ii\overline A$ 且 $\ee^{\ii\theta}\bar z A=H_0-d+\ii Y$。若 $a=0$，则~\eqref{s:rotate} 中两个模为 $b-d\ee^{\pm\ii\theta}$ 的模。两种情形下均有}
\[
 \rho^2=(H_0-d)^2+Y^2,\qquad Q=Y\cos\sigma-(H_0-d)\sin\sigma.
\]
\Bi{In the second identity the sign of $g$ may change only when $\sin\sigma=0$. Thus $\rho^2-Q^2=((H_0-d)\cos\sigma+Y\sin\sigma)^2$. The square vanishes exactly when $d=H_0+Y\tan\sigma$, in which case $Q\cos\sigma=Y$. Since $\cos\sigma>0$, this proves both directions.}%
{第二个等式用到 $g$ 只有在 $\sin\sigma=0$ 时才允许变号。于是 $\rho^2-Q^2=((H_0-d)\cos\sigma+Y\sin\sigma)^2$。右端为零当且仅当 $d=H_0+Y\tan\sigma$，此时 $Q\cos\sigma=Y$。因 $\cos\sigma>0$，充要性得证。}
\end{prf}

\Bi{In particular $\rho\ge b\sin\theta-a\cos\gamma$ at $\sigma=0$. If $b<P_N a$, then $Y<0$ and \eqref{s:tilted} is strict for every allowed $\sigma$.}%
{特别地，取 $\sigma=0$ 即得 $\rho\ge b\sin\theta-a\cos\gamma$。若 $b<P_N a$，则 $Y<0$，式~\eqref{s:tilted} 对所有允许的 $\sigma$ 都严格成立。}

\section{\Bi{Optimizing the normalized gap}{归一间隔的最优化}}\label{s:opt}
\begin{prf}[\Bi{Proof of Theorem~\ref{s:gap}}{定理~\ref{s:gap} 的证明}]
\Bi{Proposition~\ref{s:coarse} settles the value for $R\le P_N$. Let $R\ge P_N$ and use \eqref{s:params}. Choose}%
{命题~\ref{s:coarse} 已经给出 $R\le P_N$ 时的值。以下设 $R\ge P_N$，采用~\eqref{s:params} 的记号。选取}
\[
 \sigma=\arctan(m/T).
\]
\Bi{We have $0\le\sigma<\theta/2$ since}%
{由下式可知 $0\le\sigma<\theta/2$。}
\[
 0\le\frac{m}{T}<\frac{\sin\theta}{1+\cos\theta}=\tan(\theta/2).
\]
\Bi{This choice balances the coefficients of $a$ and $b$ in \eqref{s:tilted}. Indeed $m\cos\sigma=T\sin\sigma$ is equivalent to}%
{这一选择使~\eqref{s:tilted} 中 $a,b$ 的系数恰好与权重限制相配。事实上，$m\cos\sigma=T\sin\sigma$ 等价于}
\[
 R\bigl(\sin(\theta-\sigma)-\sin\sigma\bigr)
   =\cos(\gamma-\sigma)+\sin\sigma .
\]
\Bi{Since $b\ge Ra\ge2a$ and $a+b+d=1$, Proposition~\ref{s:tilt} gives}%
{因 $b\ge Ra\ge2a$ 且 $a+b+d=1$，由命题~\ref{s:tilt} 得}
\begin{equation}\label{s:balance}
 \rho-\sin\sigma
 \ge (b-Ra)\bigl(\sin(\theta-\sigma)-\sin\sigma\bigr)\ge0 .
\end{equation}
\Bi{This proves the lower bound in \eqref{s:formula}. Equality requires $b=Ra$, since the last factor is positive. We must have $a>0$, as $a=b=0$ gives $\rho=1$. Equality is also necessary in \eqref{s:tilted}, so Proposition~\ref{s:tilt} leaves only the phases in \eqref{s:equality} and their stated variants.}%
{这就证明了~\eqref{s:formula} 的下界。末因子为正，故取等必须有 $b=Ra$。又 $a=b=0$ 会给出 $\rho=1$，所以必有 $a>0$。式~\eqref{s:tilted} 也必须取等号。由命题~\ref{s:tilt}，只需考察~\eqref{s:equality} 中的相位及已经列出的变体。}

\Bi{For those phases with $s=\ii$, we have $z^{N+1}=1$ and $v^{N+1}=\ii$, since $(N+1)\theta=\pi/2$ and $(N+1)\gamma$ is $0$ or $\pi$ before the optional sign change. Thus $B=\ii\bar A$. Write $D=d/a$ and $X=D-D_0$, with the corresponding sign of $\gamma$ also used in $D_0,T$. Direct multiplication gives}%
{在这些相位中取 $s=\ii$ 的代表。由 $(N+1)\theta=\pi/2$ 及换号前 $(N+1)\gamma$ 等于 $0$ 或 $\pi$，得到 $z^{N+1}=1$ 和 $v^{N+1}=\ii$。所以 $B=\ii\bar A$。记 $D=d/a$，$X=D-D_0$，在 $D_0,T$ 中也对 $\gamma$ 取相应的符号。直接相乘得到}
\[
 a^{-1} A\bar z\ee^{\ii\theta}
  =R\ee^{\ii\theta}-\ii\ee^{\ii\gamma}-D=-X+\ii m,
 \qquad a^{-1}=T+X .
\]
\Bi{Consequently}%
{于是}
\[
 \rho^2-\frac{m^2}{T^2+m^2}
 =\frac{X^2+m^2}{(T+X)^2}-\frac{m^2}{T^2+m^2}
 =\frac{(TX-m^2)^2}{(T+X)^2(T^2+m^2)}.
\]
\Bi{For the usual sign, $D_0>0$. At the threshold the second choice when $4\mid N$ gives}%
{通常的符号下 $D_0>0$。在临界点且 $4\mid N$ 时，第二种选择给出}
\[
 D_0=P_N\cos\theta-\sin(2\theta)=\frac{\cos(3\theta)}{\sin\theta}>0 ,
\]
\Bi{since $\theta\le\pi/10$. Thus $D=D_0+m^2/T$ is admissible and is the sole choice for equality in each case. Simultaneous conjugation preserves both moduli.}%
{因为此时 $\theta\le\pi/10$。所以两种情况下 $D=D_0+m^2/T$ 都是允许的，且是各自唯一能取等的选择。同时取共轭保持两个模不变。}
\end{prf}

\begin{cor}\label{s:edges}
\Bi{For each fixed positive even $N$,}%
{对每个固定的正偶数 $N$，}
\[
 \lim_{R\downarrow P_N}\frac{\Delta_N(R)}{R-P_N}
   =\frac{\sin\theta}{1+P_N(1+\cos\theta)+\sin\gamma},
 \qquad
 \lim_{R\to\infty}\Delta_N(R)=\sin(\theta/2).
\]
\Bi{The second limit is the minimum on the face $a=0$ of the simplex.}%
{第二个极限正是单纯形的面 $a=0$ 上的最小值。}
\end{cor}

\begin{prf}
\Bi{The limits follow from \eqref{s:formula} using $m=(R-P_N)\sin\theta$. When $a=0$, taking $\sigma=\theta/2$ in \eqref{s:tilted} gives $\rho\ge\sin(\theta/2)$. With $b=d=1/2$, $s=\ii$, $v=-z\ee^{-\ii\theta}$, the two numbers $w,y$ in \eqref{s:wy} are $\ee^{-\ii\theta},\ee^{\ii\theta}$. Both moduli give equality.}%
{将 $m=(R-P_N)\sin\theta$ 代入~\eqref{s:formula} 即得两个极限。当 $a=0$ 时，在~\eqref{s:tilted} 中取 $\sigma=\theta/2$ 得 $\rho\ge\sin(\theta/2)$。取 $b=d=1/2$，$s=\ii$，$v=-z\ee^{-\ii\theta}$，则~\eqref{s:wy} 中 $w,y$ 分别为 $\ee^{-\ii\theta},\ee^{\ii\theta}$。两个模均取等号。}
\end{prf}

\section{\Bi{Sampling under doubling}{倍角采样}}\label{s:dyadic}
\Bi{Take a fixed relative phase $c\in\{1,\ii,-\ii\}$ along a sequence of observations and set}%
{在整列观测中固定相对相位 $c\in\{1,\ii,-\ii\}$，令}
\begin{equation}\label{s:sequence}
 S_k=a+bz^{2^k}+dc^{1-2^k}v^{2^k},\qquad k=0,1,2,\ldots .
\end{equation}
\Bi{Thus the last direction at the next step is the square of its present value divided by $c$.}%
{所以每前进一步，末项方向都变为当前方向的平方除以 $c$。}

\begin{cor}\label{s:dyadicbound}
\Bi{Fix integers $k\ge0$ and $\ell\ge1$. Over all $z,v\in\mathbb T$ and all three choices of $c$, the largest ratio $b/a$ for positive weights with $S_k=S_{k+\ell}=0$ is $P_{2^\ell}$. With nonnegative weights satisfying $a+b+d=1$ and $b\ge Ra$, the minimum of $\max\{\abs{S_k},\abs{S_{k+\ell}}\}$ is $\Delta_{2^\ell}(R)$.}%
{固定整数 $k\ge0$ 和 $\ell\ge1$。让 $z,v$ 遍取 $\mathbb T$，并在三种 $c$ 中选择。对于使 $S_k=S_{k+\ell}=0$ 的正权，$b/a$ 的最大值为 $P_{2^\ell}$。若取非负权并要求 $a+b+d=1$、$b\ge Ra$，则 $\max\{\abs{S_k},\abs{S_{k+\ell}}\}$ 的最小值为 $\Delta_{2^\ell}(R)$。}
\end{cor}

\begin{prf}
\Bi{Put $N=2^\ell$, $s=c^{N-1}$ and replace $z,v$ in \eqref{s:sums} by $z^{2^k},c^{1-2^k}v^{2^k}$. The resulting sums are $S_k$ and $sS_{k+\ell}$. Each new direction ranges independently over the circle. Since $N-1$ is odd, the three possible multipliers $s$ are $1,\ii,-\ii$. This set lies in the allowed semicircle and includes the extremal choice $s=\ii$.}%
{置 $N=2^\ell$、$s=c^{N-1}$，把~\eqref{s:sums} 中的 $z,v$ 换成 $z^{2^k},c^{1-2^k}v^{2^k}$，所得两式即为 $S_k$ 和 $sS_{k+\ell}$。两个新方向可以独立遍取整个圆周。由于 $N-1$ 是奇数，乘子 $s$ 的三个可能值为 $1,\ii,-\ii$。它们都在允许的半圆中，且包含取等所需的 $s=\ii$。}
\end{prf}

\begin{prop}\label{s:three}
\Bi{Let $(a,b,d)=(1,r,u)$ with $r,u>0$. For $S_0=S_1=0$, all possibilities up to simultaneous conjugation have $z=\omega=\exp(2\pi\ii/3)$ and are given by the table.}%
{设 $(a,b,d)=(1,r,u)$，其中 $r,u>0$。使 $S_0=S_1=0$ 的全部构型在允许同时取共轭的意义下都有 $z=\omega=\exp(2\pi\ii/3)$，其余参数见下表。}
\begin{center}
\begin{tabular}{@{}ccccr@{}}
\toprule
 $r$ & $u$ & $v$ & $c$ & $\abs{S_2}$\\
\midrule
 $1$ & $1$ & $\omega^2$ & $1$ & $0$\\
 $2$ & $\sqrt3$ & $-\ii$ & $\ii$ & $2\sqrt3$\\
 $1/2$ & $\sqrt3/2$ & $-(\sqrt3+\ii)/2$ & $-\ii$ & $\sqrt3$\\
\bottomrule
\end{tabular}
\end{center}
\Bi{In the first row every $S_k$ vanishes.}%
{第一行中所有的 $S_k$ 都为零。}
\end{prop}

\begin{prf}
\Bi{Lemma~\ref{s:roots} and Proposition~\ref{s:vertex} leave $z^3=1$ and $v^3=c$. If $z=1$, the initial cancellation would give $v=-1$ and hence $c=-1$, which is excluded. Taking $z=\omega$ and cubing the first equality gives}%
{由引理~\ref{s:roots} 和命题~\ref{s:vertex}，只余 $z^3=1$、$v^3=c$。若 $z=1$，则首式相消要求 $v=-1$，从而 $c=-1$，不在允许范围内。取 $z=\omega$，把 $1+r\omega=-uv$ 两端立方，得到}
\[
 -u^3c=1-3r^2+r^3+(3r-3r^2)\omega .
\]
\Bi{For $c=1$ the imaginary part forces $r=1$. For $c=\pm\ii$ the real part gives $(r+1)(2r-1)(r-2)=0$. Substitution in $uv=-1-r\omega$ and $c=v^3$ gives precisely the three rows, which also suffice by Lemma~\ref{s:roots}. Since $z^4=z$ and $v^4=cv$, we get $S_2=uv(c^{-2}-1)$. In the first row, squaring always interchanges the other two cube roots.}%
{若 $c=1$，比较虚部得 $r=1$。若 $c=\pm\ii$，比较实部得 $(r+1)(2r-1)(r-2)=0$。代入 $uv=-1-r\omega$ 和 $c=v^3$，恰得表中三行。由引理~\ref{s:roots}，它们也都充分。再由 $z^4=z$ 和 $v^4=cv$ 得 $S_2=uv(c^{-2}-1)$。在第一行中，平方总是交换两个非实三次单位根。}
\end{prf}

\begin{exmp}\label{s:four}
\Bi{The smaller order $N-1$ can account for recurrent zeros. Take $h=\pi/30$, $z=\exp(2\pi\ii\cdot4/15)$, $v=c=-\ii$ and $(a,b,d)=(1,\csc h,\cot h)$. Equation~\eqref{s:attain} with $L=15$ gives $S_0=0$. The last direction is constant. Thus $S_k=0$ precisely when $z^{2^k}=z$, or equivalently $4\mid k$, since $2$ has order four modulo $15$. For a separation of four doublings the largest possible ratio is instead $F(17)>F(15)$.}%
{较小的阶数 $N-1$ 也能产生反复出现的零点。取 $h=\pi/30$、$z=\exp(2\pi\ii\cdot4/15)$、$v=c=-\ii$，权为 $(a,b,d)=(1,\csc h,\cot h)$。由~\eqref{s:attain} 中 $L=15$ 的构型得 $S_0=0$。末项方向恒定，故 $S_k=0$ 等价于 $z^{2^k}=z$。由于 $2$ 模 $15$ 的阶是四，这又等价于 $4\mid k$。相隔四次倍角时，能达到的最大权比则为 $F(17)>F(15)$。}
\end{exmp}

\subsection{\Bi{Two samples of a trinomial}{三角三项式的两点采样}}
\Bi{Let $N$ be any positive even integer and take}%
{设 $N$ 为任意正偶数，考虑}
\[
 f(x)=a+b\ee^{\ii jx}+dc\ee^{\ii l x},\qquad
 0<j<l,\quad j,l\in\Z,\quad c\in\{1,\ii,-\ii\}.
\]
\Bi{With the weights as in \eqref{s:min}, every real $x$ satisfies}%
{若权满足~\eqref{s:min} 的条件，则对每个实数 $x$ 均有}
\begin{equation}\label{s:trinomial}
 \max\{\abs{f(x)},\abs{f(Nx)}\}\ge\Delta_N(R).
\end{equation}
\Bi{Indeed \eqref{s:sums} gives $A=f(x)$ and $B=c^{N-1}f(Nx)$ with $z=\ee^{\ii jx}$, $v=c\ee^{\ii l x}$ and $s=c^{N-1}$. Equality for prescribed frequencies requires compatibility with these relations. The bound is sharp over the displayed class. To see this, set $x=\theta$ and take}%
{事实上，在~\eqref{s:sums} 中取 $z=\ee^{\ii jx}$、$v=c\ee^{\ii l x}$、$s=c^{N-1}$，即有 $A=f(x)$、$B=c^{N-1}f(Nx)$。对预先指定的频率，取等构型必须与这些关系相容。若允许在上述三项式中选择，界就是最优的。取 $x=\theta$，并令}
\[
 (j,l,c)=
 \begin{cases}
 (N+2,\,2(N+1),\,\ii)&N\equiv2\pmod4,\\
 (N,\,4N+2,\,-\ii)&N\equiv0\pmod4 .
 \end{cases}
\]
\Bi{Both choices give $s=\ii$, $z=\ii\ee^{\ii(\theta-\gamma)}$, $v=-\ii\ee^{-\ii\gamma}$. Use the weights in \eqref{s:equality} at $\max\{R,P_N\}$.}%
{两种选择都给出 $s=\ii$、$z=\ii\ee^{\ii(\theta-\gamma)}$、$v=-\ii\ee^{-\ii\gamma}$。再取~\eqref{s:equality} 中参数为 $\max\{R,P_N\}$ 的权，即可达到等号。}

\section{\Bi{Scope and verification}{适用范围与验证}}\label{s:scope}
\Bi{The restriction on the multiplier is essential. With $z=1$, $v=-1$ and $(a,b,d)=(1,r,1+r)$, any $r>0$ gives two zeros for even $N$ if $s=-1$, or for odd $N$ if $s=1$. A condition on $c$ alone needs care. At $N=4$ the choice $c=\exp(\pi\ii/3)$ has positive real part but gives $c^{N-1}=-1$. Also, $P_N\sim 2(N+1)/\pi$ as $N$ tends to infinity through even values. Thus a fixed $R$ cannot ensure a positive gap across all such $N$. The result concerns complex moduli. Taking $z=v=s=1$ makes both imaginary parts zero for any weights.}%
{对乘子的限制不可缺少。取 $z=1$、$v=-1$ 和 $(a,b,d)=(1,r,1+r)$。若 $N$ 为偶数而 $s=-1$，或 $N$ 为奇数而 $s=1$，则任意 $r>0$ 都给出两式相消。只对 $c$ 作限制时也需小心。当 $N=4$ 时，$c=\exp(\pi\ii/3)$ 实部为正，却有 $c^{N-1}=-1$。又因 $N$ 沿偶数趋于无穷时 $P_N\sim2(N+1)/\pi$，固定的 $R$ 无法对所有正偶数幂保证统一正间隔。结论针对复数的模。若只取虚部，选 $z=v=s=1$ 就能对任意权使两式虚部为零。}

\Bi{For a prescribed closed subarc of the right semicircle containing neither endpoint, the equality classification rules out the same minimum for $R\ge P_N$. Compactness gives a strict increase, but the size of that increase as a function of the two endpoints remains to be determined.}%
{若把乘子限制在右半圆内部的一条闭子弧上，取等分类表明 $R\ge P_N$ 时不再能取到原来的最小值。由紧性可知最小值严格增加。增加量如何依赖子弧的两个端点，尚待确定。}

\subsection{\Bi{Correspondence with Lean}{与 Lean 证明的对应}}
\Bi{The Lean proofs in \code{ExactResults} use the standard axioms, a fixed version of Mathlib and no numerical certificates.}%
{权比最大值定理与最小间隔定理已有 Lean 证明。配套项目中命名空间的前缀为 \code{ExactResults}。证明使用 Lean 的标准公理及固定版本的 Mathlib，无须数值证书。}

\Bi{For Theorem~\ref{s:peak}, \code{Recurrence.two_fibres} gives the root criterion and \code{Sector.sharp_peak} the attained maximum. The identity with $P_N$ is \code{Balance.peak_eq}. The strict comparison \code{Trinomial.strict_peak} uses phase rigidity. Section~\ref{s:exact} uses calculus.}%
{对定理~\ref{s:peak}，根方程判据见 \code{Recurrence.two_fibres}。两个奇数阶中较大的值可以达到，见 \code{Sector.sharp_peak}。在 \code{Balance} 模块中，\code{peak_eq} 证明该值等于 $P_N$。两阶的严格比较见 \code{Trinomial.strict_peak}，其证明用到取等构型的限制，与第~\ref{s:exact} 节的微分论证不同。}

\Bi{For Proposition~\ref{s:tilt}, see \code{global_support}, \code{equality_all} and \code{strict_below} in \code{GlobalSupport}. These cover all nonnegative weights. At $u=\pi$, \code{Incline} uses a rational estimate. For Theorem~\ref{s:gap}, \code{SharpGap} gives the minimum, all minimizers for $R\ge P_N$ and examples for each sign in \code{exact_minimum}, \code{equality_iff} and \code{witness}.}%
{命题~\ref{s:tilt} 对应 \code{GlobalSupport} 中的三项结果。对所有非负权成立的下界见 \code{global_support}，取等的充要条件见 \code{equality_all}，当 $b<P_N a$ 时的严格不等式见 \code{strict_below}。证明中 \code{Incline} 对 $u=\pi$ 采用有理数界。定理~\ref{s:gap} 对应 \code{SharpGap} 中的三项结果。最小元见 \code{exact_minimum}，当 $R\ge P_N$ 时的全部极小构型见 \code{equality_iff}，各个允许符号的取等例见 \code{witness}。}

\Bi{The two limits and face minimum are in \code{GapLimits}. See \code{DyadicPairs} for arbitrary starting times (Corollary~\ref{s:dyadicbound}), \code{CubicTable} for Proposition~\ref{s:three} and \code{Trinomial} for \eqref{s:two} and the sharp bound \eqref{s:trinomial}. The period-four example, asymptotic for $P_N$ and observation on smaller arcs have written proofs.}%
{推论~\ref{s:edges} 中的两个极限及边界面最小值见 \code{GapLimits}。推论~\ref{s:dyadicbound} 允许任意起始时刻，见 \code{DyadicPairs}。命题~\ref{s:three} 的表格见 \code{CubicTable}。式~\eqref{s:two}、式~\eqref{s:trinomial} 及其取等构造见 \code{Trinomial}。周期为四的例子、$P_N$ 的渐近式和末尾关于较小子弧的讨论保留为书面论证。}

\Disclosure
\begin{sources}
\bibitem{A} Johan Andersson. Lower bounds in some power sum problems.
Preprint (2007). \RefArxiv{0704.1879v1}.
\bibitem{BBN} Gerardo Barrera, Waldemar Barrera and Juan Pablo Navarrete.
The stability region for Schur stable trinomials with general complex coefficients.
\emph{Journal of Dynamics and Differential Equations} \textbf{37} (2025), 1807–1833.
\DOI{10.1007/s10884-023-10331-w}. \RefArxiv{2304.09147v2}.
\bibitem{HNTW} Masatake Hirao, Hiroshi Nozaki, Koji Tasaka and Satoshi Wakatsuki.
Weighted designs of harmonic index. Preprint (2026). \RefArxiv{2611.36828v1}.
\bibitem{N} Stefan Neuwirth. The maximum modulus of a trigonometric trinomial.
\emph{Journal d'Analyse Mathématique} \textbf{104} (2008), 371–396.
\DOI{10.1007/s11854-008-0028-2}. \RefArxiv{math/0703236v1}.
\bibitem{P} Franz Peherstorfer. Positive trigonometric quadrature formulas and quadrature on the unit circle.
\emph{Mathematics of Computation} \textbf{80} (2011), 1685–1701.
\DOI{10.1090/S0025-5718-2011-02414-2}. \RefArxiv{1001.2451v1}.
\end{sources}
\end{document}
