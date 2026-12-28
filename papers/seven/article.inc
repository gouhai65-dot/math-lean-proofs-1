\def\VersionDate{2026-12-28}
\def\PaperName{\Bi{Seven ellipse perimeters and modular derivatives}{七个椭圆周长与模函数导数}}
\def\DisplayTitle{\Bi{Seven ellipse perimeters\\and modular derivatives}{七个椭圆周长与模函数导数}}
\def\ShortName{\Bi{Seven ellipse perimeters}{七个椭圆周长}}
\def\FieldName{\Bi{NUMBER THEORY AND GEOMETRY}{数论与几何}}
\newcommand{\trd}{\operatorname{trdeg}}
\begin{document}
\Front{\Bi{Can a polynomial relation involve fewer than eight perimeters of nonsimilar noncircular ellipses with rational axis ratios and algebraic semiaxes? We give a negative answer using an external Lean theorem on values of the modular invariant and its derivatives. We identify exactly where this input enters. Even for two quartets, independence of any seven lengths is equivalent to a joint transcendence degree of seven. We prove this equivalence in Lean directly for the integrals. Independently of results on special values, we obtain sharp thresholds of eight and twelve for identities along a common translation.}%
{对半轴为代数数、轴比有理、互不相似的非圆椭圆，少于八个周长能否满足多项式关系？本文引用一条关于模函数及其导数值的外部 Lean 定理，给出否定答案，并指出证明依赖这条定理的具体步骤。即使只取两组各四个周长，任意七项代数无关也等价于相应积分的联合超越次数为七。我们用 Lean 对实际积分证明了这一等价。另对共同平移的函数族，无须特殊值独立性结果就能证明八项与十二项两个精确门槛。}}%
{\Bi{ellipse perimeter, modular invariant, algebraic independence, monodromy}{椭圆周长，模不变量，代数无关，单值群}}

\section{\Bi{The smallest dependent sets}{最小相关族}}
\Bi{Put $F=\overline{\Q}$ in $\C$. All semiaxes in this section are positive real algebraic numbers. Write $L(a,b)$ for perimeter. Shape means $b/a$, with $a>b$. We count each shape only once. Rescaling any representative by a positive algebraic factor does not affect independence. The coefficient field may be as large as the following field, where $\ell$ runs over primes.}%
{在 $\C$ 中取 $F=\overline{\Q}$。本节所有半轴均为正实代数数。记周长为 $L(a,b)$。约定 $a>b$，称 $b/a$ 为形状。每种形状只取一次。将某个代表按正代数比例缩放不影响独立性。下式中 $\ell$ 遍历素数。系数域可以扩大到}
\[
 B_* = F\big(\log\ell,\ \zeta(2h+3)\ (h=0,1,\ldots)\big).
\]
\Bi{For $p>q>0$, set $g=p^2+q^2$. Call the four shapes below a quartet when $p,q$ are rational. For arbitrary real parameters $p>q>0$, put}%
{取 $p>q>0$，令 $g=p^2+q^2$。当 $p,q$ 有理时，称下列四个形状为一个四元类。对一般实参数，记}
\[
\begin{array}{ll}
 A=L(p^2,q^2),& B=L(g,2pq),\\
 C=L(g,p^2-q^2),& D=L((p+q)^2,(p-q)^2).
\end{array}
\]
\begin{equation}\label{sv:Q}
\begin{aligned}
 Q_{p,q} &=(g^2+4p^2q^2)AC-g^2BC+(p^4+q^4)BD-g^2AD,\\
 d_{p,q}&=16p^2q^2(p^2-q^2)^2,\qquad Q_{p,q}=d_{p,q}\pi.
\end{aligned}
\end{equation}
\Bi{The last equality is the integral identity of \cite[Thm.~1.1]{First}. At $(p,q)=(2,1)$ it gives $41AC-25BC+17BD-25AD=576\pi$. Together with $(4,1)$ this yields $Q_{4,1}=100Q_{2,1}$ on eight distinct shapes, without a transcendence input.}%
{末式是文献~\cite[定理~1.1]{First} 的积分恒等式。取 $(p,q)=(2,1)$ 得 $41AC-25BC+17BD-25AD=576\pi$。再取 $(4,1)$ 就在八个不同形状上得到 $Q_{4,1}=100Q_{2,1}$，这一步无须超越性输入。}

\begin{thm}\label{sv:main}
\Bi{We use the external theorem stated in Section~\ref{sv:mod}.}{本定理引用第~\ref{sv:mod} 节的外部定理。}
\Bi{For $n$ distinct rational shapes in $(0,1)$ let $f$ be the number of complete quartets among them. The transcendence degree of their perimeters over $F$, and also over $B_*$, is}%
{取 $(0,1)$ 中 $n$ 个不同有理形状，设其中有 $f$ 个完整四元类。它们的周长在 $F$ 和 $B_*$ 上的超越次数均为}
\[
 n-\max(0,f-1).
\]
\Bi{The inclusion-minimal dependent sets consist of precisely two complete quartets. In particular every seven perimeters are algebraically independent.}%
{按包含关系极小的相关族恰为两个完整四元类的并。特别地，任意七个这样的周长代数无关。}
\end{thm}

\Bi{The claim concerns arbitrary polynomials in the lengths alone. Allowing $\pi$ as a coefficient already gives a dependence among four perimeters in \eqref{sv:Q}. The earlier proof in \cite{First} used a joint period hypothesis H for mixed products. Here we cite a specific external theorem with a proof term for the non-CM situation. The proof below discharges this use of H without assuming any statement for mixed products. Our local proof checker covers the recovery result and algebraic implications, with the external input kept explicit.}%
{这里考虑只含周长的任意多项式。允许系数含 $\pi$ 时，式~\eqref{sv:Q} 已给出四个周长的关系。前稿~\cite{First} 使用了涉及混合乘积的联合周期下界 H。本文在非复乘范围内引用一条有证明项的外部定理，由此推出所需下界，无须预设混合乘积的结论。本地形式化覆盖恢复定理与代数推论，外部输入保留为显式前提。}

\section{\Bi{What seven measurements recover}{七个周长能恢复什么}}\label{sv:recover}
\Bi{Use the modulus convention for the complete elliptic integrals $K,E$. Set $k=(p^2-q^2)/g$, $c=2pq/g$, $x=k^2$, so $c^2=1-x$. Write $K,E,K_c,E_c$ for their values at $k,c$. The two Landen transformations and Legendre's identity give \cite{DLMF,First}}%
{完全椭圆积分 $K,E$ 的自变量取模数。令 $k=(p^2-q^2)/g$，$c=2pq/g$，$x=k^2$，则 $c^2=1-x$。以 $K,E,K_c,E_c$ 表示两积分在 $k,c$ 处的值。由两次 Landen 变换与勒让德恒等式~\cite{DLMF,First}，}
\begin{equation}\label{sv:inv}
\begin{gathered}
 B=4gE,\qquad C=4gE_c,\qquad g(B-A)=8p^2q^2K,\\
 g(2C-D)=4(p^2-q^2)^2K_c,\qquad KE_c+EK_c-KK_c=\pi/2 .
\end{gathered}
\end{equation}
\begin{prop}\label{sv:seven}
\Bi{Take two parameter pairs over any real subfield containing them. Drop any one of the eight lengths. The remaining seven generate exactly the field of the eight complete integrals over that subfield. Their algebraic independence is equivalent to the latter field having transcendence degree seven.}%
{取两对实参数，以包含这些参数的任一实子域为基域。八项周长任删一项，其余七项所生的域恰为两组八个完全积分所生的域。七项周长代数无关当且仅当该域的超越次数为七。}
\end{prop}
\begin{prf}
\Bi{The intact block gives $\pi$ by \eqref{sv:Q}. At the measured point the four partial derivatives of $Q_{p,q}$, divided by $4g^3$, are, in order,}%
{完整组由式~\eqref{sv:Q} 给出 $\pi$。按 $A,B,C,D$ 的顺序，在实测点将 $Q_{p,q}$ 的四个偏导数除以 $4g^3$，由式~\eqref{sv:inv} 得}
\[
\begin{array}{ll}
 x(K_c-E_c), & x(E_c-(1-c^2/2)K_c),\\
 c^2(E-(1-x/2)K), & c^2(K-E)/2 .
\end{array}
\]
\Bi{Their signs are $+,-,-,+$. Indeed $E(v)<(1-v^2/2)K(v)<K(v)$ for $0<v<1$. In the integral of $(\sin^2\theta-1/2)/\sqrt{1-v^2\sin^2\theta}$ pair $\theta$ with $\pi/2-\theta$. The larger weight multiplies the positive term. As $Q$ is affine in each missing variable, that variable can be recovered by division. Now \eqref{sv:inv} is an invertible linear change within each block. Seven generators are independent exactly at transcendence degree seven.}%
{四个符号依次为正、负、负、正。事实上对 $0<v<1$ 有 $E(v)<(1-v^2/2)K(v)<K(v)$。在 $(\sin^2\theta-1/2)/\sqrt{1-v^2\sin^2\theta}$ 的积分中把 $\theta$ 与 $\pi/2-\theta$ 配对，正项的权较大。因 $Q$ 对缺项是一次的，可用除法恢复该项。式~\eqref{sv:inv} 在各组内给出可逆线性变换。七个生成元独立恰好等价于超越次数为七。}
\end{prf}

\Bi{Consequently, the proposed minimum already forces the two-class case of H for every pair of distinct rational quartets. Individual four-entry independence cannot by itself supply this step. For example, take independent indeterminates $P,X,U,Y,V,W$. Set the top left, bottom left and top right entries to $(X,U,Y)$ and $(X^2,V,W)$ respectively, then complete both matrices to determinant $P$. Each matrix has four independent entries. Together they have transcendence degree six. This is a field model, not a pair of elliptic curves.}%
{因此，所求最小性本身已蕴含 H 在任意两个不同有理四元类上的结论。逐类的四元独立不能单独提供这一步。例如取六个独立不定元 $P,X,U,Y,V,W$，以 $(X,U,Y)$ 和 $(X^2,V,W)$ 各作矩阵左上、左下、右上三个元，再按行列式 $P$ 补全。每个矩阵的四个元独立，合起来的超越次数却只有六。该例只检验域论推理，并不来自椭圆曲线。}

\section{\Bi{A modular theorem and its application}{模函数定理及其应用}}\label{sv:mod}
\say{External theorem used.}{所引用的外部定理。}
\Bi{We use the analytic assertion \code{Combined.assembled} of OpenAI \cite{Spec,Proof}. For a finite list of upper half-plane points $\tau_i$ with algebraic $j(\tau_i)$ require, for $a,b,c,d\in\Q$, $(c,d)\ne(0,0)$,}%
{我们使用 OpenAI 的解析定理 \code{Combined.assembled}~\cite{Spec,Proof}。取上半平面的有限列 $\tau_i$，要求各 $j(\tau_i)$ 为代数数，且当 $a,b,c,d\in\Q$，$(c,d)\ne(0,0)$ 时满足}
\[
 a\tau_i+b=(c\tau_i+d)\tau_j
 \quad\Longrightarrow\quad i=j,\quad b=c=0,\quad a=d.
\]
\Bi{Then $\pi$ and all $\tau_i,j'(\tau_i),j''(\tau_i)$ are algebraically independent over $B_*$. Indeed the cited statement includes the generators of $B_*$ in a single independent family over $F$. Clear denominators in the finitely many generators used by any proposed relation. Here $j=E_4^3/\Delta$ with leading term $q^{-1}$ for $q=\exp(2\pi i\tau)$, and derivatives are ordinary derivatives in $\tau$. For related joint results with explicit conditions see Zhang \cite{Zhang}.}%
{则 $\pi$ 和所有 $\tau_i,j'(\tau_i),j''(\tau_i)$ 在 $B_*$ 上代数无关。引文中把 $B_*$ 的生成元也列入了在 $F$ 上的独立族。对任一待检关系，只需在所涉及的有限多个生成元中清分母。这里 $j=E_4^3/\Delta$，对 $q=\exp(2\pi i\tau)$ 的展开首项为 $q^{-1}$，导数是对 $\tau$ 的普通导数。相关的条件性联合结论见 Zhang~\cite{Zhang}。}

\begin{lem}\label{sv:jets}
\Bi{Choose one algebraic $x=k^2$ in $(0,1)$ from each of $r$ pairwise nonisogenous complex Legendre curves without complex multiplication. On using the cited theorem, $\pi$ and the $r$ triples $(K,E,K_c)$ are algebraically independent over $B_*$. The corresponding extension from the field generated by $\pi$ and the modular triples to that generated by $\pi$ and the integral triples has degree exactly $2^r$.}%
{取 $r$ 条无复乘、在复数域上两两不同源的 Legendre 曲线，参数 $x=k^2$ 均在 $(0,1)$ 内且代数。引用上述定理，则 $\pi$ 和 $r$ 组三元组 $(K,E,K_c)$ 在 $B_*$ 上代数无关。由 $\pi$ 和模函数三元组生成的域扩到由 $\pi$ 和积分三元组生成的域，次数恰为 $2^r$。}
\end{lem}
\begin{prf}
\Bi{The full periods give $\tau=iK_c/K$ and $j(\tau)=J(x)$, with $J$ below \cite[\S\,2]{First}. A rational fractional transformation taking one point to another has nonzero determinant, as a singular one would give a real value. Thus it identifies their lattices up to scaling and commensurability, giving an isogeny. A nonscalar self-relation would make the point imaginary quadratic. This verifies both hypotheses.}%
{整周期给出 $\tau=iK_c/K$，$j(\tau)=J(x)$，其中 $J$ 如下式~\cite[第 2 节]{First}。将一点映到另一点的有理分式变换的行列式非零，否则像为实数。因此两格经缩放后可公度，给出同源。非标量的自身关系会使该点成为虚二次点。于是两项前提均成立。}
\[
 J(x)=256\frac{(1-x+x^2)^3}{x^2(1-x)^2},\qquad U=x(1-x)K^2 .
\]
\Bi{Differentiating in $x$ gives $2x(1-x)K_x=E-(1-x)K$ and $2x(1-x)(K_c)_x=xK_c-E_c$ \cite{DLMF}. Thus by \eqref{sv:inv}}%
{对 $x$ 求导得 $2x(1-x)K_x=E-(1-x)K$ 及 $2x(1-x)(K_c)_x=xK_c-E_c$~\cite{DLMF}。由式~\eqref{sv:inv}，}
\begin{equation}\label{sv:jetsform}
\begin{aligned}
 \tau_x&=-i\pi/(4U), & U_x&=KE-xK^2,\\
 j'(\tau)&=(4i/\pi)U J_x, &
 j''(\tau)&=(4i/\pi)^2U[U J_{xx}+(KE-xK^2)J_x].
\end{aligned}
\end{equation}
\Bi{The $1+3r$ independent numbers thus lie in a field with just $1+3r$ generators over $B_*$. This proves independence. Conversely,}%
{这 $1+3r$ 个独立数落在 $B_*$ 上仅有 $1+3r$ 个生成元的域中，故这些生成元独立。反过来，}
\[
 \frac{J_x}{J}=\frac{(2x-1)(1+x)(2-x)}{x(1-x)(1-x+x^2)}\ne0
\]
\Bi{since $x=1/2$ gives the square lattice. Recover $K^2,KE,K_c/K$ in this order from $j',j'',\tau$. Adjoining one square root per block suffices. Independently negating all three integrals of each block fixes the modular data and defines $2^r$ distinct automorphisms by independence. This proves the degree claim.}%
{因为 $x=1/2$ 对应方格。由 $j',j'',\tau$ 依次恢复 $K^2,KE,K_c/K$。每组添一个平方根即足够。由独立性，每组的三个积分同时变号给出固定模函数数据的自同构，各组独立选择得到 $2^r$ 个不同自同构。这就证明了次数断言。}
\end{prf}

\begin{prf}[\Bi{Proof of Theorem~\ref{sv:main}}{定理~\ref{sv:main} 的证明}]
\Bi{We use only the rational classification in \cite[\S\,6]{First}, which uses Kenku's bounds \cite{Kenku} and is independent of H. Rational noncircular shapes are non-CM. In each geometric isogeny class the rational shapes form either a quartet or a pair $\{z,(1-z)/(1+z)\}$. Complete a pair to an auxiliary algebraic quartet by taking $p=1$, $q=\sqrt z$ and retaining $A,C$. In the four-position construction the curves at $B,C$ are complementary, and the other two are linked to them by Landen steps. Thus filling in auxiliary positions keeps the classes distinct.}%
{这里只使用文献~\cite[第 6 节]{First} 中不依赖 H 的有理分类，该分类用到 Kenku 界~\cite{Kenku}。有理非圆形状均无复乘。每个几何同源类中的有理形状或者组成四元类，或者是一对 $\{z,(1-z)/(1+z)\}$。对后一种情形，令 $p=1$，$q=\sqrt z$，取 $A,C$ 两个位置，把它们补成辅助代数四元组。在四元组中，$B,C$ 的曲线互补，其余两个位置通过 Landen 变换与它们相连。因此补项后不同组仍属不同的类。}

\Bi{Take three positions in each class, including every selected position in an incomplete class. Together with $\pi$ these generate the full integral field by the recovery calculation. They are independent by Lemma~\ref{sv:jets} and the count. If $f=0$, restrict this independent tuple. Otherwise replace $\pi$ by the fourth perimeter of one full quartet. The field and the number of generators stay the same. Retain just the desired lengths, omitting one position in each further complete quartet. Each omitted entry is recovered since the first complete quartet still gives $\pi$. This proves the rank formula, and \eqref{sv:Q} gives a relation for every two complete quartets.}%
{每类取三个位置，未选满的类要包括其全部已选位置。由恢复计算，这些量与 $\pi$ 生成完整积分域，由引理~\ref{sv:jets} 与计数可知它们独立。若 $f=0$，只需取独立族的子族。否则用一个完整四元类的第四个周长换掉 $\pi$，生成域与生成元个数均不变。再只保留所需周长，其余每个完整组先少取一项。第一个完整组仍给出 $\pi$，因而每个少取的周长都可恢复。秩公式得证。任意两个完整组由式~\eqref{sv:Q} 给出关系。}
\end{prf}

\Bi{Only $r\le7$ is needed to exclude all shorter relations. For the two-quartet test, Proposition~\ref{sv:seven} and the finite extension calculation also show why merely replacing the name of H by a statement about modular derivatives would be insufficient. It is the availability of a proved external statement that matters.}%
{排除长度小于八的关系只需 $r\le7$。对两完整组的检验，命题~\ref{sv:seven} 和有限扩张计算也说明，单把 H 改写成模函数导数命题并不会减弱问题。关键在于外部命题有可定位的证明。}

\section{\Bi{Relations along a common translation}{沿同一平移的周长关系}}\label{el:translate}
\Bi{Fix distinct nonnegative integers $c_1,\ldots,c_m$. In quartet $j$ take $p_j=t+c_j$, $q=1$, with $t>1$. Select at least one of $A,B,C,D$ from each quartet, retaining $n$ functions $\mathbf L(t)$ in all. Let $f$ count the quartets retained in full. Write $F=\overline{\mathbb Q}$ and $R_j=Q_{p_j,1}/d_{p_j,1}$ in the corresponding indeterminates, where $d_{p,1}=16p^2(p^2-1)^2$. The following results concern functions and require no conjecture on period values.}%
{固定互异的非负整数 $c_1,\ldots,c_m$。第 $j$ 组取 $p_j=t+c_j$，$q=1$，其中 $t>1$。每组从 $A,B,C,D$ 至少选一个，共得 $n$ 个函数 $\mathbf L(t)$，其中有 $f$ 组全部选入。记 $F=\overline{\mathbb Q}$，以相应的不定元写 $R_j=Q_{p_j,1}/d_{p_j,1}$，其中 $d_{p,1}=16p^2(p^2-1)^2$。以下函数结论无须假定任何周期值猜想。}

\begin{thm}\label{el:transrank}
\Bi{Over $F(t)$ the ideal of relations is generated by the differences $R_i-R_j$ between complete quartets. The transcendence degrees of $\mathbf L(t)$ over $F(t)$ and over $F$ are respectively}%
{在 $F(t)$ 上，全部关系由完整组之间的差式 $R_i-R_j$ 生成。$\mathbf L(t)$ 在 $F(t)$ 和 $F$ 上的超越次数依次为}
\[
 n-\max(0,f-1),\qquad n-\max(0,f-2).
\]
\Bi{Thus the smallest dependent selections have eight and twelve entries, respectively, when enough quartets are available.}%
{因此，只要备选组足够多，两种系数域下最小的相关子族分别有八项、十二项。}
\end{thm}
\begin{prf}
\Bi{In one quartet suppress the index. Put $g=p^2+1$, $k=(p^2-1)/g$, $k'=2p/g$ and $\lambda=k^2$. Primes indicate the complementary modulus. The four lengths are an invertible linear change over $F(t)$ of the entries of}%
{在一组内省略下标。置 $g=p^2+1$，$k=(p^2-1)/g$，$k'=2p/g$ 及 $\lambda=k^2$。撇号表示取互补模数。四周长由下列矩阵的四个元经 $F(t)$ 上的可逆线性变换得到}
\[
 M=\begin{pmatrix}K&K'\\ E&K'-E'\end{pmatrix},\qquad
 \det M=-\pi/2 .
\]
\Bi{Indeed $B=4gE$, $C=4gE'$, $g(B-A)=8p^2 K$ and $g(2C-D)=4(p^2-1)^2 K'$. The determinant equation is precisely $R_j=\pi$.}%
{事实上 $B=4gE$，$C=4gE'$，$g(B-A)=8p^2 K$，$g(2C-D)=4(p^2-1)^2 K'$。行列式等式恰给出 $R_j=\pi$。}

\Bi{The top entries solve the Gauss equation $\lambda(1-\lambda)y''+(1-2\lambda)y'-y/4=0$ in $\lambda$. The lower entry in either column is $(1-\lambda)(y+2\lambda\,dy/d\lambda)$. Near zero, $K'=-(K/\pi)\log\lambda$ plus a holomorphic function, and near one the roles interchange with $\lambda$ replaced by $1-\lambda$ \cite[\S\S\,15.10, 19.4, 19.5, 19.12]{DLMF}. Based in $(0,1)$, positive turns about zero and one thus add $-2i$ times one column to the other, in opposite directions. Their powers are Zariski dense in the two elementary unipotent subgroups, which generate $\mathrm{SL}_2(\mathbb C)$.}%
{上行两项满足关于 $\lambda$ 的高斯方程 $\lambda(1-\lambda)y''+(1-2\lambda)y'-y/4=0$。两列的下项都由上项 $y$ 经 $(1-\lambda)(y+2\lambda\,dy/d\lambda)$ 得到。在零点附近，$K'=-(K/\pi)\log\lambda$ 加一个全纯函数。在一点附近，交换两者并将 $\lambda$ 换为 $1-\lambda$ 即可~\cite[\S\S\,15.10, 19.4, 19.5, 19.12]{DLMF}。从 $(0,1)$ 内出发，分别正绕零点和一点，便是给一列加上另一列的 $-2i$ 倍，两次方向相反。各自的幂在相应的初等幺幂子群内 Zariski 稠密，这两个子群生成 $\mathrm{SL}_2(\mathbb C)$。}

\Bi{The map $p\mapsto\lambda$ is a finite covering off $0,1,\infty$ in the target and their preimages, so positive powers of both loops lift to loops. In the $t$-plane the finite punctures are $\{0,\pm1,\pm i\}-c_j$. Removing all other punctures leaves the projection to each factor dense, since loops can be perturbed to avoid extra points. For the least $c_j$, the rightmost puncture $1-c_j$ belongs to this factor alone. A small loop there acts by a nontrivial unipotent in that factor (local degree two) and trivially elsewhere. Conjugating its powers by the joint group and taking Zariski closure gives the entire factor, since all conjugates of an elementary unipotent subgroup generate it. Project away this factor and repeat. The joint closure is therefore the full product.}%
{去掉目标的 $0,1,\infty$ 及源中的原像后，$p\mapsto\lambda$ 是有限覆盖，故两条回路各有正次幂提升为回路。第 $j$ 组在 $t$ 平面的有限穿孔为 $\{0,\pm1,\pm i\}-c_j$。再删去其他组的穿孔不影响各投影的稠密性，因为回路可微扰避开有限个额外点。最小的 $c_j$ 给出最靠右的穿孔 $1-c_j$，只属于这一组。绕它的小回路在本组作用为非平凡幺幂元（局部次数为二），在其余各组作用平凡。将其各次幂用联合群共轭后取 Zariski 闭包，便包含这整个因子，因为初等幺幂子群的全体共轭生成该因子。投影掉此因子再重复，联合闭包就是全直积。}

\Bi{Any relation over $\mathbb C(t)$ continues around every loop. At each regular base point away from coefficient poles its specialization vanishes on the product of the fixed determinant varieties, since each is a single right orbit. Hence the only equations are $R_j=\pi$. Indeed, reducing by these equations with a fixed monomial order in disjoint variables gives a remainder vanishing after every generic specialization, hence zero. Each determinant variety is smooth and irreducible. In an incomplete quartet one can solve generically for an omitted coordinate, leaving no equation.}%
{任何 $\mathbb C(t)$ 系数关系都沿回路延拓。在避开系数极点的任一正则基点，专门化的关系消失于固定行列式簇的乘积上，因为每个簇都是一个右轨道。因此只有 $R_j=\pi$ 这些方程。具体地，各行列式簇光滑且不可约。按固定单项式序，用变量互不相交的这些方程约化，余式在一般基点专门化后总为零，故恒为零。对未选全的组，可在一般点解出一个遗漏的坐标，不留下方程。}

\Bi{The same equations suffice over $F(t,\pi)$ by scalar extension and contraction. Since $\pi$ is transcendental over $F(t)$, we may eliminate it as an indeterminate. More explicitly, for $f\ge1$ the quotient by the differences is a domain in which one retained $R_i$ is transcendental. In fact, introducing $P$ and writing $R_j=P$, one obtains a free $F(t)[P]$-module by monic division in the disjoint blocks, and the generic fibre is the product just studied. This gives the first degree formula, including the immediate case $f=0$.}%
{由扩域再收缩，同样的方程在 $F(t,\pi)$ 上已足够。因 $\pi$ 在 $F(t)$ 上超越，可把它当作不定元消去。详言之，$f\ge1$ 时引入 $P$ 写成 $R_j=P$，按各组分别作首一除法，商环在 $F(t)[P]$ 上自由，一般纤维就是上述乘积。因此消元所得的差式商环是整环，保留的一个 $R_i$ 在其中超越。这给出第一式，$f=0$ 时结论直接成立。}

\Bi{If $f\ge2$, then $t$ is algebraic over $F(\mathbf L(t))$. In a difference for two full quartets with $c_i<c_j$, freeze the lengths, replace $t$ by $T$ in the coefficients and clear both denominators. The resulting polynomial vanishes at $t$ but at $T=1-c_i$ gives a nonzero multiple of $Q_{1,1}$ on quartet $i$. That value is nonzero by the first formula applied to this quartet alone. This proves the second formula.}%
{若 $f\ge2$，则 $t$ 在 $F(\mathbf L(t))$ 上代数。取 $c_i<c_j$ 的两个完整组，固定周长，把差式系数中的 $t$ 换成 $T$，并乘去两个分母。所得多项式在 $t$ 处为零，在 $T=1-c_i$ 处则为第 $i$ 组上 $Q_{1,1}$ 的非零倍数。单对这一组用第一式即知该值非零。第二式得证。}
\end{prf}

\begin{prop}\label{el:transzeros}
\Bi{Let $G\in\mathbb C[t,\mathbf X]$ have degrees at most $T$ in $t$ and $d$ in $\mathbf X$ (total), with $\beta=T+6d>0$. Unless identically zero, $G(t,\mathbf L(t))$ has at most $B_m(T,d)$ distinct zeros on $t>1$, where}%
{设 $G\in\mathbb C[t,\mathbf X]$ 关于 $t$ 的次数至多 $T$，关于 $\mathbf X$ 的总次数至多 $d$，且 $\beta=T+6d>0$。若 $G(t,\mathbf L(t))$ 不恒为零，它在 $t>1$ 的不同零点数至多为}
\[
 B_m(T,d)=2^{r(r-1)/2+1}\beta(5m+2+\beta)^r,\qquad r=1+4m .
\]
\end{prop}
\begin{prf}
\Bi{Write $Z_j=p_j(p_j^4-1)$, $U=1/\prod_j Z_j$. Begin a Pfaffian chain with $U$, whose derivative is $-U^2(d/dt)\prod_j Z_j$. In each quartet append $a=E/K$, $b=K/g$, $a_*=E'/K'$, $b_*=K'/g$. With $W=U\prod_{\ell\ne j}Z_\ell$ and $v=(p^2-1)^2$, differentiation gives}%
{写 $Z_j=p_j(p_j^4-1)$，$U=1/\prod_j Z_j$。Pfaff 链首项 $U$ 的导数为 $-U^2(d/dt)\prod_j Z_j$。

在每一组中顺次添入以下四项
\[
 a=E/K,\qquad b=K/g,\qquad a_*=E'/K',\qquad b_*=K'/g .
\]
记 $W=U\prod_{\ell\ne j}Z_\ell$，$v=(p^2-1)^2$。逐项求导得}
\[
\begin{aligned}
 \dot a &=W[4p^2(2a-1)-g^2a^2],&
 \dot b &=W[g^2a-4p^2-2p^2(p^2-1)]b,\\
 \dot a_* &=W[g^2a_*^2-v(2a_*-1)],&
 \dot b_* &=W[v-g^2a_*-2p^2(p^2-1)]b_* .
\end{aligned}
\]
\Bi{Each derivative is a polynomial of degree at most $5m+2$ in $t$ and the chain up to that entry. The lengths have degree at most six since $B=4g^2ab$, $A=B-8p^2b$, $C=4g^2a_*b_*$ and $D=2C-4vb_*$. Apply \cite[Prop.~4.1(b)]{Pila} to a nonzero real or imaginary part.}%
{每个导数都是 $t$ 与截至本项的链变量的多项式，次数至多 $5m+2$。由 $B=4g^2ab$，$A=B-8p^2b$，$C=4g^2a_*b_*$，$D=2C-4vb_*$，周长的次数至多为六。对不恒为零的实部或虚部应用文献~\cite[命题~4.1(b)]{Pila} 即可。}
\end{prf}

\Bi{In particular, with at most seven entries, every nonzero $G\in F[t,\mathbf X]$ is nonzero on all sufficiently large integer translates. For $G\in F[\mathbf X]$ this holds up to eleven entries. The threshold depends on $G$. Neither assertion proves algebraic independence at a prescribed integer.}%
{特别地，至多七项时，每个非零 $G\in F[t,\mathbf X]$ 在一切充分大的整数平移上取非零值。对 $G\in F[\mathbf X]$，可放宽到十一项。起始阈值依赖于 $G$。两条结论都不能推出指定整数处的代数无关性。}

\Bi{For comparison, let $3\le p_j\le N$ vary independently over integers. Any fixed nonzero $G\in\mathbb C[\mathbf X]$ of degree $d\ge1$ vanishes on at most $mB_1(0,d)N^{m-1}$ tuples, with no restriction on $f$. Indeed, one quartet has transcendence degree three over $\mathbb C(p)$ and four over $\mathbb C$, since $Q_{p,1}-d_{p,1}\pi$ has leading term $-16\pi p^6$ in $p$ with lengths frozen. Induct on $m$ using a nonzero coefficient in the last block of variables. Where that coefficient survives, the last parameter has at most $B_1(0,d)$ choices.}%
{作为对照，让整数 $3\le p_j\le N$ 独立变化。任一给定的非零 $d$ 次多项式 $G\in\mathbb C[\mathbf X]$（$d\ge1$）至多在 $mB_1(0,d)N^{m-1}$ 个参数组上为零，$f$ 不受限。事实上，单组在 $\mathbb C(p)$ 上超越次数为三，在 $\mathbb C$ 上为四，因为固定周长后 $Q_{p,1}-d_{p,1}\pi$ 关于 $p$ 的首项为 $-16\pi p^6$。视 $G$ 为最后一组变量的多项式，取一个非零系数，对 $m$ 归纳。该系数未消失时，最后一个参数至多有 $B_1(0,d)$ 种选择。}

\section{\Bi{What was checked}{核查范围}}
\Bi{The external theorem has a proof term, with the two analytic conditions in Section~\ref{sv:mod} and no period conjecture in its statement. We inspected the source and compared two independent build records \cite{MIT,Second}. The module \code{Proofs.JointPeriods} occurs in both. Its import closure contains 4,806 project modules including itself. Sutherland's fresh lean4lean run reports 1,060,487 declarations checked across the larger closure. The separate whole-library run of Lean's own checker ran out of memory. These records concern a module imported by the Schanuel proof. They do not give a dedicated comparison of the elliptic statement or a separate list of its axioms. We did not rebuild that upstream library.}%
{外部定理有证明项。其陈述含第~\ref{sv:mod} 节的两项解析条件，没有周期猜想前提。我们核读源码，比对两份独立构建记录~\cite{MIT,Second}，均含 \code{Proofs.JointPeriods} 模块。计入自身，该模块的导入闭包有 4,806 个项目模块。Sutherland 的 lean4lean 整体重放记录覆盖更大的闭包，报告核查了 1,060,487 个声明。另一次使用 Lean 自身检查器的整体重放耗尽内存。这些记录涉及 Schanuel 证明所导入的模块，未对椭圆命题作专门的陈述比对或单列其公理。本项目未重编该上游库。}

\Bi{In the accompanying Lean 4.37.1 project, \code{EllipseSeven} proves Proposition~\ref{sv:seven} for actual integrals. The module \code{EllipseModular} projects the independence statement and proves the field argument for triples and one complete block. Use $u=2E$, $v=2(K_c-E_c)$, so $K_cu-Kv=\pi$. Switch complementary moduli as necessary to put two measured rows in the first column. Formulas \eqref{sv:jetsform}, rational classification and the external analytic result are written inputs. Section~\ref{el:translate} is a separate written proof independent of that result.}%
{随文的 Lean 4.37.1 工程中，\code{EllipseSeven} 对实际积分证明命题~\ref{sv:seven}。\code{EllipseModular} 抽取联合独立命题的子族，证明各组三项与一个完整组的域论推论。取 $u=2E$，$v=2(K_c-E_c)$，则 $K_cu-Kv=\pi$。必要时交换互补模数，使有两项观测的一侧成为第一列。式~\eqref{sv:jetsform}、有理分类及外部解析结果在书面论证中接入。第~\ref{el:translate} 节另有不依赖该外部结果的书面证明。}

\Disclosure
\begin{sources}
\bibitem{First} Arithmetic and Fractals.
\href{https://github.com/gouhai65-dot/math-lean-proofs-1/releases/download/v0.11.0/ellipses-en.pdf}{Linear and quadratic relations among ellipse perimeters}. Version 0.11.0.
\bibitem{DLMF} NIST. \href{https://dlmf.nist.gov/}{Digital Library of Mathematical Functions}.
Sections 15.10, 19.4, 19.5, 19.7, 19.8 and 19.12.
\bibitem{Kenku} G. Chiloyan and Á. Lozano-Robledo.
A classification of isogeny-torsion graphs of $\Q$-isogeny classes of elliptic curves.
Theorem 4.3. \RefArxiv{2001.05616}.
\bibitem{Spec} OpenAI. \href{https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/CombinedSpec.lean}{Joint algebraic independence, analytic formulation}. Lean source, lines 24--47.
\bibitem{Proof} OpenAI. \href{https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/JointPeriods.lean}{Joint periods}. Lean source, lines 313--323. Same snapshot as [4], commit 0a7d702ba75d.
\bibitem{Zhang} J. Zhang. \href{https://hexagonmath.org/2612.01560v3}{Joint algebraic independence of $\pi$, prime logarithms, noncritical Dirichlet $L$-values, damped Lerch, double polylogarithm and gamma values, and elliptic and Fermat integrals}. Hexagon 2612.01560v3.
\bibitem{Pila} J. Pila. The density of rational points on a pfaff curve. \emph{Ann. Fac. Sci. Toulouse Math.} (6) \textbf{16} (2007), 635--645. \DOI{10.5802/afst.1162}.
\bibitem{MIT} A. V. Sutherland. \href{https://math.mit.edu/~drew/schanuel/}{Verification files for Lean proofs of Schanuel's conjecture and related results}. MIT, 19 December 2026.
\bibitem{Second} C. Perassi. \href{https://github.com/carlok/openai-schanuel-build-check/tree/173cc6dcbe62c13e4202412795857f39599769fc}{An independent build of OpenAI's Lean proof of Schanuel's conjecture}. Build logs and manifests.
\end{sources}
\end{document}
