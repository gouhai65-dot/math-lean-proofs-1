\def\VersionDate{2026-12-28}
\def\PaperName{\Bi{Linear and quadratic relations among ellipse perimeters}{椭圆周长的线性与二次关系}}
\def\ShortName{\Bi{Relations among ellipse perimeters}{椭圆周长的代数关系}}
\def\FieldName{\Bi{NUMBER THEORY AND GEOMETRY}{数论与几何}}
\newcommand{\trd}{\operatorname{trdeg}}
\newcommand{\calE}{\mathcal E}
\newcommand{\ncm}{\mathrm{nc}}
\newcommand{\SL}{\mathrm{SL}}
\begin{document}
\Front{\Bi{We give a quadratic formula for the perimeters of four ellipses with semiaxes polynomial in two real parameters. Eliminating $\pi$ between two such formulas gives a relation among eight nonsimilar integral examples. Yet every finite set of noncircular ellipses with algebraic semiaxes and distinct rational axis ratios has linearly independent perimeters over the algebraic numbers. We determine the linear relations for arbitrary algebraic semiaxes. Under an explicit joint period bound we also give the full ideal of relations, with generators of degree at most two. The key data are an isogeny class and a choice of real period direction.}%
{我们给出四个椭圆周长的二次公式，半轴是两个实参数的多项式。用两组公式消去 $\pi$，得到八个互不相似的整数半轴椭圆的周长关系。另一方面，任意有限个半轴代数、轴比有理、形状互异的非圆椭圆，其周长在代数数域上线性无关。对任意代数半轴，我们确定全部线性关系。在明确的联合周期下界假设下，还能确定由一次式与二次式生成的完整关系理想。关键数据是同源类和实周期方向。}}%
{\Bi{ellipse perimeter, elliptic integral, isogeny, algebraic independence}{椭圆周长，椭圆积分，同源，代数无关}}

\section{\Bi{Four perimeters and a common constant}{四个周长与一个公共常数}}\label{el:start}
\Bi{Let $L(a,b)$ and $S(a,b)$ be the perimeter and area of the ellipse with semiaxes $a\ge b>0$. All lengths are measured in the same unit. For real $p>q>0$ put $g=p^2+q^2$ and set}%
{记半轴为 $a\ge b>0$ 的椭圆的周长、面积为 $L(a,b),S(a,b)$。所有长度采用同一单位。对实数 $p>q>0$，置 $g=p^2+q^2$，记}
\[
\begin{array}{ll}
 A=L(p^2,q^2),&B=L(g,2pq),\\
 C=L(g,p^2-q^2),&D=L((p+q)^2,(p-q)^2).
\end{array}
\]
\begin{thm}\label{el:family}
\Bi{For every such pair the following quadratic expression has a prescribed value.}%
{对上述每一对参数，下列二次式的值都可显式给出。}
\begin{equation}\label{el:quad}
\begin{aligned}
 Q_{p,q}&=(g^2+4p^2q^2)AC-g^2BC+(p^4+q^4)BD-g^2AD\\
        &=16p^2q^2(p^2-q^2)^2\pi .
\end{aligned}
\end{equation}
\end{thm}
\Bi{Thus $Q_{4,1}=100Q_{2,1}$. The first quartet, at $(2,1)$, has semiaxes $(4,1),(5,4),(5,3),(9,1)$ and satisfies}
{因此 $Q_{4,1}=100Q_{2,1}$。参数 $(2,1)$ 对应的四对半轴为 $(4,1),(5,4),(5,3),(9,1)$，满足}
\[
 41AC-25BC+17BD-25AD=576\pi .
\]
\Bi{The second has semiaxes $(16,1),(17,8),(17,15),(25,9)$. The eight ratios are distinct. Section~\ref{el:rational} explains why the perimeters admit no linear relation over $\overline{\Q}$, and gives the precise hypothesis under which eight is minimal for polynomial dependence among distinct rational shapes.}%
{第二组的半轴为 $(16,1),(17,8),(17,15),(25,9)$。八个轴比互异。第~\ref{el:rational} 节说明这八个周长为何没有非平凡的 $\overline{\Q}$ 系数线性关系，并给出使八成为有理轴比不同形状间多项式相关最小个数的确切假设。}

\say{Integral conventions.}{积分约定。}
\Bi{Put $t=b/a$, $k=\sqrt{1-t^2}$, $k'=t$. A prime on an integral means the complementary modulus. The speed of $(a\sin z,-b\cos z)$ and linear scaling of the disk give}%
{令 $t=b/a$，$k=\sqrt{1-t^2}$，$k'=t$。积分上的撇号表示取互补模数。由 $(a\sin z,-b\cos z)$ 的速度及圆盘的线性缩放得}
\[
 D_k(z)=\sqrt{1-k^2\sin^2z},\qquad
 (K(k),E(k))=\int_0^{\pi/2}(D_k^{-1},D_k)\dd z,
\]
\[
 L=4aE(k),\qquad S=\pi ab .
\]
\Bi{Write $T(k)=2\sqrt{k}/(1+k)$ and $h(k)=(1-k)/(1+k)$. We use two classical identities \cite{DLMF} and include the integral argument behind the formal proof. For $0\le k<1$ set $\phi=(z+\arcsin(k\sin z))/2$ on $[0,\pi]$. Its endpoints are $0,\pi/2$. With $D=D_k(z)$,}%
{记 $T(k)=2\sqrt{k}/(1+k)$，$h(k)=(1-k)/(1+k)$。以下用到两组经典恒等式~\cite{DLMF}，并给出形式证明所用的积分论证。对 $0\le k<1$，在 $[0,\pi]$ 上作代换 $\phi=(z+\arcsin(k\sin z))/2$，两个端值为 $0,\pi/2$。令 $D=D_k(z)$，则}
\[
 \frac{d\phi}{dz}=\frac{D+k\cos z}{2D},\qquad
 D_{T(k)}(\phi)=\frac{D+k\cos z}{1+k}.
\]
\Bi{Square the second formula and use $\cos(2\phi)=D\cos z-k\sin^2 z$. The positive sign follows from $D^2-k^2\cos^2 z=1-k^2$. Substitution gives}%
{将第二式平方，用 $\cos(2\phi)=D\cos z-k\sin^2 z$ 验证。因 $D^2-k^2\cos^2 z=1-k^2$，应取正号。换元即得}
\begin{equation}\label{el:landen}
 K(T(k))=(1+k)K(k),\qquad
 (1+k)E(T(k))=2E(k)-(1-k^2)K(k).
\end{equation}
\Bi{Indeed the cross term proportional to $\cos z$ integrates to zero. Eliminating $K$ between consecutive steps with $l=T(k)$ gives}%
{展开时与 $\cos z$ 成正比的交叉项积分为零。令 $l=T(k)$，对相邻两步消去 $K$ 得}
\[
 2(1-k)E(k)-(3+k)(1+k)E(l)+(1+l)(1+k)^2 E(T(l))=0 .
\]
\Bi{At $k=1/9$ the moduli are $1/9,3/5,\sqrt{15}/4$, and the coefficients after rescaling are $18,-35,20$.}%
{取 $k=1/9$ 得三个模数 $1/9,3/5,\sqrt{15}/4$，系数同比放大后为 $18,-35,20$。}

\begin{lem}\label{el:legendre}
\Bi{For $0<k<1$ the complementary integrals satisfy}%
{对 $0<k<1$，互补积分满足}
\begin{equation}\label{el:det}
 KE'+EK'-KK'=\pi/2 .
\end{equation}
\end{lem}
\begin{prf}
\Bi{Denote the left side by $J(k,c)$ with $c=k'$. Substitution of \eqref{el:landen}, using $T(h(c))=k$, gives $J(k,c)=J(h(c),T(c))$. Also $h(c)=k^2/(1+c)^2\le k^2$. Thus the first coordinate tends to zero. Set $P_0=\pi/2$. The bounds $0\le K(k)-E(k)\le P_0 k^2/c$ and $K(c)\le P_0/k$ follow directly from the integrands. Hence $(K(k)-E(k))K(c)$ tends to zero, while $K(k)E(c)$ tends to $P_0$ by dominated convergence.}%
{以 $c=k'$ 记左端为 $J(k,c)$。将 $T(h(c))=k$ 代入式~\eqref{el:landen} 得 $J(k,c)=J(h(c),T(c))$。又 $h(c)=k^2/(1+c)^2\le k^2$，故迭代后第一坐标趋于零。置 $P_0=\pi/2$。从被积函数得 $0\le K(k)-E(k)\le P_0 k^2/c$ 和 $K(c)\le P_0/k$。于是 $(K(k)-E(k))K(c)$ 趋于零，而由控制收敛，$K(k)E(c)$ 趋于 $P_0$。}
\end{prf}

\begin{prf}[\Bi{Proof of Theorem~\ref{el:family}}{定理~\ref{el:family} 的证明}]
\Bi{Put $v=(p^2-q^2)/g$, $w=2pq/g$, $X=4K(v)$, $Y=4K(w)$. The moduli of the four ellipses are $T(v),v,w,T(w)$, respectively. The differences in \eqref{el:landen} give}%
{置 $v=(p^2-q^2)/g$，$w=2pq/g$，$X=4K(v)$，$Y=4K(w)$。四个椭圆的模数依次为 $T(v),v,w,T(w)$。由式~\eqref{el:landen} 相减得}
\[
 g(B-A)=2p^2q^2X,\qquad g(2C-D)=(p^2-q^2)^2Y .
\]
\Bi{Since $v^2+w^2=1$, equation~\eqref{el:det} gives $XC+YB-gXY=8g\pi$. Substitute for $X,Y$ and multiply by $2p^2q^2(p^2-q^2)^2/g$. The left side becomes}%
{因 $v^2+w^2=1$，式~\eqref{el:det} 给出 $XC+YB-gXY=8g\pi$。代入 $X,Y$，同乘 $2p^2q^2(p^2-q^2)^2/g$。左端化为}
\[
 (p^2-q^2)^2(B-A)C+2p^2q^2B(2C-D)-g^2(B-A)(2C-D),
\]
\Bi{which expands to $Q_{p,q}$.}{展开即为 $Q_{p,q}$。}
\end{prf}

\section{\Bi{The periods of one ellipse}{单个椭圆的周期}}\label{el:period}
\Bi{From here on the semiaxes are positive real algebraic numbers. Set $F=\overline{\Q}\subset\C$ and $P=\pi$. Extending scalars from $\Q$ to $F$ leaves transcendence degree unchanged. For circles $L=2aP$ and $S=a^2P$ give degree one. Unless specified, take $0<k<1$. Put $m=k^2$ and}%
{从本节起半轴均为正实代数数。令 $F=\overline{\Q}\subset\C$，$P=\pi$。系数域由 $\Q$ 扩到 $F$ 不改变超越次数。圆满足 $L=2aP$ 及 $S=a^2P$，超越次数为一。以下除特别说明外，取 $0<k<1$。置 $m=k^2$，令}
\[
 e_1=(2-m)/3,\quad e_2=(2m-1)/3,\quad e_3=-(1+m)/3,\qquad
 \calE_k:\quad Y^2=4\prod_{j=1}^3(X-e_j).
\]
\Bi{The gaps are $1-m,m$. Here $g_2^3-27g_3^2=16m^2(1-m)^2$. Putting $x=X-e_3$, $y=Y/2$ gives $y^2=x(x-1)(x-m)$, while $x=X-e_1$ gives $y^2=x(x+t^2)(x+1)$. Use $dz=dX/Y$. Double each of the cuts $[e_1,\infty]$, $[-\infty,e_3]$ by returning on the other sheet. In the parameter $X^{-1/2}$ the cycles intersect transversally just once, so give a homology basis. Substitute $X=e_3+\csc^2 z_0$ on the first cut. Reflection $X\mapsto-X$ reduces the other to the complementary modulus. Choosing the positive real and positive imaginary directions gives full periods $\omega_1=2K,\omega_2=2\ii K'$.}%
{相邻根之差为 $1-m,m$，且 $g_2^3-27g_3^2=16m^2(1-m)^2$。置 $x=X-e_3$，$y=Y/2$，得 $y^2=x(x-1)(x-m)$。横坐标改取 $x=X-e_1$ 则得 $y^2=x(x+t^2)(x+1)$。取 $dz=dX/Y$。沿切缝 $[e_1,\infty]$ 及 $[-\infty,e_3]$ 各走一遍并从另一张片返回。在参数 $X^{-1/2}$ 下两圈横截一次，故给出同调基。第一段用 $X=e_3+\csc^2 z_0$ 换元，第二段用 $X\mapsto-X$ 反射化为互补模数。取实轴、虚轴正方向得全周期 $\omega_1=2K,\omega_2=2\ii K'$。}

\Bi{Let $\zeta'=-\wp$ with the odd normalization and let $\eta_j$ be the increment along $\omega_j$, hence $2\zeta(\omega_j/2)$ \cite{DLMF}. The residue of $\zeta$ gives $\omega_2\eta_1-\omega_1\eta_2=2\pi\ii$. To integrate the second kind form $-X\dd z$, move the real cycle off its pole to $\ii K'+[0,2K]$. Comparison of poles and values at zero gives $\wp(\ii K'+z)=e_3+m/(\wp(z)-e_3)$. For $z=\int_0^{z_0}D_k^{-1}$, $0<z<K$, we have $\wp(z)=e_3+\csc^2 z_0$. Thus $e_1-\wp(\ii K'+z)=D_k(z_0)^2$. By symmetry and the scaling $\zeta_k(\ii z)=-\ii\zeta_{k'}(z)$,}%
{令 $\zeta'=-\wp$，取奇函数规范，并记 $\eta_j$ 为沿 $\omega_j$ 的增量，故为 $2\zeta(\omega_j/2)$~\cite{DLMF}。由 $\zeta$ 的留数得 $\omega_2\eta_1-\omega_1\eta_2=2\pi\ii$。为给第二类微分 $-X\dd z$ 积分，将实圈平移至 $\ii K'+[0,2K]$ 避开极点。比较极点主部与零处值，得 $\wp(\ii K'+z)=e_3+m/(\wp(z)-e_3)$。取 $z=\int_0^{z_0}D_k^{-1}$，$0<z<K$，则 $\wp(z)=e_3+\csc^2 z_0$，故 $e_1-\wp(\ii K'+z)=D_k(z_0)^2$。由对称性和缩放式 $\zeta_k(\ii z)=-\ii\zeta_{k'}(z)$ 得}
\begin{equation}\label{el:eta}
 2E=\eta_1+e_1\omega_1,\qquad 2\ii(K'-E')=\eta_2+e_1\omega_2.
\end{equation}
\Bi{The two forms $dz,-X\dd z$ are algebraic, with zero residues and nonzero period determinant. Hence they are a de Rham basis. Write $\tau=\omega_2/\omega_1=\ii\theta$, $\theta=K'/K$. A nonscalar lattice endomorphism gives a quadratic equation for $\tau$, and conversely one clears denominators. Thus complex multiplication (CM) is equivalent to $\theta^2\in\Q$.}%
{代数微分 $dz,-X\dd z$ 留数为零，周期行列式非零，故给出德拉姆基。写 $\tau=\omega_2/\omega_1=\ii\theta$，$\theta=K'/K$。非标量格自同态给出 $\tau$ 的二次方程，反向清分母即可。因此复乘等价于 $\theta^2\in\Q$。}

\begin{prop}\label{el:one}
\Bi{For a CM ellipse, $L,S$ are algebraically independent. For a non-CM ellipse the same follows if the four periods and quasi-periods are algebraically independent. In the coordinates $(P,U,V,Z,W)$ for $(\pi,K,K',E,E')$ the corresponding kernels over $F$ are}%
{有复乘时，$L,S$ 代数无关。无复乘时，若两个周期与两个拟周期联合代数无关，也有同一结论。用坐标 $(P,U,V,Z,W)$ 表示 $(\pi,K,K',E,E')$，在上述相应前提下，$F$ 上的求值核分别为}
\[
\begin{aligned}
 &\big(V-\theta U,\ W-\theta Z-(\theta-2\gamma)U,\ P-4\theta UZ+4\gamma U^2\big),\\
 &\big(P-2(UW+VZ-UV)\big).
\end{aligned}
\]
\Bi{The algebraic constant $\gamma$ is specified in the proof.}{代数常数 $\gamma$ 由下述证明给出。}
\end{prop}
\begin{prf}
\Bi{In the CM case take a positive integer $h_0$ such that $h_0\tau$ preserves the lattice into itself. The resulting isogeny is defined over $F$ by its torsion kernel and the isomorphism of the quotient with the target. Its pullback divided by $h_0$ acts by $\tau$ on $dz$ and has determinant $\deg[h_0\tau]/h_0^2=\tau\bar\tau$ by cup product. Integrating on the first cycle gives $\eta_2=\bar\tau\eta_1+c\omega_1$ with $c\in F$. Combining with the determinant identity gives}%
{有复乘时取正整数 $h_0$ 使 $h_0\tau$ 将格映入自身。由挠点核及商曲线到目标的同构，所得同源定义在 $F$ 上。拉回除以 $h_0$ 后在 $dz$ 上作用为 $\tau$，杯积给出行列式 $\deg[h_0\tau]/h_0^2=\tau\bar\tau$。沿第一圈积分得 $\eta_2=\bar\tau\eta_1+c\omega_1$，其中 $c\in F$。联立行列式恒等式得到}
\[
 \gamma=\theta\left(e_1+\frac{c}{\tau-\bar\tau}\right),\qquad
 E=\frac{\gamma}{\theta}K+\frac{P}{4\theta K}.
\]
\Bi{Chudnovsky's CM corollary \cite[Corollary 2, p.~343]{Ch} gives independence of $K,P$. The equation $4\gamma K^2-4\theta EK+P=0$ has nonzero constant term even if $\gamma$ vanishes. Thus $K$ is algebraic over $F(P,E)$ and $P,E$ are independent. In fact $EK'>P/2$ since $E>1$ and $K'>P/2$. Applying this also to the complement gives $0<\gamma<\theta$. By \eqref{el:det} all three CM generators vanish. The quotient is $F[U,Z]$, with $K,E$ independent as they recover $K,P$. At $k=k'$ one has $\gamma=1/2$.}%
{由文献~\cite[第 343 页推论 2]{Ch} 的复乘结论，$K,P$ 独立。即使 $\gamma$ 为零，方程 $4\gamma K^2-4\theta EK+P=0$ 的常数项也非零。于是 $K$ 在 $F(P,E)$ 上代数，$P,E$ 独立。事实上由 $E>1$ 和 $K'>P/2$ 得 $EK'>P/2$，对互补模数也如此，故 $0<\gamma<\theta$。由式~\eqref{el:det}，复乘的三个生成元均消失。商环是 $F[U,Z]$，其中 $K,E$ 可恢复 $K,P$，因而独立。自互补时 $\gamma=1/2$。}

\Bi{Outside CM the four integrals are an invertible linear change of the two periods and their quasi-periods by \eqref{el:eta}. Under the stated independence, division by the monic relation in $P$ gives the exact prime kernel. Since $K>0$, the tuple $P,K,K',E$ recovers $E'$ as well. In both cases rescaling $P,E$ by nonzero algebraic factors proves the assertion.}%
{无复乘时，由全周期与式~\eqref{el:eta}，四个积分是四个周期与拟周期数据的可逆线性变换。在所述独立性下，对 $P$ 的首一关系作除法就得到完整素核。因 $K>0$，由 $P,K,K',E$ 也可恢复 $E'$。两种情形下把 $P,E$ 乘以非零代数因子即得所求。}
\end{prf}

\section{\Bi{Which perimeters share a pair of coordinates?}{哪些周长共用两个坐标？}}\label{el:rows}
\Bi{Take geometric isogeny classes. Two CM curves are isogenous exactly when their imaginary quadratic fields agree, since their normalized lattices then span the same rational plane. All their $\theta$ ratios are rational. For isogenous non-CM curves the geometric Hom group has rank one by composition with a dual isogeny. Conjugation therefore acts by a sign. The multiplier on the marked complex planes is real or purely imaginary. Reading the lattice inclusions relative to a reference curve gives exactly the alternatives}%
{按几何同源分类。两条复乘曲线同源等价于其虚二次域相同，因为归一化格的有理张成即该域，且两个域若只差非零倍数则相同。此时各 $\theta$ 之比有理。无复乘且同源时，与对偶同源复合可知几何同态群的秩为一。复共轭作用仅差符号，所以在给定标记下的复乘子为实数或纯虚数。相对参考曲线读取格包含，恰得两种情形}
\[
             \theta_j/\theta_0\in\Q\qquad\text{or}\qquad
             \theta_j\theta_0\in\Q .
\]
\Bi{Conversely clear denominators to obtain a lattice map. The tests are disjoint outside CM. These are the two directions of the class. Replacing $k_0$ by $k'_0$ exchanges them, even though the curves are isomorphic. Treat a CM class as one direction.}%
{反向清分母可得格映射。无复乘时两条件互斥，称为类的两个方向。把 $k_0$ 换成 $k'_0$ 会交换方向，尽管两曲线同构。每个复乘类只取一个方向。}

\begin{lem}\label{el:transport}
\Bi{In one direction there are algebraic coefficients with}%
{同一方向内存在代数系数使}
\begin{equation}\label{el:row}
 E_j=\beta_j E_0+\delta_j K_0,\quad
 \beta_j=K'_0/K'_j,\quad
 \frac{\delta_j}{\beta_j}=\frac{E_jK'_j-E_0K'_0}{K_0K'_0}.
\end{equation}
\Bi{Every two rows from distinct shapes are independent.}{不同形状的任意两行都线性无关。}
\end{lem}
\begin{prf}
\Bi{Choose a positive real multiplier $\alpha$ with $\alpha K_0=m_1K_j$, $\alpha K'_0=m_2 K'_j$, where $m_1,m_2$ are positive integers. It is algebraic by pullback of $dz$. Put $N=m_1m_2$. For the kernel $H_0$ let $C_0=\sum_{0\ne q\in H_0}\wp_0(q)\in F$. Comparison of poles and the constant term at zero gives}%
{取正实乘子 $\alpha$ 使 $\alpha K_0=m_1 K_j$，$\alpha K'_0=m_2K'_j$，其中 $m_1,m_2$ 是正整数。拉回 $dz$ 可知 $\alpha$ 代数。置 $N=m_1m_2$，对核 $H_0$ 记 $C_0=\sum_{0\ne q\in H_0}\wp_0(q)\in F$。比较极点及零处常数项得}
\[
 \alpha^2\wp_j(\alpha z)=\sum_{q\in H_0}\wp_0(z+q)-C_0 .
\]
\Bi{Each translated term minus $\wp_0(z)$ has an elliptic primitive $-\zeta_0(z+q)+\zeta_0(z)$. Integrating along a translated real cycle gives $\alpha m_1\eta_{1,j}=N\eta_{1,0}+C_0\omega_{1,0}$. Thus $\beta_j=m_2/\alpha$ and $\delta_j=(C_0+e_{1,j}\alpha^2-Ne_{1,0})/(\alpha m_1)$. Multiplication by $K'_j$ proves the last formula. Both positive factors of $E(k)K(k')$ strictly decrease with $k$ by the integrands. Hence the row slopes are distinct.}%
{每个平移项减去 $\wp_0(z)$ 都有椭圆函数原函数 $-\zeta_0(z+q)+\zeta_0(z)$。沿平移后的实周期积分得 $\alpha m_1\eta_{1,j}=N\eta_{1,0}+C_0\omega_{1,0}$。故 $\beta_j=m_2/\alpha$，$\delta_j=(C_0+e_{1,j}\alpha^2-Ne_{1,0})/(\alpha m_1)$。乘以 $K'_j$ 得最后一式。由被积函数知 $E(k)K(k')$ 的两个正因子均随 $k$ 严格递减，故行斜率互异。}
\end{prf}

\say{A differential check.}{用微分方程复算。}
\Bi{Write $x=K$, $u=E$, $y=K'$, $v=K'-E'$ and use a dot for differentiation in $m=k^2$. Differentiation on compact parameter intervals gives}%
{记 $x=K$，$u=E$，$y=K'$，$v=K'-E'$。以点表示对 $m=k^2$ 求导。在紧参数区间内求导得}
\[
 W=\begin{pmatrix}x&y\\u&v\end{pmatrix},\qquad
 \dot W=\frac1{2m}\begin{pmatrix}-1&(1-m)^{-1}\\-1&1\end{pmatrix}W,\qquad
 \dot\theta=-\frac{\pi}{4m(1-m)x^2}.
\]
\Bi{Indeed the integrand of $2m(1-m)\dot x-u+(1-m)x$ is $-m\,\partial_z(\sin z\cos z/D_k)$, and the second column follows by complementation. For $\theta(M)=m_1\theta(m)/m_2$ let $A=x(M)/x(m)$. The real branch exists uniquely since $\theta$ falls from infinity to zero. Differentiating first $\theta(M)$ and then $x(M)$ yields}%
{事实上 $2m(1-m)\dot x-u+(1-m)x$ 的被积函数为 $-m\,\partial_z(\sin z\cos z/D_k)$，第二列由互补变换得到。设 $\theta(M)=m_1\theta(m)/m_2$，取 $A=x(M)/x(m)$。因 $\theta$ 从无穷严格降至零，该实分支唯一存在。依次对 $\theta(M)$ 和 $x(M)$ 求导得}
\[
 A^2=\frac{m_2}{m_1}\frac{\dot M\,m(1-m)}{M(1-M)},\quad
 \beta=\frac{m_2}{m_1 A},\quad
 \delta=(1-M)A+\frac{2M(1-M)\dot A}{\dot M}-(1-m)\beta.
\]
\Bi{For coprime windings the cyclic modular equation of degree $m_1m_2$ makes $M$ algebraic over $F(m)$. These formulas require derivatives along the chosen branch. At a CM point $m_0$ take $m_1/m_2=1/\theta(m_0)^2$. Then $M(m_0)=1-m_0$ but $\dot M(m_0)=1$. By \eqref{el:row}, $\gamma=\theta(1-\delta/\beta)/2$. Logarithmically differentiating $A^2$ gives}%
{绕数互素时，次数 $m_1m_2$ 的循环模方程使 $M$ 在 $F(m)$ 上代数。须沿选定分支求导。复乘点 $m_0$ 处取 $m_1/m_2=1/\theta(m_0)^2$，则 $M(m_0)=1-m_0$，而 $\dot M(m_0)=1$。由式~\eqref{el:row}，$\gamma=\theta(1-\delta/\beta)/2$。对 $A^2$ 取对数导数即得}
\[
        \gamma=\theta\left(m_0-\tfrac12 m_0(1-m_0)\ddot M(m_0)\right).
\]

\section{\Bi{Linear relations and the joint period bound}{线性关系与联合周期下界}}\label{el:class}

\Bi{Use one representative per occupied geometric isogeny class. Let $r$ count the non-CM classes and $s$ the CM classes. In each non-CM class take $(x,u)=(K,E)$ in one direction and $(y,v)=(K',K'-E')$ in the other. Equation~\eqref{el:det} is $uy-xv=P/2$. Each measured perimeter is a linear form in the corresponding two coordinates by \eqref{el:row}, using $E'=y-v$ for the second direction. In a CM class take instead $x=K_0$, $y=P/x$. The rows are}%
{每个出现的几何同源类取一个代表。非复乘类数记作 $r$，复乘类数记作 $s$。在每个非复乘类内，一方向取 $(x,u)=(K,E)$，另一方向取 $(y,v)=(K',K'-E')$。式~\eqref{el:det} 成为 $uy-xv=P/2$。由式~\eqref{el:row}，每个周长是对应两坐标的线性型，第二方向用 $E'=y-v$。复乘类内改取 $x=K_0$，$y=P/x$，此时}
\[
 L_j=A_j x+B_j y,\quad
 A_j=4a_j(\beta_j\gamma_0/\theta_0+\delta_j),\qquad
 B_j=a_j\beta_j/\theta_0 .
\]
\Bi{Both coefficients are positive, since $E_jK'_j>P/2$ and $A_j/(4a_j\beta_j)=(E_jK'_j-P/4)/(K_0 K'_0)$. For two independent rows $Z=ax+by$, $W=cx+dy$ in this class we get}%
{由 $E_jK'_j>P/2$ 和 $A_j/(4a_j\beta_j)=(E_jK'_j-P/4)/(K_0K'_0)$ 知两系数均为正。若该类有两独立行 $Z=ax+by$，$W=cx+dy$，则}
\begin{equation}\label{el:cmq}
 (dZ-bW)(aW-cZ)=(ad-bc)^2 P .
\end{equation}

\Bi{Count distinct shapes in each direction, truncating each count at two. For a non-CM class put $d_i=d_i^++d_i^-$, the sum of its two truncated counts. For a CM class let $d_i$ be its single truncated count.}%
{在每个方向统计不同形状数，每项至多计二。非复乘类取两个截断计数之和 $d_i=d_i^++d_i^-$。复乘类以唯一方向的截断计数为 $d_i$。}

\begin{thm}\label{el:linear}
\Bi{The $F$-linear dimension of $1,P$ and all perimeters is $2+\sum_i d_i$. Two noncircular perimeters have algebraic ratio precisely for similar ellipses. Within one direction every two different shapes give algebraically independent normalized perimeters $L_i/P,L_j/P$. In particular at most one shape in that direction can have $L$ algebraic over $F(P)$.}%
{$1,P$ 和全部周长的 $F$ 线性维数为 $2+\sum_i d_i$。两个非圆椭圆的周长之比代数当且仅当它们相似。同一方向的两种不同形状给出的归一化周长 $L_i/P,L_j/P$ 代数无关。故每个方向至多有一个形状使 $L$ 在 $F(P)$ 上代数。}
\end{thm}
\begin{prf}
\Bi{The period dimension formula of W\"ustholz \cite[Corollary 16.4 and Proposition 16.5]{HW} gives $2+4r+2s$ for the span including $1,P$ and both kinds of periods. Each simple elliptic factor contributes four divided by the degree of its endomorphism algebra. The coordinates just chosen span this space together with $1,P$ by Proposition~\ref{el:one} and \eqref{el:eta}. Their number equals the dimension. Now apply Lemma~\ref{el:transport}.}%
{由周期维数公式~\cite[推论 16.4 和命题 16.5]{HW}，$1,P$ 及两类周期的张成空间维数为 $2+4r+2s$。每个单椭圆因子的贡献为四除以自同态代数的维数。由命题~\ref{el:one} 和式~\eqref{el:eta}，所选坐标与 $1,P$ 张成此空间，数目恰等于维数。再用引理~\ref{el:transport} 即得线性结论。}

\Bi{Chudnovsky's ratio theorem \cite[Theorem 3, p.~343]{Ch} gives algebraic independence of $P/\omega_1,\eta_1/\omega_1$. A rational inverse and \eqref{el:eta} give independence of $K/P,E/P$. Two distinct rows preserve this by invertibility. Two exceptional shapes would instead give transcendence degree at most one. This argument also proves that all relations among the normalized values in one direction are generated by linear row dependencies.}%
{由比值定理~\cite[第 343 页定理 3]{Ch}，$P/\omega_1,\eta_1/\omega_1$ 代数无关。用有理逆变换和式~\eqref{el:eta} 得 $K/P,E/P$ 独立。不同形状两行可逆，故保持独立。若有两个例外形状，所得超越次数至多为一，矛盾。同理，一个方向内所有归一化值的关系均由行之间的线性关系生成。}
\end{prf}

\Bi{Adjoining the nome $q=\exp(2\pi\ii\tau)$ leaves this normalized ideal unchanged after extension of scalars. Indeed Nesterenko's theorem \cite[Theorem 46]{Wald} gives transcendence degree at least three for $q,E_2(q),E_4(q),E_6(q)$. By the lattice expansions the last three numbers are $3\omega_1\eta_1/P^2$, $(3g_2/4)(\omega_1/P)^4$, $(27g_3/8)(\omega_1/P)^6$. Hence $q,K/P,E/P$ are independent. All other nomes of that direction are rational powers of $q$.}%
{加入 $q=\exp(2\pi\ii\tau)$ 后，归一化关系理想仅作标量扩张。由文献~\cite[定理 46]{Wald} 所述的独立性定理，$q,E_2(q),E_4(q),E_6(q)$ 的超越次数至少为三。由格展开，后三者依次为 $3\omega_1\eta_1/P^2$，$(3g_2/4)(\omega_1/P)^4$，$(27g_3/8)(\omega_1/P)^6$。故 $q,K/P,E/P$ 独立。同一方向内的其余参数 $q_j$ 都是 $q$ 的有理次幂。}

\say{Hypothesis H.}{假设 H。}
\Bi{For the chosen representatives the field of first and second kind periods together with $P$ has transcendence degree at least $1+3r+s$ over $F$. This is a joint input. The upper bound follows by recovering $v=(uy-P/2)/x$ and the CM entries from $x,P$. For one CM class the lower bound is classical.}%
{对所取代表，第一类、第二类周期与 $P$ 生成的域在 $F$ 上的超越次数至少为 $1+3r+s$。这是一条联合下界。由 $v=(uy-P/2)/x$ 以及复乘时从 $x,P$ 的恢复式可得同值上界。只有一个复乘类时下界由经典定理给出。}

\Bi{Here is the precise use of the preprint \cite{Orbit}. The product over a common number field gives a compatibly presented system on a point by its first cohomology \cite[Section 8.1]{Orbit}. In product bases the integral matrix is the inverse Betti to de Rham comparison. By \cite[Theorem 7.3]{Orbit} its algebraic locus contains the left orbit of the connected dyadic algebraic monodromy group in the given marking. The orbit has the dimension of the group because the matrix is invertible. For a nonempty product the classical Hodge group decomposition and Mumford--Tate theorem for products of elliptic curves \cite[Theorem 4.1 and (6)]{Milne} give dimension $3r+s+1$. Each non-CM factor gives $\SL_2$, each distinct CM field a norm-one torus, and there is one common weight. All determinants share the same Tate period. This gives H. We keep this recent input explicit throughout, without asserting independent verification of its proof.}%
{这里说明预印稿~\cite{Orbit} 的确切用途。取共同数域上乘积的一次上同调，按文献~\cite[第 8.1 节]{Orbit} 得到点上的相容系统。用乘积基时，积分矩阵是贝蒂到德拉姆比较的逆。由文献~\cite[定理 7.3]{Orbit}，在给定标记下，其代数轨迹包含连通二进代数单值群的左轨道。矩阵可逆，故轨道维数等于群维数。对非空乘积，椭圆曲线乘积已知的霍奇群分解及芒福德–泰特定理~\cite[定理 4.1 及式 (6)]{Milne} 给出维数 $3r+s+1$。每个非复乘因子给出 $\SL_2$，每个不同复乘域给出一维范数一环面，另有一个公共权重。所有行列式共用同一泰特周期。由此得到 H。本文显式保留这个近期输入，未独立验证该预印稿的整个证明。}

\begin{thm}\label{el:rank}
\Bi{For a nonempty finite family, including circles if desired, H implies}%
{对非空有限族，允许含圆，在 H 下有}
\begin{equation}\label{el:rankeq}
 \trd_{\Q}\Q(L_1,\ldots,L_n,S_1,\ldots,S_n)
       =1+\sum_{i\in\ncm}\min(3,d_i)+s .
\end{equation}
\Bi{Here the sum runs over the non-CM classes. All relations over $F$ among the measurements and $P$ are generated by the linear equations and one quadratic for each class with four non-CM rows or two CM rows after linear reduction.}%
{求和遍历非复乘类。全部测量值和 $P$ 在 $F$ 上的关系，由线性方程及线性化简后每个有四行的非复乘类或有两行的复乘类各贡献的一条二次式生成。}
\end{thm}
\begin{prf}
\Bi{Write $S_j-a_jb_jP$ and, for circles, $L_j-2a_jP$. Choose a measured row basis in each direction and subtract the corresponding linear combination from each remaining variable. In a full non-CM class invert the two row matrices and write $2(uy-xv)-P$ in those linear forms. For a full CM class use \eqref{el:cmq}. Each displayed equation is valid independently of H.}%
{写出 $S_j-a_jb_jP$，对圆再写 $L_j-2a_jP$。每方向内选一组实测行基，从其余变量逐个减去相应线性组合。在行数取满的非复乘类中反演两个行矩阵，以所得线性型写出 $2(uy-xv)-P$。复乘类行数取满时用式~\eqref{el:cmq}。各方程的成立均不需要 H。}

\Bi{First keep all auxiliary coordinates with equations $2(uy-xv)=P$ or $xy=P$. In lexicographic order with $P$ last the leading monomials are pairwise coprime. Thus the equations are a Gröbner basis and standard monomials in the other variables give a free basis over $F[P]$. The quotient injects into the generic fiber. Over $F(P)$ the factors are isomorphic to $\SL_2$ and the multiplicative group by scaling one row or eliminating one coordinate. The product is geometrically integral of dimension $3r+s$. Thus the original ring is a domain of dimension $1+3r+s$. A strictly larger prime kernel would lower dimension, contradicting H.}%
{先保留全部辅助坐标，方程为 $2(uy-xv)=P$ 或 $xy=P$。取 $P$ 最小的字典序，首单项式两两互素，故各式构成格雷布纳基，其余变量中的标准单项式给出 $F[P]$ 上的自由基。商环嵌入一般纤维。在 $F(P)$ 上，缩放一行或消去一个坐标后，各因子分别同构于 $\SL_2$ 或乘法群。乘积几何整且维数为 $3r+s$。故原环为维数 $1+3r+s$ 的整环。更大的素核会使维数下降，与 H 矛盾。}

\Bi{For the projection of an incomplete class, retain $x,u$ and $z=ay+bv$ with $(a,b)\ne(0,0)$. On a dense open set one recovers}%
{考察未取满类的投影。若保留 $x,u$ 和 $z=ay+bv$，其中 $(a,b)\ne(0,0)$，则在稠密开集上可恢复}
\[
       y=\frac{bP/2+xz}{ax+bu},\qquad v=\frac{uz-aP/2}{ax+bu}.
\]
\Bi{Exchanging directions with the determinant sign adjusted or forgetting further rows covers all other cases. A single CM row $ax+bP/x$ is nonconstant. The projections are therefore dominant over $F(P)$. In the original variables put linearly eliminated variables first, selected rows next, $P$ last. Leading monomials are again pairwise coprime, so the projected quotient is free over $F[P]$ as well. Contracting from the generic fiber gives exactly the asserted ideal without saturation. Counting the free parameters proves \eqref{el:rankeq}, since one area recovers $P$ over $F$.}%
{交换方向并调整行列式符号，或再忘掉若干行，便覆盖其余情形。单个复乘行 $ax+bP/x$ 非常数。故这些投影在 $F(P)$ 上均稠密。回到原变量，先排线性消去变量，再排所选行，最后排 $P$。首单项式仍两两互素，故投影所得商环也在 $F[P]$ 上自由。从一般纤维收缩恰得所述理想，无需饱和。因任一面积能在 $F$ 上恢复 $P$，计数即得式~\eqref{el:rankeq}。}
\end{prf}

\Bi{A basis takes one area and up to two distinct shapes per direction, subject to three per non-CM class and one per CM class, filling each capacity as far as possible. In particular the two complementary shapes and $P$ are independent outside CM under H. With perimeters alone and no circle put $D=\sum_i d_i$ and let $f$ count full classes. The rank is $D-\max(0,f-1)$. Indeed each full equation reads $P=Q_i$, so after eliminating $P$ only $Q_i-Q_1$ for $i>1$ remain in addition to the linear equations. One circle can replace $P$. For infinite families take the union of the extended ideals over finite subsets and require H on every finite subproduct. This works because every polynomial has finite support.}%
{取一个面积，再于每方向选至多两个不同形状，每非复乘类合计至多三个，每复乘类至多一个，按上限尽量取满即为超越基。特别地，在 H 下非复乘互补两形状的周长和 $P$ 联合独立。若只计周长且无圆，令 $D=\sum_i d_i$，以 $f$ 计取满的类数。秩为 $D-\max(0,f-1)$。因为每个取满的类都给出 $P=Q_i$，消去 $P$ 后除线性式外仅需 $i>1$ 的 $Q_i-Q_1$。有圆时可用一条圆周长替代 $P$。无限族取各有限子族理想扩张后的并，并要求 H 对每个有限子积成立，因为每个多项式只有有限支撑。}

\say{A smaller input for one ellipse.}{单椭圆的一个较弱输入。}
\Bi{It suffices that the four-entry evaluation kernel be stable under the single shear $(\omega_1,\eta_1)\mapsto(\omega_1+\omega_2,\eta_1+\eta_2)$, leaving the second row fixed. Iterate by pulling back polynomials. The determinant stays fixed, while $2E$ advances by $2\ii(K'-E')\ne0$. A relation in $P,E$ would have infinitely many roots at fixed transcendental $P$, so every coefficient vanishes. Abstractly the kernel can be stable with only two independent entries, by fixing the second row at $(\ii,0)$ and taking the first row free. Proving stability for the actual non-CM matrix without the recent input remains a separate problem.}%
{假定四元求值核在一次剪切 $(\omega_1,\eta_1)\mapsto(\omega_1+\omega_2,\eta_1+\eta_2)$ 下稳定，第二行不变，就已足够。拉回多项式可迭代。行列式保持不变，$2E$ 每步增加 $2\ii(K'-E')\ne0$。在固定的超越数 $P$ 处，$P,E$ 的关系式将有无穷多个根，故各系数恒为零。抽象地把第二行固定为 $(\ii,0)$，第一行取两个独立元，核已稳定。如何独立于上述近期输入证明实际非复乘矩阵的稳定性，仍有待研究。}

\section{\Bi{Exceptional pairs across directions}{不同方向组之间的例外对}}\label{el:matching}
\Bi{Count one ellipse per noncircular shape. A group is one real direction in a non-CM isogeny class or a whole CM class. We use only the classical results above. All dependence is over $F$. Replacing $P$ by the corresponding area in any rational power below merely rescales the value by an element of $F^\times$.}%
{每个非圆形状只取一个代表。把非复乘同源类中的每个实方向各算一组，复乘同源类整体算一组。本节仅用前述经典结果，代数相关性均相对于 $F$。下文有理次幂中的 $P$ 也可分别换成各自面积，这只给各项乘上 $F^\times$ 中的常数。}

\begin{thm}\label{el:pairbound}
\Bi{Between two distinct groups the pairs $(i,j)$ for which $L_i/P,L_j/P$ are algebraically dependent form a matching of size at most two. If there are two pairs, all normalized perimeters in the two groups together generate a field of transcendence degree two over $F$.}%
{在两个不同组之间，使 $L_i/P,L_j/P$ 代数相关的形状对构成一个匹配，且总共至多两对。若有两对，则两组全部归一化周长共同生成的域在 $F$ 上的超越次数恰为二。}
\end{thm}
\begin{prf}
\Bi{Each normalized perimeter is transcendental. Two partners of the same shape would be algebraic over the field generated by one value, contradicting independence within their group. Two matched pairs give a row basis on each side, the second algebraic over the first. This proves the assertion about transcendence degree.}%
{每个归一化周长都超越。同一形状若有两个配对对象，后两者都代数于一个数生成的域，与组内独立性矛盾。若有两对，两边各得一组行基，第二组基代数于第一组基生成的域，故得所述超越次数。}

\Bi{Suppose there are three pairs. Any two rows in a triple are a basis, so separate rescalings by elements of $F^\times$ give triples $(x,y,x+y)$ and $(u,v,u+v)$ in matching order. Take differentials over $F$ in the field of these values. Separability gives}%
{若有三对，因每边任两行都成基，分别乘以非零代数数后，两边可按配对顺序写成 $(x,y,x+y)$ 和 $(u,v,u+v)$。在这些值生成的域中对 $F$ 取微分，由可分性得}
\[
 \dd u=a\dd x,\qquad \dd v=b\dd y,\qquad \dd(u+v)=c\dd(x+y).
\]
\Bi{Here $a,b$ are algebraic over $F(x),F(y)$ respectively. Independence of $\dd x,\dd y$ forces $a=b=c\in F$. Indeed the algebraic closures of $F(x),F(y)$ in $\C$ intersect in $F$, since a transcendental common element would make both $x,y$ algebraic over the field it generates. In characteristic zero the constants of the differential are algebraic over $F$, so $u-ax\in F$. Multiplying by $P$ contradicts linear independence across groups with $P$.}%
{这里 $a,b$ 分别代数于 $F(x),F(y)$。由 $\dd x,\dd y$ 独立得 $a=b=c\in F$。事实上，$F(x),F(y)$ 在 $\C$ 中的代数闭包之交为 $F$，否则交中一个超越元便使 $x,y$ 都代数于它生成的域。特征零时微分为零的元素代数于 $F$，故 $u-ax\in F$。乘回 $P$ 即与跨组周长及 $P$ 的线性无关性矛盾。}
\end{prf}

\begin{thm}\label{el:cmpairbound}
\Bi{For two distinct CM classes, among all shapes $i,j$ on the respective sides and all $r\in\Q\setminus\{1/2\}$, at most one triple $(i,j,r)$ gives algebraic dependence of $L_iP^{-r},L_jP^{-r}$.}%
{对两个不同的复乘类，遍取两边的形状 $i,j$ 和所有 $r\in\Q\setminus\{1/2\}$，使 $L_iP^{-r},L_jP^{-r}$ 代数相关的三元组 $(i,j,r)$ 合计至多一个。}
\end{thm}
\begin{prf}
\Bi{Within one class two distinct shapes give independent perimeters $X,Y$ by the invertible change from $K,P/K$. By \eqref{el:cmq} we have $P=Q(X,Y)=AX^2+BXY+CY^2$, a nondegenerate form with $A,C<0<B$ by positivity of both rows. The scaled pair recovers $P^{1-2r}$ and remains independent since $P$ is algebraic over the field of that power. Even one scaled value is transcendental over $F(P)$, since otherwise its row would make $K$ algebraic over $F(P)$.}%
{同类不同形状的周长 $X,Y$ 由 $K,P/K$ 可逆换基得到，故代数无关。由式~\eqref{el:cmq} 有 $P=Q(X,Y)=AX^2+BXY+CY^2$，二次式非退化，两行系数均正给出 $A,C<0<B$。缩放后两项能恢复 $P^{1-2r}$，故仍独立，因为 $P$ 代数于该幂生成的域。单项也在 $F(P)$ 上超越，否则由其行表达式可知 $K$ 代数于 $F(P)$。}

\Bi{Suppose two triples occur. Denote their exponents by $r,s$ and put $x=XP^{-r},y=YP^{-s}$ on one side and $u=UP^{-r},v=VP^{-s}$ on the other. Then $u,v$ are algebraic over $F(x),F(y)$ respectively. If $r=s$, each side uses distinct shapes by the matching argument. In $Q(x,y)=P^{1-2r}=\widetilde Q(u,v)$ take the mixed derivative in $x,y$, extending derivations uniquely to finite algebraic extensions. This gives $B=\widetilde B u'(x)v'(y)$. Both derivatives are nonzero constants by the intersection argument. Thus $u,v$ are affine in $x,y$ respectively. Comparing linear terms forces both offsets to vanish by nondegeneracy of $\widetilde Q$, contradicting cross-class linear independence.}%
{设有两个三元组，指数为 $r,s$。一边记 $x=XP^{-r},y=YP^{-s}$，另一边记 $u=UP^{-r},v=VP^{-s}$，则 $u,v$ 分别代数于 $F(x),F(y)$。若 $r=s$，由匹配论证知每边两形状互异。将偏导唯一延拓到有限代数扩张，对 $Q(x,y)=P^{1-2r}=\widetilde Q(u,v)$ 关于 $x,y$ 求混合偏导，得 $B=\widetilde B u'(x)v'(y)$。由交域论证知两导数都是非零常数，故 $u,v$ 分别是 $x,y$ 的仿射函数。比较一次项，由 $\widetilde Q$ 非退化知两常数项均为零，与跨类线性无关性矛盾。}

\Bi{Now $r\ne s$. If $X=Y$ and $U=V$, then $x/y=P^{s-r}$ makes $x,y$ independent, and $u/x=v/y\in F$ by intersection, again impossible. Otherwise interchange classes to ensure $X\ne Y$. Put $a=1/2-r$, $b=1/2-s$, $t=Y/X$, $q(t)=Q(1,t)$. Then $P,t$ are independent since they recover $X,Y$ algebraically. Using positive roots,}%
{现设 $r\ne s$。若 $X=Y$ 且 $U=V$，则由 $x/y=P^{s-r}$ 知 $x,y$ 独立，交域论证给出 $u/x=v/y\in F$，仍矛盾。否则交换两类使 $X\ne Y$。令 $a=1/2-r$，$b=1/2-s$，$t=Y/X$，$q(t)=Q(1,t)$。因 $P,t$ 可代数恢复 $X,Y$，故二者独立。取正平方根，有}
\[
 x=P^a q(t)^{-1/2},\qquad y=P^b t q(t)^{-1/2},\qquad
 \ell=\frac{tq'(t)}{2q(t)},\qquad D=a(1-\ell)+b\ell .
\]
\Bi{Thus $x,t$ are independent. The logarithmic Jacobian of $(x,y)$ in $(P,t)$ has rows $(a,-\ell),(b,1-\ell)$ and determinant $D\ne0$ since $D(0)=a\ne0$ and $t$ is transcendental. Hence $x,y$ are independent. Write $\dd\log P=p_x\dd\log x+p_y\dd\log y$. Inversion gives}%
{于是 $x,t$ 独立。$(x,y)$ 关于 $(P,t)$ 的对数雅可比矩阵两行为 $(a,-\ell),(b,1-\ell)$，行列式 $D$ 非零，因为 $D(0)=a\ne0$ 且 $t$ 超越。故 $x,y$ 独立。写 $\dd\log P=p_x\dd\log x+p_y\dd\log y$，求逆得}
\[
 p_x=\frac{1-\ell}{D},\quad p_y=\frac{\ell}{D},\quad
 ap_x+bp_y=1,\quad H(t)=\frac{p_x}{p_y}=\frac{2A+Bt}{t(B+2Ct)} .
\]
\Bi{Likewise $ap_u+bp_v=1$, even if $U=V$ by $u/v=P^{a-b}$. Write $\dd\log u=\alpha\dd\log x$, $\dd\log v=\beta\dd\log y$. These factors are algebraic over $F(x),F(y)$ respectively and nonzero by transcendence. Neither equals one, since a constant $u/x$ or $v/y$ would contradict linear independence. Substituting $p_u=p_x/\alpha$, $p_v=p_y/\beta$ and differentiating with $y$ fixed gives}%
{同理 $ap_u+bp_v=1$，即使 $U=V$ 也由 $u/v=P^{a-b}$ 得到。写 $\dd\log u=\alpha\dd\log x$，$\dd\log v=\beta\dd\log y$。两系数分别代数于 $F(x),F(y)$，由超越性知均非零。二者也不为一，否则 $u/x$ 或 $v/y$ 为常数，与线性无关性矛盾。代入 $p_u=p_x/\alpha$，$p_v=p_y/\beta$，并固定 $y$ 求导，得}
\[
 H(t)=-\frac ba\frac{1/\beta-1}{1/\alpha-1},\qquad
 \frac{x\partial_x H}{H}=-\frac bD\frac{tH'(t)}{H(t)} .
\]
\Bi{The first formula makes the logarithmic derivative algebraic over $F(x)$, while the second puts it in $F(t)$. It must be constant. Yet $H$ has leading term a nonzero multiple of $1/t$ at both zero and infinity. There $D$ tends to $a,b$ respectively, giving distinct limits $b/a,1$. This contradiction proves the bound.}%
{由首式知该对数导数代数于 $F(x)$，由次式知它属于 $F(t)$，故必为常数。然而 $H$ 在零与无穷远处的首项均为 $1/t$ 的非零常数倍，$D$ 分别趋于 $a,b$，故两极限为 $b/a,1$，彼此不同。矛盾即证。}
\end{prf}

\Bi{The existence of exceptions does not follow from either bound. At $r=1/2$ each scaled CM value is interalgebraic with $K/\sqrt P$ for its class. Dependence for one such pair would imply dependence for every pair between the same two classes.}%
{这两个上界均未断言例外确实存在。当 $r=1/2$ 时，每个缩放后的复乘周长都与本类的 $K/\sqrt P$ 互相代数。此时若有一对相关，则这两个类之间的所有对都相关。}

\section{\Bi{Rational axis ratios and their squares}{有理轴比与有理平方轴比}}\label{el:rational}
\Bi{Write $K_t=K(\sqrt{1-t^2})$, $e_t=L_t/(4a_t)$ and $\theta_t=K(t)/K_t$. We count distinct shapes $0<t<1$. First allow $m=t^2\in\Q$. On the model $y^2=x(x+m)(x+1)$ all points of order two are rational. If $m=A/B$ in lowest terms, then}%
{记 $K_t=K(\sqrt{1-t^2})$，$e_t=L_t/(4a_t)$，$\theta_t=K(t)/K_t$。只计互异形状 $0<t<1$。先允许 $m=t^2\in\Q$。模型 $y^2=x(x+m)(x+1)$ 上的二阶点全有理。若 $m=A/B$ 为既约分数，则}
\[
 j=256\,\frac{(B^2-AB+A^2)^3}{A^2B^2(B-A)^2}.
\]
\Bi{For CM this is integral \cite{Bilu}. The parenthesis is coprime to $AB(B-A)$, so $A,B,B-A$ are pairwise coprime powers of two. This leaves just $m=1/2$, the square lattice. It is alone in its class among these shapes, since isogeny preserves CM.}%
{复乘时此数为整数~\cite{Bilu}。括号内的数与 $AB(B-A)$ 互素，故 $A,B,B-A$ 为两两互素的二的幂。仅余 $m=1/2$，对应正方形格。同源保持复乘性，故在这些形状中该类只有这一项。}

\begin{lem}\label{el:steps}
\Bi{For $t^2,s^2\in\Q$ and $\theta_s/\theta_t\in\Q$ greater than one, the quotient is $2$, $3$ or $4$. For $t,s\in\Q$ only $2$ is possible.}%
{若 $t^2,s^2\in\Q$ 且 $\theta_s/\theta_t$ 为大于一的有理数，则其值只可能为 $2,3,4$。若 $t,s\in\Q$，则只可能为 $2$。}
\end{lem}
\begin{prf}
\Bi{Count cyclic subgroups stable under Galois, including the trivial group. Kenku's bound is eight \cite{Kenku}. There are already four of order dividing two, which also excludes stable subgroups of prime order at least five by the additional bounds there. A stable group generated by $U$ of order $2^j$, $j\ge2$, has a distinct stable companion generated by $U+D$ for any point $D$ of order two outside it, since Galois acts on $U$ by odd multipliers. Order sixteen would therefore give at least $4+2\cdot3=10$ groups. Order four gives at least six and excludes every odd prime order by taking direct products. Order nine alone would give at least $4\cdot3=12$.}%
{计数所有在伽罗瓦作用下稳定的循环子群，包括平凡群。由文献~\cite{Kenku} 所录的界，总数至多为八。阶整除二的已有四个，同一文献中的附加界遂排除素数阶至少为五的稳定子群。若 $U$ 生成阶为 $2^j$ 的稳定群，$j\ge2$，取群外二阶点 $D$，则 $U+D$ 生成另一个稳定群，因为伽罗瓦作用将 $U$ 变成其奇数倍。因此若有十六阶稳定群，由四、八、十六阶三层至少得 $4+2\cdot3=10$ 个群。有四阶稳定群便至少有六个群，取直积即排除所有奇素数阶。若有九阶稳定群，至少得 $4\cdot3=12$ 个群。}

\Bi{The real circle through the identity has a unique subgroup of order four. Its generators $(t,\pm t(1+t))$ double to $(0,0)$ by the tangent rule, so stability is equivalent to $t\in\Q$. Write $\theta_s/\theta_t=p/q$ in lowest terms. With real periods normalized to one, multiplication by $p$ has lattice matrix $\operatorname{diag}(p,q)$ and cyclic kernel of order $pq$. The geometric Hom group has rank one in the non-CM case, hence Galois acts by signs. Both the kernel and inverse images of stable subgroups are stable.}%
{实单位连通分支的四阶子群唯一。由切线法则，其生成元 $(t,\pm t(1+t))$ 加倍得到 $(0,0)$，故此群稳定等价于 $t\in\Q$。令 $\theta_s/\theta_t=p/q$ 为既约分数。实周期归一为一后，乘以 $p$ 的格矩阵为 $\operatorname{diag}(p,q)$，核循环且阶为 $pq$。非复乘时几何同态群的秩为一，伽罗瓦作用仅差符号，故核与稳定子群的原像皆稳定。}

\Bi{For even $p$, pull back the target's real subgroup of order two. The grid orders $2p,q$ are coprime, giving a cyclic group with stable real subgroup of order four. For even $q$ reverse the map. Thus even $pq$ is a power of two, $q=1$, and $2p<16$. Odd $pq$ can only be three. If both ratios are rational, the source's real order-four subgroup excludes three, and pulling back the target's gives order $4p$, excluding $p=4$.}%
{若 $p$ 偶，拉回目标实方向二阶子群。两格方向的阶 $2p,q$ 互素，所得循环群的唯一四阶子群在实方向且稳定。若 $q$ 偶，改用反向同源。因此偶数 $pq$ 必为二的幂，$q=1$ 且 $2p<16$。奇数 $pq$ 只可能为三。若两轴比皆有理，源端的实方向四阶子群排除三，拉回目标的实方向四阶子群则得 $4p$ 阶群，排除 $p=4$。}
\end{prf}

\begin{thm}\label{el:ratclass}
\Bi{For distinct rational $t$, the perimeters together with $1,P$ are $F$-linearly independent. Every geometric isogeny class meeting these shapes contains either $\{t,h(t)\}$ alone or exactly}%
{若轴比互异且均有理，所有周长与 $1,P$ 在 $F$ 上线性无关。每个含有理轴比的几何同源类，其有理形状或仅为 $\{t,h(t)\}$，或恰为}
\[
 \{t,v,h(t),h(v)\},\qquad t=u^2,\quad v=T(t),\quad u\in\Q\cap(0,1).
\]
\Bi{For rational $t^2$, all $F$-linear relations are generated on disjoint triples $t,v,s=T(v)$ with $t,v$ as above, by}%
{若仅要求平方轴比有理，则全部 $F$ 系数线性关系由互不相交的三元组 $t,v,s=T(v)$ 上的下式生成，其中 $t,v$ 如上，}
\begin{equation}\label{el:rattriple}
 \frac{2}{1+t}e_t-(2+v)e_v+v(1+v)e_s=0 .
\end{equation}
\end{thm}
\begin{prf}
\Bi{The function $\theta_t$ increases strictly. Landen gives $\theta_{T(t)}=2\theta_t$, $\theta_{h(t)}=1/(2\theta_t)$ and, for $v=T(t)$,}%
{函数 $\theta_t$ 严格递增。由兰登变换，$\theta_{T(t)}=2\theta_t$，$\theta_{h(t)}=1/(2\theta_t)$，且当 $v=T(t)$ 时有}
\[
 K_t=\frac{2K_v}{1+t},\qquad \frac{2e_t}{1+t}=2e_v-v^2K_v .
\]
\Bi{By Lemma~\ref{el:steps} each direction contains at most two rational shapes. A pair must be $t,v$ with $\sqrt t=v(1+t)/2$ rational. The involution $h$ exchanges directions, giving the stated classes. Linear independence follows from the linear classification.}%
{由引理~\ref{el:steps}，每个方向至多有两个有理形状。若有一对，必为 $t,v$，且 $\sqrt t=v(1+t)/2$ 有理。对合 $h$ 交换两个方向，故得到所列各类。线性无关性随即由前面的线性分类得到。}

\Bi{For rational squares three shapes in a direction require $\theta$ in proportion $1:2:4$. The order-four subgroup obtained from the endpoints forces $t$ rational. Then $v^2$ and $s^2$ are rational, so $4/s^2-2=(1+v^2)/v$ forces $v$ rational. Conversely each such $u$ gives the triple, with $s$ irrational by the lemma. Eliminate $K_v$ in two successive Landen steps to obtain \eqref{el:rattriple}. The linear classification proves completeness. Since its three coefficients are nonzero rationals, the relation on actual perimeters scales to integers precisely when their semimajor axes have rational pairwise ratios.}%
{平方轴比有理时，同方向三个形状的 $\theta$ 必成 $1:2:4$。由两端得到的稳定四阶子群迫使 $t$ 有理。此时 $v^2,s^2$ 均有理，故 $4/s^2-2=(1+v^2)/v$ 迫使 $v$ 有理。反过来，每个这样的 $u$ 都给出三元组，且由引理知 $s$ 无理。连续两次兰登变换消去 $K_v$ 得式~\eqref{el:rattriple}。完备性来自线性分类。因三个系数都是非零有理数，换回实际周长后能化为整数系数当且仅当三条半长轴两两成有理比。}
\end{prf}

\say{The cubic step.}{三次变换。}
\Bi{For $m=t^2,n=s^2\in\Q$, the pairs with $\theta_s=3\theta_t$ are exactly those given by $r\in\Q\cap(0,1/2)$ as follows.}%
{设 $m=t^2,n=s^2\in\Q$。满足 $\theta_s=3\theta_t$ 的全部形状对恰由 $r\in\Q\cap(0,1/2)$ 如下给出。}
\[
 m=\frac{r^3(2-r)}{(1-r)^3(1+r)},\quad
 n=\frac{r(2-r)^3}{(1-r)(1+r)^3},\quad
 z_0=\frac{r^2}{1-r^2},\quad d=\frac{1+r}{1-r}.
\]
\begin{equation}\label{el:cubic}
 3K_s=dK_t,\qquad d e_s=e_t+\frac{2m}{3z_0}K_t .
\end{equation}
\Bi{Indeed the stable real kernel has two generators with common rational abscissa $z_0>0$. Equating the abscissas before and after doubling gives}%
{事实上，稳定的实方向三阶核的两个生成元共有同一有理横坐标 $z_0>0$。令加倍前后的横坐标相等，得}
\[
 3z_0^4+4(1+m)z_0^3+6mz_0^2-m^2=0 .
\]
\Bi{The discriminant in $m$ is $16z_0^3(1+z_0)^3$, so $r=\sqrt{z_0/(1+z_0)}$ is rational. The positive root gives the displayed $m$, with $1-m=(1-2r)/((1-r)^3(1+r))$. Conversely these formulas give a point of order three on the identity component.}%
{关于 $m$ 的判别式为 $16z_0^3(1+z_0)^3$，故 $r=\sqrt{z_0/(1+z_0)}$ 有理。正根即上式中的 $m$，且 $1-m=(1-2r)/((1-r)^3(1+r))$。反过来，这些式子给出实单位连通分支上的三阶点。}

\Bi{Write $x=x_t(z)$ with its pole at zero and $\dd z=\dd x/(2y)$. Put $w=2K_t/3$ and $g(x)=x(x+m)(x+1)$. On the lattice generated by $w,2\ii K(t)$ the function}%
{写 $x=x_t(z)$，取极点为原点，$\dd z=\dd x/(2y)$。置 $w=2K_t/3$，$g(x)=x(x+m)(x+1)$。在由 $w,2\ii K(t)$ 生成的格上，函数}
\[
 V(z)=x(z)+x(z+w)+x(z-w)-2z_0
\]
\Bi{differs from $\wp$ by a constant, having only one double pole with principal part $z^{-2}$. At the three nonzero half-periods the chord rule gives values $B(e)=3e+2g'(e)/(z_0-e)-2z_0$ for $e=0,-m,-1$. Substitution gives}%
{仅有一个主部为 $z^{-2}$ 的二阶极点，故与 $\wp$ 相差常数。由弦线法则，三个非零半周期处的值为 $B(e)=3e+2g'(e)/(z_0-e)-2z_0$，其中 $e=0,-m,-1$。代入得}
\[
 B(0)-B(-1)=d^2,\quad B(0)-B(-m)=d^2n,\quad
 1-n=\frac{(1-2r)^3}{(1-r)(1+r)^3}.
\]
\Bi{Thus scaling the lattice by $d$ gives $x_s(d\cdot z)=(V(z)-B(0))/d^2$ by the normalized roots. The lattice of $x_s$ has basis $d\cdot w,2\ii d K(t)$, proving the assertion on $\theta$ and $K$. Integrate over a translated real period of the original lattice avoiding poles. Since $\int x_t\dd z=-2e_t$ and $B(0)+2z_0=2m/z_0$, the three target periods give $-6de_s=-6e_t-4mK_t/z_0$, proving \eqref{el:cubic}.}%
{故将格放大 $d$ 倍后，由归一化三根得 $x_s(d\cdot z)=(V(z)-B(0))/d^2$。函数 $x_s$ 的周期格以 $d\cdot w,2\ii d K(t)$ 为基，从而得到关于 $\theta,K$ 的结论。沿原格中平移避开极点的一条实周期积分。因 $\int x_t\dd z=-2e_t$ 且 $B(0)+2z_0=2m/z_0$，目标格上的三个周期给出 $-6de_s=-6e_t-4mK_t/z_0$，即式~\eqref{el:cubic}。}

\say{Why eight suffice and are necessary under H.}{假设 H 下为何最少需要八个。}
\Bi{Among $n$ distinct rational shapes let $f$ count complete four-element classes. Each such class fills both directions, and every incomplete class loses no rank. Under H the preceding rank formulas give transcendence degrees $1+n-f$ with $P$ and $n-\max(0,f-1)$ for perimeters alone. Dependence among perimeters therefore needs two complete classes. The two disjoint instances of \eqref{el:quad} attain eight by eliminating $P$, unconditionally.}%
{在 $n$ 个互异有理形状中，设有 $f$ 个完整四元类。每个完整类在两个方向都取满，缺项的类均不损失秩。在假设 H 下，前述秩公式给出加入 $P$ 时的超越次数为 $1+n-f$，只计周长时为 $n-\max(0,f-1)$。故纯周长代数相关至少需要两个完整类。将式~\eqref{el:quad} 的两组不相交实例消去 $P$，无条件地得到八个周长的关系。}

\begin{cor}\label{el:distinct}
\Bi{The rational four-element classes have a nonredundant parameter $u\in\Q$ with $0<u<\sqrt2-1$. In particular the quartets of \eqref{el:quad} with $p=3,4,\ldots$ and $q=1$ are pairwise disjoint in shape.}%
{有理轴比四元类可由 $0<u<\sqrt2-1$ 的有理数 $u$ 无重复地参数化。特别地，式~\eqref{el:quad} 取 $p=3,4,\ldots$ 及 $q=1$ 时，所得各组形状两两不交。}
\end{cor}
\begin{prf}
\Bi{A rational member is a rational square precisely when its next $T$-step is rational. In each direction the smaller member has this property and the larger cannot, by Lemma~\ref{el:steps}. The two squares are $u^2$ and $h(T(u^2))=h(u)^2$. Therefore the only ambiguity is $u\leftrightarrow h(u)$. This decreasing involution fixes $\sqrt2-1$, which is irrational. The claim follows with $u=1/p$.}%
{有理轴比为有理数平方，当且仅当下一步 $T$ 仍为有理数。每个方向中较小的成员有此性质，较大者由引理~\ref{el:steps} 知不可能有。两个平方为 $u^2$ 和 $h(T(u^2))=h(u)^2$。故参数的唯一歧义是 $u\leftrightarrow h(u)$。此递减对合的不动点 $\sqrt2-1$ 为无理数。取 $u=1/p$ 即得末句。}
\end{prf}

\Bi{For any $f\ge2$ of these quartets we obtain $f-1$ independent quadratic equations in $4f$ lengths by equating the normalized forms to the first one. Their gradients are independent at the measured point. Indeed the derivative in the radial direction of quartet $j>1$ is $2\pi$ for equation $j$ and zero for the others by homogeneity. Under H the equations generate the entire perimeter ideal.}%
{任选其中 $f\ge2$ 组，将各二次式除以右端 $\pi$ 的系数后与第一组相等，得到 $4f$ 个周长的 $f-1$ 条二次方程。在实际测量点各方程的梯度线性无关。事实上，仅将第 $j>1$ 组周长同比放大，对放大因子在一处求导，由齐次性得第 $j$ 条方程的导数为 $2\pi$，其他均为零。在 H 下这些方程生成全部纯周长关系理想。}

\section{\Bi{Polynomial images of the circle}{圆的多项式像}}\label{el:oval}
\Bi{For an integer $d\ge2$ and real $c\in F$ with $0<c<\sin(P/d)$, let $L_d,S_d$ be the length and enclosed area of}%
{取整数 $d\ge2$ 及实数 $c\in F$，满足 $0<c<\sin(P/d)$。记下列曲线的周长和面积为 $L_d,S_d$。}
\[
 z=f_d(w)=\frac{(1+cw)^d-1}{dc}=\sum_{j=1}^d b_jw^j,
 \qquad w=\ee^{\ii\theta},\quad 0\le\theta\le2P.
\]
\begin{prop}
\Bi{The image is a smooth simple closed branch of a rational plane curve of degree $2d$. For odd $d$ both measurements belong to $P F$. For fixed $c$, any two distinct admissible even indices give algebraically independent ratios $L_d/S_d$ over $F$. Hence at most one such index can give algebraically dependent measurements.}%
{该像是次数为 $2d$ 的有理平面曲线的一条光滑简单闭分支。若 $d$ 为奇数，两项测量值都属于 $P F$。固定 $c$ 后，任意两个不同的允许偶数指标所对应的 $L_d/S_d$ 在 $F$ 上代数无关。因此至多一个这样的指标会使周长与面积代数相关。}
\end{prop}
\begin{prf}
\Bi{In the complexified coordinates $(z,\bar z)$ use $(f_d(w),f_d(1/w))$. Clearing $w^d$ and homogenizing gives a map from $\PP^1$ of degree $2d$ in homogeneous coordinates without base points. A second preimage $s$ of a point with $\abs{w}=1$ would give $1+cs=\zeta(1+cw)$ for a nontrivial $d$th root of unity, and likewise for the reciprocals. Thus both $\abs{s}$ and $\abs{1/s}$ exceed or equal $2\sin(P/d)/c-1>1$. Each such fiber is therefore a singleton, and $f_d'(w)\ne0$. Properness excludes further local branches. Infinitely many singleton fibers imply generic degree one in characteristic zero, proving the degree assertion. Singularities elsewhere are allowed.}%
{在复化坐标 $(z,\bar z)$ 中取 $(f_d(w),f_d(1/w))$。乘以 $w^d$ 后齐次化，得从 $\PP^1$ 出发、由 $2d$ 次齐次式给出的无基点映射。若 $\abs{w}=1$ 处还有原像 $s$，则 $1+cs=\zeta(1+cw)$，其中 $\zeta$ 为非平凡的 $d$ 次单位根，对倒数也有同类等式。于是 $\abs{s}$ 和 $\abs{1/s}$ 均不小于 $2\sin(P/d)/c-1>1$，矛盾。因此这些纤维都是单点，且 $f_d'(w)\ne0$。映射的固有性排除了其他局部分支。特征零下，无穷多个单点纤维说明泛次数为一，从而得到像的次数。曲线在别处可以有奇点。}

\Bi{Integrating $\operatorname{Im}(\bar z z')/2$ and taking the constant term of the speed $\abs{1+cw}^{d-1}$ for odd $d$ gives}%
{积分 $\operatorname{Im}(\bar z z')/2$，并在奇数情形取速度 $\abs{1+cw}^{d-1}$ 的常数项，得}
\[
 S_d=P\sum_{j=1}^d j b_j^2,\qquad
 L_{2m+1}=2P\sum_{j=0}^m\binom mj^2c^{2j}.
\]
\Bi{For $c<1/d$ the tangent turns once, with angular derivative $1+(d-1)\operatorname{Re}(cw/(1+cw))\ge1-(d-1)c/(1-c)>0$. Thus $d=3,c=1/4$ gives a strictly convex noncircular sextic with $L_3=17P/8$, $S_3=865P/768$ and $865L_3=1632S_3$.}%
{当 $c<1/d$ 时，切向转过一周，切向角导数为 $1+(d-1)\operatorname{Re}(cw/(1+cw))\ge1-(d-1)c/(1-c)>0$。故 $d=3,c=1/4$ 给出一条严格凸的非圆六次曲线分支，满足 $L_3=17P/8$，$S_3=865P/768$，即 $865L_3=1632S_3$。}

\Bi{For $d=2m$ the speed uses the cover $Y^2=w(w+c)(1+cw)$ of genus one, branched at $0,-c,-1/c,\infty$. On the lift $Y/w=\abs{1+cw}$ the length differential is $Y^{2m-1}\dd w/(\ii w^{2m})$. Set $k=2\sqrt c/(1+c)$. The half-angle formula gives}%
{当 $d=2m$ 时，速度涉及亏格一的二重覆盖 $Y^2=w(w+c)(1+cw)$，分支点为 $0,-c,-1/c,\infty$。在满足 $Y/w=\abs{1+cw}$ 的提升上，弧长微分为 $Y^{2m-1}\dd w/(\ii w^{2m})$。令 $k=2\sqrt c/(1+c)$。由半角公式得}
\[
 J_m=\int_0^{P/2}(1-k^2\sin^2 x)^{m-1/2}\dd x,\qquad
 L_{2m}=4(1+c)^{2m-1}J_m,\qquad J_0=K,\quad J_1=E.
\]
\Bi{With $a=1-k^2/2$, $b=k^2/2$, integrate the derivative of $\sin t\,(a+b\cos t)^{m-1/2}$ from $0$ to $P$. Substituting $t=2x$ and $a^2-b^2=(k')^2$ gives}%
{令 $a=1-k^2/2$，$b=k^2/2$，在 $[0,P]$ 上积分 $\sin t\,(a+b\cos t)^{m-1/2}$ 的导数。代入 $t=2x$ 和 $a^2-b^2=(k')^2$，得}
\[
 (2m+1)J_{m+1}=4maJ_m-(2m-1)(k')^2J_{m-1},\qquad m\ge1.
\]
\Bi{Write $J_m=A_mE+B_mK$ by this recurrence. Then $W_m=A_{m+1}J_m-A_mJ_{m+1}$ satisfies $W_0=K$ and $W_m=(2m-1)(k')^2W_{m-1}/(2m+1)>0$. Hence $A_m/J_m$ increases strictly from zero, so any two coefficient rows are independent. The ratios are therefore an invertible $F$-linear change of $E/P,K/P$, which are algebraically independent. Two exceptional lengths would both be algebraic over $F(P)$, a contradiction.}%
{按此递推写 $J_m=A_mE+B_mK$。令 $W_m=A_{m+1}J_m-A_mJ_{m+1}$，则 $W_0=K$，且 $W_m=(2m-1)(k')^2W_{m-1}/(2m+1)>0$。故 $A_m/J_m$ 从零严格递增，任两行系数均线性无关。相应两个比值由代数无关的 $E/P,K/P$ 经可逆的 $F$ 线性变换得到。若有两个例外，其周长都在 $F(P)$ 上代数，矛盾。}
\end{prf}

\Bi{In the CM case $E=\alpha K+\beta P/K$ gives an equation of degree at most two for $K$ over $F(P,J_m)$ with nonzero constant term $A_m\beta P$ for $m\ge1$. Independence of $K,P$ excludes every exception. In the non-CM case H gives the same conclusion by independence of $K,E,P$. With at least two even indices the measurements recover $K,E,P$, giving transcendence degree two in the CM case and three under H otherwise.}%
{复乘时，由 $E=\alpha K+\beta P/K$ 得到 $K$ 在 $F(P,J_m)$ 上次数至多为二的方程，$m\ge1$ 时常数项 $A_m\beta P$ 非零。由 $K,P$ 独立可排除所有例外。非复乘时，假设 H 给出 $K,E,P$ 独立，结论相同。至少有两个偶数指标时，测量值可恢复 $K,E,P$，故超越次数在复乘时为二，在非复乘且假设 H 成立时为三。}

\section{\Bi{Verification and scope}{验证范围}}
\Bi{The Lean proof of Theorem~\ref{el:family} starts with the integrals of speed around full turns. It includes \eqref{el:landen}, Lemma~\ref{el:legendre}, the two-family elimination and the eight explicit perimeters. Area is the oriented area integral. The noncircular transcendence implications take period data and independence as explicit arguments. The project does not formalize the uniformization comparison, the classical transcendence theorems, Kenku's bound, H or the full ideal classification. The exact interval tests use the constant Fourier coefficient of the speed to check six quartets independently. No proof depends on these tests.}%
{定理~\ref{el:family} 的 Lean 证明从整圈速度积分出发，包含式~\eqref{el:landen}、引理~\ref{el:legendre}、两族消元及八个具体周长。面积取有向面积积分。非圆的超越性推论显式输入周期数据与独立性。项目未形式化一致化比较、经典超越性定理、有理循环子群界、假设 H 或完整理想分类。另用速度的傅里叶常数项对六组参数作精确区间检查，证明不依赖这些检验。}

\Disclosure
\begin{sources}
\bibitem{Bilu} Y. Bilu, F. Luca and A. Pizarro-Madariaga.
Rational products of singular moduli. \RefArxiv{1410.1806}.
\bibitem{Ch} G. V. Chudnovsky.
\href{https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1978.1/ICM1978.1.ocr.pdf}{Algebraic independence of values of exponential and elliptic functions}.
\emph{Proceedings of the ICM, Helsinki 1978}, vol.~1, 339--350.
\bibitem{Kenku} G. Chiloyan and Á. Lozano-Robledo.
A classification of isogeny-torsion graphs of $\Q$-isogeny classes of elliptic curves.
Definition 4.2 and Theorem 4.3. \RefArxiv{2001.05616}.
\bibitem{HW} A. Huber and G. Wüstholz.
Transcendence and linear relations of $1$-periods. \RefArxiv{1805.10104}.
\bibitem{Milne} J. S. Milne.
\href{https://www.jmilne.org/math/articles/tcav2.pdf}{The Tate and standard conjectures for certain abelian varieties}.
\bibitem{DLMF} NIST. \href{https://dlmf.nist.gov/}{Digital Library of Mathematical Functions}.
Sections 19.7, 19.8 and 23.2.
\bibitem{Orbit} OpenAI.
\href{https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf}{Monodromy and algebraic relations among periods}.
Preprint, 11 December 2026 edition.
\bibitem{Wald} M. Waldschmidt.
\href{https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SurveyTrdceEllipt2006.pdf}{Elliptic functions and transcendence}.
Theorems 29, 30 and 46.
\end{sources}
\end{document}
