\def\VersionDate{2026-12-26}
\def\PaperName{\Bi{Nonlinear images and slices of planar digit measures}{平面数字测度的非线性像与切片}}
\def\FieldName{\Bi{GEOMETRIC MEASURE THEORY}{几何测度论}}
\def\DisplayTitle{\Bi{Nonlinear images and slices of\\planar digit measures}{平面数字测度的非线性像与切片}}
\def\ShortName{\Bi{Nonlinear images and slices of planar digit measures}{平面数字测度的非线性像与切片}}
\newcommand{\bd}{\mathcal D}
\newcommand{\Ent}{\mathrm H}
\newcommand{\pt}{\operatorname{proj}}
\newcommand{\area}{\mathcal L^2}
\newcommand{\dir}{\operatorname{dir}}
\newcommand{\pts}{\mathbf p}
\newcommand{\pn}{\mathbb P^1}
\newcommand{\fibre}{\mathcal F}
\newcommand{\prj}{\pi_a}
\newcommand{\ac}{\ll}
\begin{document}
\Front{\Bi{Let a planar Bernoulli digit measure have dimension greater than one. We prove absolute continuity for every radial projection and every pinned distance measure, including pins on the support. For a scalar map with a locally Hölder continuous derivative, it suffices that the gradient be nonzero almost everywhere and its direction distribution charge no set of Hausdorff dimension zero. Almost every conditional measure on a fibre is exact dimensional of dimension one less than the original measure. Uniform digits give the corresponding dimension for the whole fibre. Two examples show how much regularity can fail for the angular density, settling the four planar questions in Han Yu's Conjecture 1.3.}%
{设平面伯努利数字测度的维数大于一。我们证明，对每个固定中心，径向投影测度和距离测度都绝对连续，中心可以位于支集内。对导数局部满足正阶 Hölder 条件的实值映射，只需梯度几乎处处非零，且梯度方向的分布不给任何豪斯多夫零维集正质量。几乎每条纤维上的条件测度都是恰维的，其维数等于原测度维数减一。数字等权时，整个纤维也具有这一维数。两个例子说明角度密度可能缺乏哪些正则性，由此回答 Han Yu 猜想 1.3 的四个平面问题。}}%
{\Bi{self-similar measure, radial projection, absolute continuity, dimension of slices}%
{自相似测度，径向投影，绝对连续性，切片维数}}

\section{\Bi{Every centre in the plane}{平面中的任意中心}}\label{s:intro}
\Bi{A line projection can collapse an arithmetic Cantor product even when the sum of the dimensions exceeds one. For instance, a rational slope may preserve large Fourier coefficients. In a radial projection the slope varies, but the centre can be prescribed. Does this variation force absolute continuity? Our result for digit measures is affirmative. The mechanism is a summable comparison of two successive smoothings, made on entire cylinders selected by a set of good points.}%
{算术型康托集的乘积即使两维数之和超过一，在线性投影下仍可能产生奇异测度。例如有理斜率可能保留很大的傅里叶系数。径向投影的斜率随位置而变，中心却可以预先固定。这样的变化是否足以保证绝对连续？对数字测度，我们给出肯定答案。证明的关键是选出与好点集相交的整柱，在其上比较相邻两级平滑，并使误差可求和。}

\Bi{For an integer $b\ge2$, a nonempty alphabet $A\subset\{0,\ldots,b-1\}^{d}$ and positive probabilities $\pts=(p_a)_{a\in A}$, let}%
{给定整数 $b\ge2$、非空字母表 $A\subset\{0,\ldots,b-1\}^{d}$ 和正概率向量 $\pts=(p_a)_{a\in A}$，记}
\[
 \lambda(b,A,\pts)=\operatorname{Law}\left(\sum_{j=1}^{\infty}b^{-j}a_j\right),
 \qquad s(b,\pts)=\frac{-\sum_{a\in A}p_a\log p_a}{\log b}.
\]
\Bi{The $a_j$ are independent with this common law. Omit any zero-weight digits. We treat the following two types of planar measure $\mu$, with support $K$.}%
{各位 $a_j$ 独立同分布，分布律为 $\pts$。零权数字预先删去。本文研究如下两类平面测度 $\mu$，记支集为 $K$。}
\begin{equation}\label{eq:model}
\begin{array}{c|l|l}
 & \mu & s\\ \hline
 {\rm I} &\lambda(b,A,\pts),\quad d=2 & s(b,\pts)\\
 {\rm II}&\lambda(b,A,\pts)\times\lambda(c,B,\mathbf q),\quad d=1
 &s(b,\pts)+s(c,\mathbf q).
\end{array}
\end{equation}
\Bi{In I the two entries of a digit may be dependent. In II there is no relation required between the bases. Throughout the paper $s>1$. For an observer $o$ write $\pi_o$ for the direction map and $d_o$ for distance, both off $o$.}%
{第一类中，同一位数字的两个坐标可以相关。第二类中的底数关系不限。全文假定 $s>1$。给定观察点 $o$，在点 $o$ 之外定义方向映射和距离映射}
\[
 \pi_o(z)=\frac{z-o}{|z-o|}\in S^1,\qquad d_o(z)=|z-o|.
\]

\begin{thm}\label{t:rad}
\Bi{For every $o\in\R^2$, $(\pi_o)_*\mu\ac\arc|_{S^1}$ and $(d_o)_*\mu\ac\Leb^1$. The point $o$ itself has zero mass. For either map the conditional measures are exact dimensional of dimension $s-1$ for almost every value with respect to the image measure. For these values the ray or circle cuts the typical set $K_*$ defined below in Hausdorff dimension $s-1$. In the uniform case $K_*=K$.}%
{对每个 $o\in\R^2$，都有 $(\pi_o)_*\mu\ac\arc|_{S^1}$ 及 $(d_o)_*\mu\ac\Leb^1$。点 $o$ 本身质量为零。两个映射都满足以下性质。对像测度几乎处处的值，相应条件测度恰维，维数为 $s-1$，相应射线或圆与下文定义的典型集 $K_*$ 相交所得的豪斯多夫维数也为 $s-1$。数字等权时 $K_*=K$。}
\end{thm}

\Bi{Here and below an exact dimensional measure of dimension $d$ has $\log \nu(B(z,r))/\log r\to d$ as $r\downarrow0$ for $\nu$-almost every $z$. Conditional measures mean probability disintegrations. In digit space $(\Omega,\PP)$ with coding $Z$, let $C_n(\omega)$ fix the first $n$ digits and, in II, the first $\lfloor n\log_c b\rfloor$ digits of the second coordinate. Write $h_n=b^{-n}$ and set}%
{下文称测度 $\nu$ 恰维且维数为 $d$，是指对 $\nu$ 几乎处处的 $z$，当 $r\downarrow0$ 时有 $\log \nu(B(z,r))/\log r\to d$。条件测度取概率析取。在编码映射为 $Z$ 的数字空间 $(\Omega,\PP)$ 中，$C_n(\omega)$ 固定前 $n$ 位，第二类还固定第二坐标的前 $\lfloor n\log_c b\rfloor$ 位。记 $h_n=b^{-n}$，令}
\begin{equation}\label{eq:typ}
 \Omega_*=\left\{\omega:\lim_{n\to\infty}
 \frac{\log\PP(C_n(\omega))}{\log h_n}=s\right\},
 \qquad K_*=Z(\Omega_*).
\end{equation}
\Bi{The strong law gives $\PP(\Omega_*)=1$. The image is analytic, so it is measurable for the completion of any finite Borel measure. This convention allows a point with two expansions to have one typical expansion.}%
{强大数律给出 $\PP(\Omega_*)=1$。其像为解析集，对任一有限博雷尔测度的完备化都可测。有多种展开的点只需一种典型展开即可入集。}

\begin{thm}\label{t:general}
\Bi{Let $U\subset\R^2$ be open, $f:U\to\R$ locally $C^{1,\alpha}$, $0<\alpha\le1$, and $\mu_U=\mu|_U$. Assume $\nabla f\ne0$ almost everywhere for $\mu_U$. Suppose the distribution of the unoriented line $[\nabla f]$ gives zero mass to each Borel subset of the projective line of Hausdorff dimension zero. Then}%
{设 $U\subset\R^2$ 为开集，$f:U\to\R$ 局部属于 $C^{1,\alpha}$，$0<\alpha\le1$，写 $\mu_U=\mu|_U$。假设对 $\mu_U$ 几乎处处都有 $\nabla f\ne0$，且无向直线 $[\nabla f]$ 的分布不给射影直线上任何豪斯多夫零维博雷尔集正质量。则}
\begin{equation}\label{eq:slice}
 \nu=f_*\mu_U\ac\Leb^1,\qquad
 \dH(K_*\cap U\cap f^{-1}(y))=s-1\quad(\nu\text{-a.e. }y).
\end{equation}
\Bi{Moreover, in $\mu_U=\int\mu_y\dd\nu(y)$ over $f$, the measure $\mu_y$ is exact dimensional of dimension $s-1$ for $\nu$-almost every $y$.}%
{进一步，在沿 $f$ 的析取 $\mu_U=\int\mu_y\dd\nu(y)$ 中，对 $\nu$ 几乎处处的 $y$，测度 $\mu_y$ 恰维且维数为 $s-1$。}
\end{thm}

\Bi{Atomic directions, even a single direction of positive mass, are excluded. The dimension-zero condition imposes no specified power bound on the direction law. All exceptional sets of image values may depend on the map. We do not assert that the image measure is equivalent to length on its support.}%
{方向分布不能有原子，哪怕只有一个正质量方向也不允许。零维集条件没有对方向律指定统一的幂次界。像空间中的例外集可以随映射而变。我们不声称像测度在其支集上与长度测度等价。}

\subsection{\Bi{Questions of Yu}{Yu 的问题}}
\Bi{Conjecture 1.3 in \cite{Yu23} asks about external observers and missing-digit laws, including products, of lower Hausdorff dimension greater than the ambient dimension minus one. In the plane the two types in \eqref{eq:model} cover the uniform interpretation and also the independent fixed probability vectors in the digit construction of \cite[\S3.2]{Yu23}. The four questions have the following answers.}%
{\cite{Yu23} 的猜想 1.3 考察外部观察点和缺位数字测度及其乘积，要求下豪斯多夫维数超过环境维数减一。平面中的两种模型 \eqref{eq:model} 包括等权情形，也包括 \cite[\S3.2]{Yu23} 数字构造中的固定独立概率向量。四个问题的答案如下。}

\say{Absolute continuity.}{绝对连续性。}
\Bi{Yes, by Theorem~\ref{t:rad}. Positive length follows, also for a centre on the support. This gives the planar positive-length assertion in \cite[Conjecture 4.2]{YuET}. The interior question there is separate. See Miwa \cite{Miwa} for obstructions to interior.}%
{成立，见定理~\ref{t:rad}。由此推出方向像有正长度，中心在支集上也成立。因此 \cite[Conj.\ 4.2]{YuET} 的正长度部分在平面成立。关于内点的另一部分须另行讨论，可参见 Miwa \cite{Miwa} 给出的障碍。}

\say{A square-integrable density.}{平方可积密度。}
\Bi{No. The uniform base-nine product in Proposition~\ref{p:lp} fails at an external centre.}%
{一般不成立。命题~\ref{p:lp} 给出九进制等权乘积和一个外部中心。}

\say{A density in every finite $L^p$, $p>1$.}{对每个有限 $p>1$ 都有 $L^p$ 密度。}
\Bi{No. In fact for each fixed $p>1$ there is an example failing at that $p$. The example may depend on $p$.}%
{一般不成立。事实上对每个预先指定的 $p>1$，都能构造在该指数处失效的例子。例子允许随 $p$ 而变。}

\say{An upper semicontinuous density.}{上半连续密度。}
\Bi{No, even if infinite values are permitted. In Theorem~\ref{t:usc} one fixed Cantor product has a dense $G_\delta$ set of observers in an open square for which no such version exists.}%
{即使容许无穷值，一般仍不成立。定理~\ref{t:usc} 对固定的一个康托乘积，在一个开正方形内给出稠密的 $G_\delta$ 观察点集，其中每个观察点都不存在这种版本。}

\subsection{\Bi{Inputs and related results}{已知结果与本文用到的定理}}
\Bi{The linear theory supplies two different ingredients. Shmerkin and Solomyak \cite[Theorems B and D]{SS} prove absolute continuity for families of projections and convolutions outside zero-dimensional exceptional sets under their separation hypotheses. We use their sparse-digit strategy. Our dimension inputs are Shmerkin's theorems \cite[Theorems 6.2 and 7.2]{Sh}. These apply with exponential separation of finite words even when the underlying sets touch. A qualitative assertion of absolute continuity at each good slope would leave open the rate needed here for a sequence of slopes.}%
{线性理论提供了两类工具。Shmerkin 与 Solomyak \cite[Thms.~B, D]{SS} 在相应分离条件下证明若干投影和卷积族在零维例外集之外绝对连续。本文沿用抽取稀疏数位的策略。维数方面采用 Shmerkin 的定理 \cite[Thms.~6.2, 7.2]{Sh}，只需有限词满足指数分离，允许基本集相接。在每个好斜率上分别知道绝对连续，仍不足以给出这里所需的、针对一列斜率的收敛速度。}

\Bi{Yu \cite[Theorem 2.1]{Yu23} proves absolute continuity for an external centre assuming Fourier $\ell^1$ dimension greater than $n-1$ and full image dimension in ambient dimension $n$. For integer $p>1$, Fourier $\ell^1$ dimension greater than $n-1/p$ suffices there for an $L^p$ density without the full image hypothesis. Our negative examples concern the Hausdorff dimension hypothesis alone. For a product of self-similar sets of dimensions $a,b$, Banaji and Yu \cite[Theorem 4.12]{BY} give a positive-length result at every centre under $ab+\max(3a/2+b,a+3b/2)>5/2$. Their systems are more general. Within digit systems we need only $a+b>1$ in the uniform case. For example $a=b=\log 2/\log 3$ distinguishes the two thresholds.}%
{Yu \cite[Thm.~2.1]{Yu23} 在环境维数 $n$ 下，对外部中心用傅里叶 $\ell^1$ 维数大于 $n-1$ 和像维数达到满维推出绝对连续性。对整数 $p>1$，该文以傅里叶 $\ell^1$ 维数大于 $n-1/p$ 推出 $L^p$ 密度，无需满像维数条件。本文的反例只针对单独的豪斯多夫维数条件。对维数为 $a,b$ 的两个自相似集的乘积，Banaji 与 Yu \cite[Thm.~4.12]{BY} 在 $ab+\max(3a/2+b,a+3b/2)>5/2$ 下证明每个中心的方向像都有正长度。他们的系统更一般。在等权数字系统内，本文只需 $a+b>1$。例如取 $a=b=\log 2/\log 3$ 即可区分两个阈值。}

\Bi{Other approaches to prescribed projections include the mixing and scale-covariance criteria of Algom, Rodriguez Hertz and Wang \cite{ARW1,ARW2} and the rotation and Diophantine hypotheses of Jin and Sahlsten \cite{JS1,JS2}. See in particular the general criterion in \cite[Theorem 1.4]{ARW2} and the discussion of homogeneous systems following \cite[Theorem 1.3]{JS2}. The systems in \eqref{eq:model} have no rotations. Our argument uses no quantitative Diophantine estimate on the ratio of the logarithms of the two bases. We exploit the exact product structure of the tails and require exceptional directions to have zero Hausdorff dimension.}%
{对指定方向的投影，另有 Algom、Rodriguez Hertz 与 Wang 的混合和尺度协变判据 \cite{ARW1,ARW2}，以及 Jin 与 Sahlsten 的旋转和丢番图条件 \cite{JS1,JS2}。尤可参看 \cite[Thm.~1.4]{ARW2} 的一般判据和 \cite[Thm.~1.3]{JS2} 后面对齐次系统的讨论。模型 \eqref{eq:model} 没有旋转。证明不调用两个底数的对数比的任何定量丢番图估计。我们利用尾项的精确乘积结构，证明所需例外方向集为豪斯多夫零维。}

\Bi{For exact dimensional conditional measures a particularly relevant precedent is Rapaport \cite{Rap}, who obtains this property in every linear direction for strongly separated homogeneous systems with dense rotations outside an exceptional set of complex contraction parameters. Cylinder mass estimates and Borel--Cantelli for slices also appear in \cite[\S\S7.2--7.3]{JS1} and \cite[Theorem 1.7 and (5.9)]{JS2}. In our nonlinear result the grid rectangles may touch. We use only one-sided bounds on the increases of smoothed cylinder densities. They give the lower pointwise dimension after disintegration. A count of cylinders with small conditional probability gives the upper pointwise dimension.}%
{关于条件测度的恰维性，Rapaport \cite{Rap} 对强分离且旋转稠密的齐次系统，在除去一组例外的复收缩参数后，对每个线性投影方向都得到了这一性质。\cite[\S\S7.2--7.3]{JS1} 和 \cite[Thm.~1.7, (5.9)]{JS2} 也在切片上采用柱质量估计和博雷尔–康泰利引理。本文的非线性情形允许网格矩形相接。我们只需单向控制平滑柱密度的增长。析取后由此得到逐点维数下界，再通过计数条件概率过小的柱得到逐点维数上界。}

\section{\Bi{Cylinders and a uniform estimate for the dense digits}{整柱与保留数位的一致估计}}
\subsection{\Bi{Geometry and entropy}{几何与熵}}
\Bi{A level-$n$ cylinder $C$ is mapped into a grid rectangle with side lengths $h_n$ and $h_n u_n$. Its normalized conditional law is}%
{每个第 $n$ 级柱 $C$ 都映入边长为 $h_n$ 和 $h_n u_n$ 的网格矩形。归一化条件分布为}
\begin{equation}\label{eq:tail}
 z_C+h_n(X,u_nY),\qquad (X,Y)\sim\mu,\qquad
 u_n=
 \begin{cases}1&{\rm I},\\ b^n c^{-\lfloor n\log_c b\rfloor}&{\rm II}.\end{cases}
\end{equation}
\Bi{Here $z_C$ is the prefix sum, so $1\le u_n<c$ in II. Distinct fixed-length prefixes give distinct rectangles. Each ball of radius $h_n$ meets a bounded number, including contacts at endpoints. For $\zeta>0$ and $N\ge1$ use the compact sets}%
{其中 $z_C$ 是前缀和，第二类中 $1\le u_n<c$。不同定长前缀对应不同矩形。半径 $h_n$ 的球只遇有界个矩形，接触端点也计入。给定 $\zeta>0$ 和 $N\ge1$，考虑紧集}
\begin{equation}\label{eq:mass}
 T_{\zeta,N}=\{\omega:h_n^{s+\zeta}\le\PP(C_n(\omega))\le h_n^{s-\zeta}
                      \text{ for all }n\ge N\}.
\end{equation}
\Bi{Their union over $N$ contains $\Omega_*$. The restricted coding measure has ball masses $O_{\zeta,N}(r^{s-\zeta})$, by the rectangle count and the bounded ratio of successive scales. By differentiation of finite measures in Euclidean balls, the same estimate with point-dependent constants holds for $\mu$ at almost every point of each restriction. Indeed the ratio of restricted to total ball mass tends to a positive number at almost every point for the restriction. Conversely $B(Z\omega,Dh_n)$ contains the cylinder image for a uniform $D$. Its mass is at least $h_n^{s+\zeta}$ on $T_{\zeta,N}$ when $n\ge N$. Letting $\zeta$ decrease to zero proves that $\mu$ is exact dimensional of dimension $s$. Equivalently for the lower Hausdorff dimension, the ball bounds give the lower estimate on any positive-mass set, while at most $h_n^{-s-\zeta}$ cylinders meet $T_{\zeta,N}$.}%
{对 $N$ 取并即包含 $\Omega_*$。据矩形计数及相邻尺度比有界，限制后的编码像测度给半径 $r$ 的球以 $O_{\zeta,N}(r^{s-\zeta})$ 的质量。用欧氏球上的有限测度微分定理，对每个限制测度几乎处处的点，原测度 $\mu$ 也满足同阶球界，常数可随点变化。事实上限制测度与总测度的球质量之比，在限制测度几乎处处趋向正值。反向估计只需取统一的 $D$，使 $B(Z\omega,Dh_n)$ 包含整个柱像，在 $T_{\zeta,N}$ 上当 $n\ge N$ 时质量至少为 $h_n^{s+\zeta}$。令 $\zeta$ 递减到零得到 $\mu$ 恰维，维数为 $s$。若直接看下豪斯多夫维数，球界对任意正质量集给出下界，而每级至多有 $h_n^{-s-\zeta}$ 个柱与 $T_{\zeta,N}$ 相交。}

\Bi{If $b^h=c^k$ for positive integers $h,k$, group respectively $h$ and $k$ digits to get model I. Entropy and log base scale together. At levels $hn$ in the original coordinates the cylinder probabilities agree exactly with the new ones. The intermediate log masses change by a bounded amount, so \eqref{eq:typ} is unchanged. In what follows model II has $\log b/\log c$ irrational.}%
{若正整数 $h,k$ 满足 $b^h=c^k$，分别把 $h$ 位和 $k$ 位合成一位，就化为第一类。熵和底数的对数同比变化。原第 $hn$ 级的柱概率与新柱概率完全一致，中间各级的对数质量变化有界，故 \eqref{eq:typ} 不变。下文第二类均设 $\log b/\log c$ 无理。}


\subsection{\Bi{Splitting the law}{分解数字律}}
\Bi{Index the streams by $i$, with bases $b_i$ and digit probabilities $p_{i,a}$. Choose $1<q\le2$ and an integer $M\ge2$ so that}%
{用 $i$ 标记各条数字流，底数为 $b_i$，数字概率为 $p_{i,a}$。选 $1<q\le2$ 和整数 $M\ge2$，使}
\[
 s_q=\sum_i\frac{\log\sum_a p_{i,a}^q}{(1-q)\log b_i},
 \qquad (1-1/M)s_q>1.
\]
\Bi{This is possible since $s_q\to s$ as $q\downarrow1$. Use $q=2$ for uniform weights. Let $\tau$ be the law obtained by keeping only positions divisible by $M$, setting other digits to zero. Let $\sigma$ be the complementary law, so $\mu=\sigma*\tau$. In I the whole vector moves together. For $L_t(x,y)=tx+y$ put $\sigma_t=(L_t)_*\sigma$ and similarly for other measures. For a probability $\lambda$ on $\R$ set}%
{这是因为 $q\downarrow1$ 时 $s_q\to s$。等权时可取 $q=2$。令 $\tau$ 为仅保留 $M$ 的倍数位、其余位填零所得的律，$\sigma$ 为保留其余位的律，故 $\mu=\sigma*\tau$。第一类的整个向量同时取舍。对 $L_t(x,y)=tx+y$ 写 $\sigma_t=(L_t)_*\sigma$，其他测度同理。对实直线上的概率测度 $\lambda$ 记}
\[
 F_r(\lambda)=\sum_{j\in\Z}\lambda([jr,(j+1)r))^q,\qquad
 D_q(\lambda)=\liminf_{r\downarrow0}\frac{\log F_r(\lambda)}{(q-1)\log r}.
\]
\Bi{Changing to dyadic scales gives the same number. At comparable mesh sizes each grid interval meets a bounded number from the other grid, so convexity compares the sums in both directions.}%
{换成二进尺度所得数值相同。两个网格的步长可比时，一格只遇另一网格的有界个格子，用凸性即可双向比较。}

\begin{lem}\label{l:uniform}
\Bi{Let $J$ be a compact interval avoiding zero. In I take an irrational $t\in J$ which is not a Liouville number. In II take any $t\in J$. For each $\eps>0$,}%
{设 $J$ 是不含零的紧区间。第一类取 $J$ 内非刘维尔无理数 $t$，第二类取 $J$ 内任意 $t$。则对每个 $\eps>0$，}
\begin{equation}\label{eq:uniform}
 F_r(\sigma_t)\ll_\eps r^{q-1-\eps}\qquad(0<r\le1).
\end{equation}
\Bi{The constant may depend on $t$ in I and is uniform over $J$ in II. The slopes omitted in I have Hausdorff dimension zero.}%
{第一类中常数可依赖 $t$，第二类中常数对 $J$ 一致。第一类排除的斜率集豪斯多夫维数为零。}
\end{lem}

\begin{prf}
\Bi{We specify the two external inputs from \cite{Sh}. For a homogeneous probability system on the line with ratio $\rho\in(0,1)$ and weights $w_j$, exponential separation gives $D_q$ equal to the minimum of $1$ and $\log\sum w_j^q/((q-1)\log\rho)$ by Theorem 6.2. For two such systems with irrational log ratio and exponential separation along a common sequence of levels, Theorem 7.2 gives the minimum of $1$ and the sum of their $D_q$'s for the convolution. In our applications distinct translations of words of length $n$ are separated by at least $\exp(-Cn)$ at every level, with the bound applying to every pair of different words.}%
{先说明 \cite{Sh} 中所用的两条外部输入。实线上收缩率同为 $\rho\in(0,1)$、权为 $w_j$ 的齐次概率系统，若有指数分离，定理 6.2 给出 $D_q$ 为 $1$ 与 $\log\sum w_j^q/((q-1)\log\rho)$ 中的较小者。两个这样的系统若对数比无理并在同一子列上指数分离，定理 7.2 给出卷积的 $D_q$ 为 $1$ 与两者 $D_q$ 之和中的较小者。本处在每一级上，任意不同的两个长 $n$ 词的平移量之差的绝对值都至少为 $\exp(-Cn)$。}

\Bi{Indeed in I the ratio is $b^{-M}$ after grouping. Distinct words have projected translation difference $b^{-Mn}(ut+v)$ for integers $u,v$ of magnitude at most $b^{Mn}$, not both zero by uniqueness of fixed-length digit strings. If $u\ne0$, the hypothesis on $t$ gives $|ut+v|\gg_t |u|^{-C_t}$. If $u=0$ we have $|v|\ge1$. The dimension formula now gives $D_q=1$, since a block has $M-1$ independent retained digits. Rationals are countable. Liouville numbers in $J$ are covered infinitely often by intervals of radius $m^{-H}$ about rationals of denominator $m$, with $O_J(m)$ intervals per $m$. Their dimension is at most $2/H$ for every $H>2$.}%
{事实上，第一类分组后收缩率为 $b^{-M}$。不同词投影后平移量相差 $b^{-Mn}(ut+v)$，其中整数 $u,v$ 绝对值至多 $b^{Mn}$，由定长数字串的唯一性知二者不同时为零。若 $u\ne0$，对 $t$ 的假设给出 $|ut+v|\gg_t |u|^{-C_t}$。若 $u=0$，则 $|v|\ge1$。每块保留 $M-1$ 个独立数字，所以维数公式给 $D_q=1$。有理数可数。给定 $H>2$，$J$ 内刘维尔数被以分母为 $m$ 的有理数为中心、半径 $m^{-H}$ 的区间无穷多次覆盖，每个 $m$ 只需 $O_J(m)$ 个区间。故维数至多 $2/H$。}

\Bi{In II put $B_1=b^M$, $B_2=c^M$. If $(X',Y')\sim\sigma$, let $\lambda_{a,u}$ denote the law of $aX'+uY'$ for $(a,u)\in J\times[1,B_2]$. Each coordinate system has lattice separation at all levels, preserved by nonzero scalings. Its dimension is the corresponding summand of $(1-1/M)s_q$, since the individual summands are at most one. Thus $D_q(\lambda_{a,u})=1$ at every such parameter. This proves \eqref{eq:uniform} pointwise in both models.}%
{第二类记 $B_1=b^M$，$B_2=c^M$。设 $(X',Y')\sim\sigma$，以 $\lambda_{a,u}$ 表示 $aX'+uY'$ 的律，其中 $(a,u)\in J\times[1,B_2]$。两个坐标系统逐级格点分离，非零缩放保持此性质。每项维数都不超过一，所以各自的维数正是 $(1-1/M)s_q$ 中对应的项。于是对每个这样的参数都有 $D_q(\lambda_{a,u})=1$。两类模型的逐点结论 \eqref{eq:uniform} 均已得到。}

\Bi{For uniformity, at $r=B_1^{-n}$ take $n$ blocks in the first coordinate and $m=\lfloor\log_{B_2}(u/r)\rfloor$ in the second. Conditional on the prefixes, the law is a translate of $r$ times $\lambda_{a,u'}$, where $u'=u B_2^{-m}/r\in[1,B_2)$. For a fixed $C$ independent of $n,a,u,v$ we have}%
{为得到一致性，在 $r=B_1^{-n}$ 处第一坐标取 $n$ 块，第二坐标取 $m=\lfloor\log_{B_2}(u/r)\rfloor$ 块。给定前缀后，所得律是 $\lambda_{a,u'}$ 缩放 $r$ 倍再平移，其中 $u'=u B_2^{-m}/r\in[1,B_2)$。存在与 $n,a,u,v$ 无关的常数 $C$ 使}
\begin{equation}\label{eq:iterate}
 F_{rv}(\lambda_{a,u})\le C F_r(\lambda_{a,u})F_v(\lambda_{a,u'})
 \qquad(0<v\le1).
\end{equation}

\Bi{Group prefix sums by mesh-$r$ interval, with group masses $A_j$. The group including its tails lies in a fixed number of neighbouring cells. Consequently $A_j$ is bounded by the total mass of those cells and $\sum_j A_j^q\ll F_r(\lambda_{a,u})$. For a nonempty group the normalized law is a mixture of translates of the same scaled tail. A translated mesh meets at most two unshifted cells per cell, so convexity gives a bound $O(F_v(\lambda_{a,u'}))$ for its fine sum. Only boundedly many groups can contribute at any fine cell. Applying $(\sum_{i=1}^k a_i)^q\le k^{q-1}\sum_{i=1}^k a_i^q$ to nonnegative masses gives \eqref{eq:iterate}.}%
{按步长 $r$ 的格子给前缀和分组，组质量记为 $A_j$。一组连同尾项只落在固定个数的邻格内。因此 $A_j$ 受这些格子的总质量控制，且 $\sum_j A_j^q\ll F_r(\lambda_{a,u})$。非空组的归一化律为同一个缩放尾律的不同平移的混合。平移后每格至多遇原网格两格，故由凸性，组的细格和为 $O(F_v(\lambda_{a,u'}))$。每个细格只可能遇有界个组。对非负质量应用 $(\sum_{i=1}^k a_i)^q\le k^{q-1}\sum_{i=1}^k a_i^q$ 得到 \eqref{eq:iterate}。}

\Bi{At fixed $r$, $F_r$ is continuous in the two parameters by bounded support and absence of atoms. Indeed each retained stream has at least two choices at infinitely many positions, and a real coordinate has at most two expansions. Fix $0<\eps<q-1$. For each parameter choose $n\ge1$ such that $C F_r<r^{q-1-\eps}$. The strict inequality persists locally, so finitely many choices of $n$ suffice. Starting with $u=1$, iterate \eqref{eq:iterate} with an available step at the current parameter until the next product of scales would undershoot the target. The residual ratio is bounded below by the smallest available step, and $F_v\le1$. This proves the uniform bound.}%
{固定 $r$ 时，因支集一致有界且无原子，$F_r$ 对两个参数连续。事实上每条保留流都有无穷多位可取至少两个值，一个实坐标至多有两种展开。固定 $0<\eps<q-1$。对每个参数选 $n\ge1$ 使 $C F_r<r^{q-1-\eps}$。严格不等式在邻域内保持，故有限种 $n$ 已足够。从 $u=1$ 开始，按当前参数选择可用步长迭代 \eqref{eq:iterate}，直至再走一步会使尺度乘积低于目标。余比以最小可用步长为下界，而 $F_v\le1$，一致估计得证。}
\end{prf}

\Bi{We record also the order-two form. With Fourier convention $\widehat\lambda(\xi)=\int\exp(-2\pi\ii x\xi)\dd\lambda(x)$, if $q=2$ Lemma~\ref{l:uniform} implies}%
{再记下二阶情形的形式。取傅里叶变换 $\widehat\lambda(\xi)=\int\exp(-2\pi\ii x\xi)\dd\lambda(x)$。当 $q=2$ 时，引理~\ref{l:uniform} 蕴含}
\begin{equation}\label{eq:gauss}
 \int_{-R}^R|\widehat{\sigma_t}(\xi)|^2\dd\xi
 \le \ee^\pi R\iint\ee^{-\pi R^2(x-y)^2}\dd\sigma_t(x)\dd\sigma_t(y)
 \ll_\eps R^\eps\quad(R\ge2).
\end{equation}
\Bi{The majorant is Gaussian Fourier inversion. The mass of $|x-y|\le r$ is at most $3F_r$ by neighbouring cells and Cauchy--Schwarz. Sum on the regions $j\le R|x-y|<j+1$, using this bound with $r=(j+1)/R$ when $r\le1$ and the trivial bound otherwise. For general weights the next argument uses \eqref{eq:uniform} directly because $s_2$ can be too small.}%
{高斯函数的傅里叶反演给出第一步。由相邻格计数和柯西不等式，$|x-y|\le r$ 的质量至多为 $3F_r$。在 $j\le R|x-y|<j+1$ 上求和，$r=(j+1)/R\le1$ 时用这个估计，否则用总质量界。一般权下 $s_2$ 可能太小，所以下文直接采用 \eqref{eq:uniform}。}

\section{\Bi{Fourier decay at a sequence of slopes}{沿一列斜率的傅里叶衰减}}
\begin{lem}\label{l:ek}
\Bi{Prescribe any sequence $1\le v_n\le C_0$, a compact interval $J$ avoiding zero and $\delta>0$. Outside a subset of $J$ of Hausdorff dimension zero, each $t$ admits $\gamma>0$ and $n_0$ such that}%
{预先固定任意序列 $1\le v_n\le C_0$、不含零的紧区间 $J$ 和 $\delta>0$。除去 $J$ 内一个豪斯多夫零维集后，每个 $t$ 都存在 $\gamma>0$ 和 $n_0$ 使}
\begin{equation}\label{eq:decay}
 |\widehat{\tau_{t/v_n}}(\xi)|\le|\xi|^{-\gamma}
 \qquad (n\ge n_0,\ |\xi|\ge2^{\delta n}).
\end{equation}
\Bi{The exceptional set may depend on the prescribed sequence.}%
{例外集允许依赖预先给定的序列。}
\end{lem}

\begin{prf}
\Bi{Use an Erd\H{o}s--Kahane count. In I a line contains at most $b$ grid digits, whereas $s>1$ forces $\#A>b$. Choose two independent differences $w_i\in A-A$, and set $\ell_i(z)=L_z(w_i)$ and $B_i=b^M$ for $i=1,2$. In II choose nonzero digit differences $d_i$ in the two coordinates, possible since each entropy is positive. Use $\ell_1(z)=d_1 z$, $\ell_2(z)=d_2$ and $B_i$ as in the preceding proof. Thus $(\ell_1(z),\ell_2(z))$ is an invertible linear transform of $(z,1)$.}%
{作 {\normalfont Erd\H{o}s--Kahane} 计数。第一类中一条直线至多含 $b$ 个网格数字，而 $s>1$ 迫使 $\#A>b$。取两个线性无关的差 $w_i\in A-A$，令 $\ell_i(z)=L_z(w_i)$，$B_i=b^M$，其中 $i=1,2$。第二类中两个坐标的熵都为正，所以各可选非零数字差 $d_i$。令 $\ell_1(z)=d_1 z$，$\ell_2(z)=d_2$，$B_i$ 同上一个证明。这样 $(\ell_1(z),\ell_2(z))$ 都是 $(z,1)$ 的可逆线性变换。}

\Bi{Take $T=2^k$, $T\le|\xi|\le2T$, $z=t/v_n$ and $N_i=\lfloor\log_{B_i}T\rfloor$. For $1\le j\le N_i$ choose a nearest integer, with any fixed rule for ties, and write}%
{取 $T=2^k$，$T\le|\xi|\le2T$，$z=t/v_n$ 及 $N_i=\lfloor\log_{B_i}T\rfloor$。对 $1\le j\le N_i$ 取最近整数，等距时用固定规则，写成}
\[
 B_i^{-j}\xi\ell_i(z)=m_{ij}+e_{ij},
 \qquad m_{ij}\in\Z,\quad |e_{ij}|\le\tfrac12 .
\]
\Bi{Fix $\theta>0$ with $(B_i+1)\theta<1/2$ for both $i$. Call an index bad in row $i$ if $|e_{ij}|\ge\theta$. The corresponding digit factor of $\widehat{\tau_z}$ has modulus at most $1-c$ for a fixed $c>0$. For probabilities $p_a$ and real phases $x_a$, the loss in squared modulus is}%
{取 $\theta>0$ 使两个 $i$ 都满足 $(B_i+1)\theta<1/2$。若 $|e_{ij}|\ge\theta$，称第 $i$ 行此位为坏位。$\widehat{\tau_z}$ 中相应的数字因子模长至多 $1-c$，其中 $c>0$ 固定。事实上对概率 $p_a$ 和实相位 $x_a$，模长平方的损失为}
\[
 1-\left|\sum_a p_a\ee^{2\pi\ii x_a}\right|^2
 =\sum_{a,a'}p_a p_{a'}(1-\cos(2\pi(x_a-x_{a'}))).
\]
\Bi{Keep just the chosen difference. If $|\widehat{\tau_z}(\xi)|>(2T)^{-\gamma}$, each row has $O(\gamma(k+1))$ bad indices by independence over $j$. In I we apply this separately to each row of the same product. We never multiply two losses on the same digit.}%
{只保留选定的差即可。若 $|\widehat{\tau_z}(\xi)|>(2T)^{-\gamma}$，由不同 $j$ 的独立性，每行坏位均只有 $O(\gamma(k+1))$ 个。第一类对同一乘积的两行分别估计，同一位上的两个损失不能相乘。}

\Bi{For large $k$ the final integers $m_{iN_i}$ are bounded. Given $m_{i,j+1}$ there are at most $B_i+3$ possibilities for $m_{ij}$, and the only possibility is $B_i m_{i,j+1}$ when both positions are good. At most twice the bad count of transitions per row can branch. Choosing bad positions first and using $\binom{N}{a}\le(\ee N/a)^a$ for $a\ge1$, we obtain at most}%
{$k$ 充分大时，末端整数 $m_{iN_i}$ 有界。已知 $m_{i,j+1}$ 后，$m_{ij}$ 至多有 $B_i+3$ 种选择，两位都好时只能等于 $B_i m_{i,j+1}$。各行可分支的转移数至多为坏位数的两倍。先选坏位，再用 $a\ge1$ 时的 $\binom{N}{a}\le(\ee N/a)^a$，知首位整数对 $(m_{11},m_{21})$ 的可能数至多为}
\[
 O(1)\exp\!\left(C\gamma\log(1/\gamma)\,k\right)
\]
\Bi{possible pairs $(m_{11},m_{21})$ for sufficiently small fixed $\gamma$ and large $k$. A pair determines $(\xi z,\xi)$ up to $O(1)$ by inverting the two rows. This localizes $t$ to an interval of length $O(2^{-k})$ for fixed $n$. Only $n\le(k+1)/\delta$ occur. For $d>C\gamma\log(1/\gamma)/\log 2$ the resulting $d$-costs, including this extra linear factor, are summable over $k$. The limsup therefore has dimension at most $C\gamma\log(1/\gamma)/\log 2$. Intersect these limsups along a sequence $\gamma\downarrow0$. Off this intersection some exponent works for every large $k$, giving \eqref{eq:decay}.}%
{其中 $\gamma$ 固定且充分小，$k$ 充分大。反解两行可把 $(\xi z,\xi)$ 确定到 $O(1)$ 的误差。固定 $n$ 时，这把 $t$ 限制在长度为 $O(2^{-k})$ 的区间内。只需考虑 $n\le(k+1)/\delta$。当 $d>C\gamma\log(1/\gamma)/\log 2$，即使乘上这一线性因子，覆盖的 $d$ 次代价仍可对 $k$ 求和。故上极限集的维数至多 $C\gamma\log(1/\gamma)/\log 2$。沿 $\gamma\downarrow0$ 的一列指数对这些上极限集取交。在此交集之外，有一个指数对所有充分大的 $k$ 有效，从而得到 \eqref{eq:decay}。}
\end{prf}

\subsection{\Bi{A comparison at nearby smoothing scales}{相邻带宽的平滑比较}}
\Bi{Fix an even, nonnegative $C^\infty$ function $\psi$ of compact support and integral one. Put $\psi_r(x)=r^{-1}\psi(x/r)$. In the following statement $u_n$ is exactly the sequence in \eqref{eq:tail}.}%
{固定偶的、非负的紧支集 $C^\infty$ 函数 $\psi$，使其积分为一。记 $\psi_r(x)=r^{-1}\psi(x/r)$。下述 $u_n$ 取自 \eqref{eq:tail}。}

\begin{prop}\label{p:smooth}
\Bi{Fix $0<\alpha\le1$, $0<c_*<C_*<\infty$ and $J$ as above. For $t\in J$ outside a set of Hausdorff dimension zero there exist $\beta>0$ and $n_0$ such that for every $n\ge n_0$ and $a,a'\in[c_*,C_*]$,}%
{固定 $0<\alpha\le1$、$0<c_*<C_*<\infty$ 和上述 $J$。对 $J$ 内一个豪斯多夫零维集之外的 $t$，存在 $\beta>0$ 和 $n_0$，使所有 $n\ge n_0$ 以及 $a,a'\in[c_*,C_*]$ 都满足}
\begin{equation}\label{eq:smooth}
 \|(\psi_{ar_n}-\psi_{a'r_n})*[(L_{t/u_n})_*\mu]\|_1\le h_n^\beta,
 \qquad r_n=h_n^{\alpha/2}.
\end{equation}
\end{prop}

\begin{prf}
\Bi{Set $r=r_n$, $R=r^{-1/2}$, $z=t/u_n$. Lemma~\ref{l:ek} with $\delta=(\alpha/4)\log_2 b$ gives $|\widehat{\tau_z}(\xi)|\le R^{-\gamma}$ for $|\xi|\ge R$ at all sufficiently large levels, away from the stated exceptional set. Lemma~\ref{l:uniform} applies to $\sigma_z$ uniformly in $n$. In I exclude also rationals and Liouville numbers since $u_n=1$. In II enlarge $J$ to include $J/[1,c]$ without crossing zero. Write}%
{令 $r=r_n$，$R=r^{-1/2}$，$z=t/u_n$。在引理~\ref{l:ek} 中取 $\delta=(\alpha/4)\log_2 b$，则在例外集之外，对所有充分大的级及 $|\xi|\ge R$，有 $|\widehat{\tau_z}(\xi)|\le R^{-\gamma}$。引理~\ref{l:uniform} 对 $\sigma_z$ 关于 $n$ 一致适用。第一类因 $u_n=1$，另排除有理数和刘维尔数。第二类把 $J$ 扩大到包含 $J/[1,c]$ 且不跨过零。写}
\[
 H=(\psi_{ar}-\psi_{a'r})*\sigma_z,\qquad
 \|H\|_1\le2,\qquad \|H\|_q^q\ll r^{1-q}F_r(\sigma_z)\ll_\eps r^{-\eps}.
\]
\Bi{For the middle estimate, on each mesh cell bound $|H|$ by $O(r^{-1})$ times the mass in a fixed number of neighbouring cells, integrate its $q$th power and sum. All constants are uniform in $a,a'$.}%
{中间的估计只需在每个网格内用邻近固定个格子的质量乘 $O(r^{-1})$ 控制 $|H|$，对 $q$ 次幂积分再求和。常数对 $a,a'$ 一致。}

\Bi{Choose a Schwartz function $K_0$ whose Fourier transform equals one on $[-1,1]$ and put $K_R=RK_0(R\,\cdot)$. The translation bound $\|K_R(\cdot-w)-K_R\|_1\le R|w|\|K_0'\|_1$ gives $\|K_R*H\|_1\ll rR$. Split $H=H_>+H_\le$ according as $|H|>r^{-\kappa}$ or not. Then}%
{取施瓦茨函数 $K_0$，使其傅里叶变换在 $[-1,1]$ 上恒为一，置 $K_R=RK_0(R\,\cdot)$。平移估计 $\|K_R(\cdot-w)-K_R\|_1\le R|w|\|K_0'\|_1$ 给出 $\|K_R*H\|_1\ll rR$。按 $|H|>r^{-\kappa}$ 与其余部分分解 $H=H_>+H_\le$。则}
\[
 \|H_>\|_1\ll_\eps r^{\kappa(q-1)-\eps},
 \qquad \|H_\le\|_2\le\sqrt{2}\,r^{-\kappa/2}.
\]
\Bi{The signed measure $P=(\delta_0-K_R\dd x)*\tau_z$ has bounded total variation. Its Fourier transform vanishes below $R$ in absolute frequency and is $O(R^{-\gamma})$ elsewhere. By Plancherel $\|P*H_\le\|_2\ll R^{-\gamma}r^{-\kappa/2}$. The sum}%
{符号测度 $P=(\delta_0-K_R\dd x)*\tau_z$ 的总变差一致有界。其傅里叶变换在绝对频率小于 $R$ 时为零，在其余处为 $O(R^{-\gamma})$。由普朗歇雷尔定理 $\|P*H_\le\|_2\ll R^{-\gamma}r^{-\kappa/2}$。下式的整体}
\[
 H*\tau_z=K_R*H*\tau_z+P*H_>+P*H_\le
\]
\Bi{is supported in a fixed compact interval. Restrict the three terms to this interval before using Cauchy--Schwarz on the last one. This bounds the desired $L^1$ norm by a constant times}%
{支集在一个固定紧区间内。将三项均限制到这个区间后，再对末项使用柯西不等式。所求 $L^1$ 范数至多为常数乘}
\[
 r^{1/2}+r^{\kappa(q-1)-\eps}+r^{(\gamma-\kappa)/2}.
\]
\Bi{Take $0<\kappa<\gamma$ and $0<\eps<\kappa(q-1)$. A slight decrease of the final exponent absorbs the constant.}%
{取 $0<\kappa<\gamma$ 以及 $0<\eps<\kappa(q-1)$。最终指数略减即可吸收常数。}
\end{prf}

\section{\Bi{From the linear estimate to absolute continuity}{从线性估计到绝对连续性}}\label{s:ac}
\Bi{We prove the first conclusion of Theorem~\ref{t:general}. Work on the digit space and write $F=f\circ Z$ on $\Omega_U=Z^{-1}(U)$. The regularity exponent may be decreased to any $0<\alpha'\le\alpha$. Write $\alpha$ temporarily for the chosen exponent. Keep the notation $r_n=h_n^{\alpha/2}$ and set $\epsilon_n=h_n r_n$.}%
{先证明定理~\ref{t:general} 的绝对连续性。在数字空间 $\Omega_U=Z^{-1}(U)$ 上记 $F=f\circ Z$。正则指数可以降至任意 $0<\alpha'\le\alpha$。暂把选用的指数仍记为 $\alpha$。沿用 $r_n=h_n^{\alpha/2}$，令 $\epsilon_n=h_n r_n$。}

\say{Selecting compact sets.}{紧集的选择。}
\Bi{Discard the zero gradient and both coordinate directions, a null set by hypothesis. Cover the remaining points by countably many balls compactly contained in $U$ where $t=f_x/f_y$ ranges in a compact interval $J$ avoiding zero, $|f_y|$ is bounded below and the gradient is bounded and $\alpha$-Hölder. Use closed smaller balls in their interiors. The slope chart is bi-Lipschitz on each such direction range. For each ball choose $[c_*,C_*]$ containing both}%
{按假设可以略去梯度为零和梯度沿两条坐标轴的零测集。其余点用可数个闭包紧含于 $U$ 的球覆盖，使各球内 $t=f_x/f_y$ 落在不含零的紧区间 $J$ 中，$|f_y|$ 有正下界，梯度有界并且满足 $\alpha$ 阶 Hölder 条件。实际选点用其内部更小的闭球。每个这样的方向范围上斜率坐标双向利普希茨。对每个球选 $[c_*,C_*]$ 同时包含}
\begin{equation}\label{eq:width}
 (u_n |f_y|)^{-1},\qquad b^{-1-\alpha/2}(u_n |f_y|)^{-1}
\end{equation}
\Bi{for every $n$. Proposition~\ref{p:smooth} and the hypothesis on directions yield a cover up to null sets of $\Omega_U$ by countably many compact sets $E$. Each maps inside one smaller ball and has common $\beta>0$ and $n_0$ in \eqref{eq:smooth}. Indeed at a fixed level the norm depends continuously on $t,a,a'$ by $L^1$ continuity of translations and dilations of $\psi$. Take a supremum over a countable dense set of bandwidths, use rational positive exponents and integer starting indices, then approximate each measurable class from within by compact sets. For each fixed $\zeta>0$ we may intersect also with $T_{\zeta,N}$ for varying $N$.}%
{在所有 $n$ 处的取值。由命题~\ref{p:smooth} 和方向假设，可用可数个紧集 $E$ 覆盖 $\Omega_U$ 至多遗漏零测集。每个 $E$ 映入一个较小的闭球，且 \eqref{eq:smooth} 的 $\beta>0$ 及 $n_0$ 在其上统一。具体地说，在固定级别，由 $\psi$ 的平移和伸缩在 $L^1$ 中连续，相应范数对 $t,a,a'$ 连续。在可数稠密的带宽对上取上确界，再按正有理指数和整数起始级分类，对各可测类用紧集从内逼近即可。固定任意 $\zeta>0$ 后，还可分别与各 $T_{\zeta,N}$ 相交。}

\begin{lem}\label{l:whole}
\Bi{Fix one such $E$. For all large $n$ and every level-$n$ cylinder $C$ meeting $E$, put $\nu_C=F_*(\PP|_C)$. There exist $A<\infty$, $\eta>0$ uniform over these $n,C$ such that}%
{固定这样的一个 $E$。当 $n$ 充分大时，对任意与 $E$ 相交的第 $n$ 级柱 $C$，记 $\nu_C=F_*(\PP|_C)$。存在对这些 $n,C$ 一致的 $A<\infty$ 及 $\eta>0$ 使}
\begin{equation}\label{eq:whole}
 \|(\psi_{\epsilon_{n+1}}-\psi_{\epsilon_n})*\nu_C\|_1
       \le A\,\PP(C) h_n^\eta.
\end{equation}
\end{lem}

\begin{prf}
\Bi{Take $z\in Z(C\cap E)$. For $n$ large the entire rectangle of $C$ is within the larger ball. Taylor's formula at $z$ has error $O(h_n^{1+\alpha})$ there. By \eqref{eq:tail} the affine image of the normalized cylinder, up to translation, has the law of}%
{取 $z\in Z(C\cap E)$。当 $n$ 充分大时，$C$ 的整个矩形都在大球中。在 $z$ 处线性化的泰勒误差一致为 $O(h_n^{1+\alpha})$。由 \eqref{eq:tail}，归一化整柱经过仿射映射后，除去平移，具有下式的分布}
\[
 h_n u_n f_y(z)\,L_{t(z)/u_n}(X,Y),\qquad(X,Y)\sim\mu.
\]
\Bi{Rescaling the two smoothings by the absolute value of the prefactor leaves the constants in \eqref{eq:width} multiplying $r_n$. Evenness deals with a reflection. The $L^1$ cost of a translation by $w$ at bandwidth $\epsilon$ is at most $|w|\|\psi'\|_1/\epsilon$. Integrate this bound against the cylinder law for each of the two Taylor errors, and use \eqref{eq:smooth} for the affine comparison. The resulting cost after division by $\PP(C)$ is}%
{以系数的绝对值重缩放后，两种平滑的带宽正是 \eqref{eq:width} 中的常数乘 $r_n$。反射由偶性处理。带宽 $\epsilon$ 下平移 $w$ 的 $L^1$ 代价至多为 $|w|\|\psi'\|_1/\epsilon$。对两次泰勒误差分别按柱律积分此界，再用 \eqref{eq:smooth} 比较仿射情形。除以 $\PP(C)$ 后代价为}
\[
 O(h_n^\beta+h_n^{1+\alpha}/\epsilon_{n+1})
     =O(h_n^\beta+h_n^{\alpha/2}).
\]
\Bi{Restricting to $C\cap E$ before the affine comparison would lose the independent tail law in \eqref{eq:tail}.}%
{若在仿射比较之前就限于 $C\cap E$，则无法再用 \eqref{eq:tail} 的独立尾律。}
\end{prf}

\say{Passing to the limit.}{取极限。}
\Bi{Let $U_n$ be the union of level-$n$ cylinders meeting $E$, and let $\lambda_n=F_*(\PP|_{U_n})$, for all sufficiently large $n$. Since cylinders are nested and shrink in digit space, $U_n\downarrow E$. The triangle inequality, \eqref{eq:whole} and positivity give}%
{令 $U_n$ 为与 $E$ 相交的所有第 $n$ 级柱的并。在充分大的级上置 $\lambda_n=F_*(\PP|_{U_n})$。在数字空间中柱嵌套且直径趋于零，故 $U_n\downarrow E$。由三角不等式、\eqref{eq:whole} 和非负性，}
\begin{equation}\label{eq:exit}
 \|\psi_{\epsilon_{n+1}}*\lambda_{n+1}-\psi_{\epsilon_n}*\lambda_n\|_1
 \le A h_n^\eta+\PP(U_n\setminus U_{n+1}).
\end{equation}
\Bi{Each exit is counted once. Thus the right side is summable even without a rate of escape, and the smoothings converge in $L^1$. Their weak limit is $F_*(\PP|_E)$, by testing against continuous functions of compact support. This gives absolute continuity on every compact piece, hence on their countable union up to null sets.}%
{每个退出点只计一次。因此无须估计退出速度，右端已可求和，平滑密度在 $L^1$ 中收敛。用紧支集连续函数测试可知其弱极限是 $F_*(\PP|_E)$。于是每个紧集部分的像绝对连续，从而覆盖几乎全部的可数并也给出绝对连续性。}

\section{\Bi{Conditional measures and the dimensions of fibres}{条件测度与纤维维数}}\label{s:fibres}
\Bi{Write $\nu=g\dd y$, and disintegrate the finite measure $\PP|_{\Omega_U}$ over $F$ into probabilities $Q_y$ for $\nu$-almost every $y$. This is the usual disintegration theorem for standard Borel spaces, applicable since $\Omega_U$ is open in a compact metric space and $F$ is continuous there. Then $\mu_y=Z_*Q_y$ disintegrates $\mu_U$. The case $\nu=0$ is vacuous. We work throughout off a common exceptional set for countably many cylinders, compact pieces and choices of exponents.}%
{记 $\nu=g\dd y$，沿 $F$ 将有限测度 $\PP|_{\Omega_U}$ 析取成对 $\nu$ 几乎处处的 $y$ 定义的概率 $Q_y$。这里用标准博雷尔空间的析取定理，适用的原因是 $\Omega_U$ 为紧度量空间的开子集，$F$ 在其上连续。于是 $\mu_y=Z_*Q_y$ 给出 $\mu_U$ 的析取。$\nu=0$ 时结论自然成立。下文涉及的柱、紧集和指数选择都只有可数个，可以统一除去相应例外集。}

\subsection{\Bi{Only positive increments matter for a lower bound}{下界只需控制正增量}}
\Bi{Fix a piece $E\subset T_{\zeta,N}$ as in Section~\ref{s:ac}. For a large level $n$ and a cylinder $C$ of that level meeting $E$, let}%
{按第~\ref{s:ac} 节的构造固定 $E\subset T_{\zeta,N}$。对充分大的 $n$ 及与 $E$ 相交的第 $n$ 级柱 $C$，记}
\[
 g_C^E(y)=g(y)Q_y(C\cap E),\qquad
 D_C=\|\psi\|_\infty\PP(C)/\epsilon_n .
\]
\Bi{Here $g_C^E$ is a density for $F_*(\PP|_{C\cap E})$, defined as zero where $g=0$. The estimate we need is stronger than the convergence argument in \eqref{eq:exit}. Namely, with $w_+=\max(w,0)$,}%
{$g_C^E$ 是 $F_*(\PP|_{C\cap E})$ 的密度，在 $g=0$ 处定义为零。这里需要比 \eqref{eq:exit} 的收敛论证更强的估计。记 $w_+=\max(w,0)$，则}
\begin{equation}\label{eq:pos}
 \int(g_C^E-\psi_{\epsilon_n}*\nu_C)_+\dd y
 \le A\PP(C)\sum_{j\ge n}h_j^\eta\ll\PP(C)h_n^\eta.
\end{equation}
\Bi{Indeed repeat the construction of $\lambda_j$ inside $C$, replacing $U_j$ by $U_j\cap C$ for $j\ge n$. At each step the removal of descendants subtracts a nonnegative function. The integral of the positive increment is bounded by the sum of \eqref{eq:whole} over the remaining parent cylinders, of total mass at most $\PP(C)$. Telescope and pass to the $L^1$ limit, using that positive part is $1$-Lipschitz. The initial function is the smoothing of the whole $C$.}%
{事实上，在 $C$ 内重复 $\lambda_j$ 的构造，对 $j\ge n$ 以 $U_j\cap C$ 替代 $U_j$。每一步移除后代只会减去一个非负函数。因此正增量的积分至多为当时各保留父柱的 \eqref{eq:whole} 之和，这些父柱总质量至多 $\PP(C)$。逐级累加并取 $L^1$ 极限即可，因为正部运算是 $1$-利普希茨的。起始函数为整个 $C$ 的平滑。}

\Bi{Put $B_C=\{g_C^E>2D_C\}$. The initial function is bounded by $D_C$, so on $B_C$ the positive part in \eqref{eq:pos} is at least $g_C^E/2$. It follows that}%
{令 $B_C=\{g_C^E>2D_C\}$。初始函数至多为 $D_C$，故在 $B_C$ 上 \eqref{eq:pos} 的正部至少为 $g_C^E/2$。因而}
\begin{equation}\label{eq:bc}
 \int\sum_{n}\sum_C \mathbf{1}_{B_C}(y)Q_y(C\cap E)\dd\nu(y)
 =\sum_n\sum_C\int_{B_C}g_C^E(y)\dd y<\infty .
\end{equation}
\Bi{The sums start at a sufficiently large level and include only cylinders meeting $E$. For $\nu$-almost every $y$ with $0<g(y)<\infty$, the Borel--Cantelli lemma now covers $Q_y$-almost all of $E$ by an increasing union of sets $E_{y,m}$. In $E_{y,m}$ the cylinder of the point never has $y\in B_C$ at levels $n\ge m$. For every cylinder meeting this set at such a level,}%
{求和从充分大的级开始，只取与 $E$ 相交的柱。对 $\nu$ 几乎处处满足 $0<g(y)<\infty$ 的 $y$，由博雷尔–康泰利引理，递增的集合 $E_{y,m}$ 的并覆盖 $E$ 中 $Q_y$ 几乎所有点。在 $E_{y,m}$ 内，当 $n\ge m$ 时，点所在的柱都满足 $y\notin B_C$。对这些级上与该集相交的任一柱，}
\[
 Q_y(C\cap E_{y,m})\le Q_y(C\cap E)\le 2D_C/g(y)
 \ll_y h_n^{s-1-\zeta-\alpha/2}.
\]
\Bi{Intersect $E_{y,m}$ with $F^{-1}(y)$ without changing its conditional mass. The rectangle bound gives the corresponding ball estimate for $Z_*(Q_y|_{E_{y,m}})$. This measure is dominated by $\mu_y$, so differentiation in Euclidean balls transfers the estimate, with a point-dependent constant, to $\mu_y$ at almost every point for the restricted measure. As $m$ and $E$ vary, these restrictions cover $\mu_y$ up to null sets. Decrease $\alpha$ and $\zeta$ to zero along countable sequences. We have proved}%
{用 $F^{-1}(y)$ 与 $E_{y,m}$ 取交不改变条件质量。由矩形计数，$Z_*(Q_y|_{E_{y,m}})$ 满足相应的球界。这个测度受 $\mu_y$ 控制，故用欧氏球微分定理，在限制测度几乎处处的点，$\mu_y$ 也满足这一估计，只是常数可依赖点。让 $m$ 和 $E$ 变化，各限制覆盖 $\mu_y$ 至多遗漏零测集。将 $\alpha$ 和 $\zeta$ 沿可数列降至零，得到}
\begin{equation}\label{eq:lower}
 \liminf_{r\downarrow0}\frac{\log\mu_y(B(z,r))}{\log r}\ge s-1
 \qquad(\nu\text{-a.e. }y,\ \mu_y\text{-a.e. }z).
\end{equation}
\Bi{Since $Q_y$ gives $\Omega_*\cap F^{-1}(y)$ full measure for $\nu$-almost every $y$, this is also the lower bound in \eqref{eq:slice}. For instance, fix $d<s-1$ and restrict to a positive-mass subset with a common starting scale for $\mu_y(B(z,r))\le r^d$. Summing the bound over a ball cover, recentered on the subset and doubled if necessary, proves the dimension bound.}%
{对 $\nu$ 几乎处处的 $y$，$Q_y$ 给 $\Omega_*\cap F^{-1}(y)$ 以全测度，故这也给出 \eqref{eq:slice} 的下界。具体地说，固定 $d<s-1$，限制到一个正质量子集，使 $\mu_y(B(z,r))\le r^d$ 有统一的起始尺度。对球覆盖求和即可得维数下界，必要时把球心移至子集上并把半径加倍。}

\subsection{\Bi{Two upper bounds}{两条上界}}
\Bi{Fix $\zeta>0$, $N$ and a closed ball $D\subset U$ on which $f$ is Lipschitz. Put $T=T_{\zeta,N}\cap Z^{-1}(D)$. At most $h_n^{-s-\zeta}$ level-$n$ cylinders meet $T$ for $n\ge N$. For each such cylinder the image $F(C\cap T)$ is contained in a closed interval $I_C$ of length at most $C_D h_n$. Thus the count $N_n(y)=\sum_C\mathbf{1}_{I_C}(y)$ satisfies}%
{固定 $\zeta>0$、$N$ 以及闭球 $D\subset U$，使 $f$ 在 $D$ 上利普希茨。置 $T=T_{\zeta,N}\cap Z^{-1}(D)$。当 $n\ge N$ 时，至多 $h_n^{-s-\zeta}$ 个第 $n$ 级柱遇到 $T$。每个这样的柱的像 $F(C\cap T)$ 含于长度至多 $C_Dh_n$ 的闭区间 $I_C$。于是计数 $N_n(y)=\sum_C\mathbf{1}_{I_C}(y)$ 满足}
\[
 \int N_n(y)\dd y\ll_D h_n^{1-s-\zeta},
 \qquad \sum_{n\ge N} h_n^{s-1+2\zeta} N_n(y)<\infty
 \quad(\Leb^1\text{-a.e. } y).
\]
\Bi{For such a value the corresponding rectangles cover $Z(T)\cap f^{-1}(y)$ with total $(s-1+2\zeta)$-cost tending to zero. Countable unions over $D,N$, followed by $\zeta\downarrow0$, give the upper bound in \eqref{eq:slice} for length-almost every value. It holds also for $\nu$-almost every value by Section~\ref{s:ac}.}%
{对这样的值，相应矩形覆盖 $Z(T)\cap f^{-1}(y)$，其 $s-1+2\zeta$ 次总代价趋于零。对 $D,N$ 取可数并，再令 $\zeta\downarrow0$，就对长度几乎处处的值给出 \eqref{eq:slice} 的上界。由第~\ref{s:ac} 节，对 $\nu$ 几乎处处也成立。}

\Bi{For the pointwise upper bound keep such a $y$, also with $Q_y$ concentrated on $F^{-1}(y)$. At level $n$ the $Q_y$-mass of points of $T$ for which $Q_y(C_n(\omega))<h_n^{s-1+2\zeta}$ is at most $N_n(y)h_n^{s-1+2\zeta}$. This is summable. For $Q_y$-almost every point of $T$, the image of its whole cylinder is therefore contained in a ball about $Z\omega$ of radius $D_0h_n$ whose $\mu_y$-mass is at least $h_n^{s-1+2\zeta}$ eventually. Here $D_0$ is a common bound on the scaled diameters. Interpolating between consecutive scales and taking the same countable limits gives}%
{对逐点上界，固定还满足 $Q_y$ 集中在 $F^{-1}(y)$ 上的这种 $y$。在第 $n$ 级，$T$ 内满足 $Q_y(C_n(\omega))<h_n^{s-1+2\zeta}$ 的点的 $Q_y$ 质量至多为 $N_n(y)h_n^{s-1+2\zeta}$，可求和。因而对 $T$ 中 $Q_y$ 几乎处处的点，充分晚的每一级，其整柱像都含在以 $Z\omega$ 为心、半径为 $D_0h_n$ 的球内，且该球的 $\mu_y$ 质量至少为 $h_n^{s-1+2\zeta}$。这里 $D_0$ 是缩放后直径的统一上界。在相邻尺度间插值，再作同样的可数极限，得到}
\[
 \limsup_{r\downarrow0}\frac{\log\mu_y(B(z,r))}{\log r}\le s-1
 \quad(\nu\text{-a.e. }y,\ \mu_y\text{-a.e. }z).
\]
\Bi{Together with \eqref{eq:lower} this proves Theorem~\ref{t:general}. The last step uses masses on the fibre. A Hausdorff dimension bound on its carrier alone would not control the upper pointwise dimension.}%
{结合 \eqref{eq:lower} 即证定理~\ref{t:general}。最后一步使用了纤维上的质量。仅有承载集的豪斯多夫维数上界，尚不能控制逐点上维数。}

\subsection{\Bi{Application to a fixed pin}{应用于固定中心}}
\begin{prf}[\Bi{Proof of Theorem~\ref{t:rad}}{定理~\ref{t:rad} 的证明}]
\Bi{Off the prescribed $o$, the gradient of distance is radial and the gradient of a smooth angular coordinate is perpendicular to the radius. Both are nonzero. On the bounded support, constraining either gradient line to an arc of length $r$ puts the point in a bounded number of strips of width $O_o(r)$. Cover these by $O_o(r^{-1})$ balls of radius $r$. The restriction to $T_{\zeta,N}$ therefore gives this arc mass $O_{o,\zeta,N}(r^{s-1-\zeta})$. Choose $0<\zeta<s-1$. By covering a zero-dimensional set with arcs of arbitrarily small total $(s-1-\zeta)$-cost, and taking the union over $N$, the direction hypothesis follows.}%
{避开给定的 $o$，距离的梯度沿径向，光滑角坐标的梯度垂直于径向，两者均非零。支集有界，若将任一梯度的无向方向限制在长 $r$ 的弧内，相应点只能落在有界条宽 $O_o(r)$ 的带内。用 $O_o(r^{-1})$ 个半径 $r$ 的球覆盖它们。故限制到 $T_{\zeta,N}$ 后，这条弧的质量为 $O_{o,\zeta,N}(r^{s-1-\zeta})$。选取 $0<\zeta<s-1$。用 $s-1-\zeta$ 次总代价任意小的弧覆盖零维集，再对 $N$ 取并，方向假设即成立。}

\Bi{Apply Theorem~\ref{t:general} to distance on $\R^2\setminus\{o\}$. For angles cover $S^1$ by open arcs of length less than $\pi$ and use the full preimage of each arc as a sector. The angle chart takes arc length to length. A direction in that arc has its entire ray in the sector, and the conditional law is unchanged by restricting to this set of image values. This proves all assertions.}%
{距离映射在 $\R^2\setminus\{o\}$ 上直接应用定理~\ref{t:general}。对角度，用长度小于 $\pi$ 的开弧覆盖 $S^1$，将每条弧的完整逆像作为扇区。角坐标将弧长化为长度。弧内方向的整条射线都在相应扇区中，限制到这组像值并不改变其条件律。所有断言得证。}
\end{prf}

\begin{exmp}\label{e:support}
\Bi{The use of $K_*$ is essential. Take the full binary alphabet in each coordinate, independently with weights $(1/3,2/3)$. Then $K=[0,1]^2$ and}%
{典型集 $K_*$ 的限制不可少。两坐标独立，均取二进制全字母表，权均为 $(1/3,2/3)$。则 $K=[0,1]^2$ 且}
\[
 1<s=2\frac{\log3-(2/3)\log2}{\log2}<2 .
\]
\Bi{Indeed $3^6>2^7$ gives the lower inequality, and entropy is strictly below its uniform maximum. Almost every sample is in the open square. From $o=(-1,0)$ almost every sampled ray therefore cuts the support in a nondegenerate segment, of dimension $1>s-1$.}%
{下界由 $3^6>2^7$ 得到，上界由熵严格小于等权最大值得到。样本几乎必在开正方形内，故从 $o=(-1,0)$ 出发的几乎每条样本射线都将支集截成非退化线段，其维数 $1>s-1$。}
\end{exmp}

\section{\Bi{Two failures of regularity}{两种正则性的失效}}
\subsection{\Bi{A concentration inequality}{小弧上的集中}}
\begin{prop}\label{p:lp}
\Bi{Fix an odd $b\ge3$. In base $b$ take independent uniform coordinates with digits $\{0,\ldots,(b-1)/2\}$ and $\{0,1\}$. At $o=(-1,0)$ the angular measure has no $L^p$ density whenever}%
{给定奇数 $b\ge3$。在 $b$ 进制中，两坐标独立且等权，数字集分别为 $\{0,\ldots,(b-1)/2\}$ 及 $\{0,1\}$。取 $o=(-1,0)$。若}
\begin{equation}\label{eq:gapp}
 1<p<\infty,\qquad 1-\frac1p\ge\frac{\log 2}{\log b}\,\Bi{.}{,}
\end{equation}
\Bi{In particular $b=9$ rules out $p=2$. For every prescribed $p>1$ a sufficiently large odd base gives a counterexample.}%
{则角度测度没有 $L^p$ 密度。特别地，$b=9$ 排除了 $p=2$。对任意预先指定的 $p>1$，取充分大的奇数底数就给出反例。}
\end{prop}
\begin{prf}
\Bi{There are $b+1$ planar digits, so $s=\log(b+1)/\log b>1$. The centre is external. If the first $n$ digits of $Y$ vanish, then $0\le Y\le b^{-n}/(b-1)$ and}%
{共有 $b+1$ 个平面数字，故 $s=\log(b+1)/\log b>1$。中心在支集外。若 $Y$ 的前 $n$ 位均为零，则 $0\le Y\le b^{-n}/(b-1)$，且}
\[
 0\le\arctan\frac{Y}{1+X}\le b^{-n}.
\]
\Bi{The arc $I_n=[0,b^{-n}]$ in radians has mass at least $2^{-n}$. If $g\in L^p$ were a density, Hölder's inequality on $I_n$ would give}%
{按弧度计的弧 $I_n=[0,b^{-n}]$ 质量至少为 $2^{-n}$。若有 $L^p$ 密度 $g$，由局部 Hölder 不等式，}
\[
 2^{-n}\le\|g\|_{L^p(I_n)} b^{-n(1-1/p)}
       \le\|g\|_{L^p(I_n)}2^{-n}.
\]
\Bi{But $\int_{I_n}|g|^p\to0$ by absolute continuity of the integral. This rules out equality in the threshold as well. Theorem~\ref{t:rad} gives an $L^1$ density.}%
{然而由积分的绝对连续性，$\int_{I_n}|g|^p\to0$。因此阈值取等的情形也被排除。定理~\ref{t:rad} 给出 $L^1$ 密度。}
\end{prf}

\subsection{\Bi{No upper semicontinuous version, even with infinite values}{允许无穷值仍无上半连续版本}}
\Bi{A finite upper semicontinuous function on a compact circle is bounded, so Proposition~\ref{p:lp} already excludes such a version. We now allow values in $[0,\infty]$. The stronger obstruction is local on every subarc of an interval.}%
{紧圆周上的有限值上半连续函数有界，因此命题~\ref{p:lp} 已排除这种版本。现在允许取值于 $[0,\infty]$。下述更强的障碍出现在一段弧内的每条开子弧上。}

\begin{thm}\label{t:usc}
\Bi{Let $\lambda$ be the uniform middle-thirds Cantor measure with digits $0,2$, and $\mu=\lambda\times\lambda$. There exists a dense $G_\delta$ subset of $O=(-11/10,-9/10)^2$ such that for every centre $o$ in it, the density of $(\pi_o)_*\mu$ is essentially unbounded on every nonempty open subarc of}%
{设 $\lambda$ 为以 $0,2$ 为数字的等权三分康托测度，$\mu=\lambda\times\lambda$。存在 $O=(-11/10,-9/10)^2$ 中的稠密 $G_\delta$ 子集，使其中每个中心 $o$ 对应的 $(\pi_o)_*\mu$ 的密度，在下列区间内每条非空开子弧上都不本质有界。}
\[
 I=(\arctan 1,\arctan(3/2)).
\]
\Bi{In particular no upper semicontinuous version exists even on $I$.}%
{因而即使只在 $I$ 上也不存在上半连续版本。}
\end{thm}

\begin{prf}
\Bi{For $(X,Y)\sim\mu$ let $\rho_t$ be the law of $Y-tX$. For $1\le t\le3/2$ its support is $[-t,1]$. In fact the four maps $x\mapsto(x+d)/3$ have ordered digits $-2t,2-2t,0,2$ with successive gaps at most $2\le 1+t$. Their images of $[-t,1]$ cover it and have the required extreme endpoints. The support is the unique nonempty compact invariant set by contraction.}%
{对 $(X,Y)\sim\mu$，记 $\rho_t$ 为 $Y-tX$ 的律。若 $1\le t\le3/2$，它的支集为 $[-t,1]$。事实上四个映射 $x\mapsto(x+d)/3$ 的有序数字为 $-2t,2-2t,0,2$，相邻间距至多 $2\le1+t$。它们把 $[-t,1]$ 映成覆盖整个区间的子区间，两个极端端点也正好吻合。由压缩性，支集是唯一非空紧不变集。}

\Bi{At every rational $t=p/q$ in this range, with positive integer $p,q$, independence gives for $n\ge0$}%
{对该范围内每个有理数 $t=p/q$，其中 $p,q$ 是正整数，由独立性，当 $n\ge0$ 时，}
\begin{equation}\label{eq:res}
 |\widehat{\rho_t}(q3^n)|=|\widehat\lambda(q)\widehat\lambda(-p)|>0,
 \qquad
 |\widehat\lambda(a)|=\prod_{j\ge1}|\cos(2\pi a/3^j)|\quad(a\in\Z).
\end{equation}
\Bi{The first $n$ factors at frequency $3^n a$ have modulus one. A zero factor would require $4a$ to be an odd multiple of $3^j$. The losses in the tail are summable by $1-\cos x\le x^2/2$. The Riemann--Lebesgue lemma now excludes absolute continuity. Moreover every internal open interval contains a whole cylinder image, by choosing a coded point inside and refining. That image carries a positive multiple of an affine copy of $\rho_t$. Absolute continuity on the interval would imply absolute continuity of this copy by domination, a contradiction.}%
{频率为 $3^n a$ 时前 $n$ 个因子模长为一。某个因子为零将要求 $4a$ 是 $3^j$ 的奇数倍。由 $1-\cos x\le x^2/2$，尾部损失可求和。黎曼–勒贝格引理因而排除了绝对连续性。进一步，在支集内部任一开区间中取一个编码点并不断加细，就找到完全含于区间的一整个柱像。该柱像承载 $\rho_t$ 的仿射副本乘一个正常数。若在此区间上绝对连续，由测度的支配关系，该副本也绝对连续，矛盾。}

\Bi{There is also a direct proof of nonvanishing which avoids infinite products. Write $c(u)=\widehat{\rho_t}(u)$ and $e(v)=\exp(2\pi\ii v)$. Conditioning on the first pair of digits gives}%
{也可直接证明非零，无须用无限乘积。记 $c(u)=\widehat{\rho_t}(u)$ 和 $e(v)=\exp(2\pi\ii v)$，按第一对数字取条件期望得到}
\[
 c(3u)=\tfrac14(1+e(-2u))(1+e(2tu))c(u).
\]
\Bi{When $u=q/3^j$, both exponentials are roots of unity of odd order, so neither factor vanishes. Thus $c(q)=0$ would imply $c(q/3^j)=0$ for every $j$, contradicting continuity and $c(0)=1$. At $u=q3^j$ both exponentials equal one. This is the argument in the companion formal proof.}%
{当 $u=q/3^j$ 时，两指数值都是奇数阶单位根，两个括号都不为零。若 $c(q)=0$，则所有 $c(q/3^j)$ 都为零，与连续性及 $c(0)=1$ 矛盾。当 $u=q3^j$ 时，两指数值均为一。配套的形式证明采用这一论证。}

\Bi{For positive integers $l$ put}%
{对正整数 $l$，令}
\begin{equation}\label{eq:open}
 V_{t,l}=\bigcup_{0<r<1/l}
 \{w\in(-t,1):\rho_t((w-r,w+r))>lr\}.
\end{equation}
\Bi{It is open by lower semicontinuity of open-interval mass as the centre varies. If it missed an open interval $J\subset(-t,1)$, every sufficiently short interval centred in $J$ would have mass bounded by $l$ times its radius. Cover a null set in $J$ by intervals with arbitrarily small total length and recenter each at an intersection point, doubling its length. This would give absolute continuity on $J$. Thus $V_{t,l}$ is dense.}%
{开区间的质量随中心下半连续，故这是开集。若它漏掉开区间 $J\subset(-t,1)$，则以 $J$ 内点为中心的充分短区间质量都不超过 $l$ 倍半径。将 $J$ 内的零测集用总长任意小的区间覆盖，再将每个相交区间的中心移到交点并将长度加倍，便推出在 $J$ 上绝对连续。因此 $V_{t,l}$ 稠密。}

\Bi{The map $o\mapsto o_y-to_x$ takes $O$ continuously and openly into $(-t,1)$, since its values lie between $(9t-11)/10$ and $(11t-9)/10$. The preimages of the $V_{t,l}$ are open dense in $O$. Intersect over the countably many rational $t$ and positive integers $l$. Baire's theorem gives a dense $G_\delta$. For any $o$ in this intersection, $X-o_x>9/10$ and}%
{映射 $o\mapsto o_y-to_x$ 将 $O$ 连续且开地映入 $(-t,1)$，因为取值介于 $(9t-11)/10$ 和 $(11t-9)/10$ 之间。各 $V_{t,l}$ 的逆像在 $O$ 内开且稠密。对可数个有理数 $t$ 和正整数 $l$ 取交，由贝尔定理得到稠密 $G_\delta$ 集。对交集内任意 $o$，有 $X-o_x>9/10$，且}
\[
 |Y-tX-(o_y-to_x)|<r\ \Longrightarrow\
 \left|\arctan\frac{Y-o_y}{X-o_x}-\arctan t\right|<2r .
\]
\Bi{In any given open subarc choose $\arctan t$ in its interior with $t$ rational. For arbitrarily large $l$ the arc of radius $2r$ from \eqref{eq:open} lies inside that subarc and has mass exceeding $lr$. Its mass divided by length exceeds $l/4$. Since $s=\log 4/\log 3>1$, Theorem~\ref{t:rad} gives a density, and these ratios exclude any essential bound. An upper semicontinuous version finite at one point of $I$ would be bounded above near that point. It would therefore have to be infinite throughout $I$, violating integrability.}%
{给定开子弧，取有理数 $t$ 使 $\arctan t$ 在弧内。对任意充分大的 $l$，由 \eqref{eq:open} 取得半径 $2r$ 的弧落在此子弧中，质量超过 $lr$，质量除以弧长超过 $l/4$。由于 $s=\log4/\log3>1$，定理~\ref{t:rad} 给出密度，而上述比值排除任何本质上界。若上半连续版本在 $I$ 内一点有限，则在其邻域有上界。因此它只能在整个 $I$ 上取无穷大，与可积性矛盾。}
\end{prf}

\section{\Bi{Scope and verification}{范围与验证}}
\Bi{The proof of absolute continuity gives no conclusion here in dimension three or higher. It also leaves open, within this argument, whether for every fixed measure and fixed external observer there is some $p>1$ for which the angular density belongs to $L^p$. Proposition~\ref{p:lp} changes the measure with $p$. The specific dense $G_\delta$ constructed in Theorem~\ref{t:usc} has area zero. Already for $t=1$, membership forces the upper symmetric density of $\rho_1$ at $o_y-o_x$ to be infinite. The differentiation theorem for finite measures makes the set of these differences length zero, and Fubini gives area zero. This argument concerns the constructed subset only.}%
{这里的绝对连续性证明没有给出三维或更高维的结论。对每个固定测度和固定外部观察点，能否选到某个 $p>1$ 使角度密度属于 $L^p$，本文的论证也未解决。命题~\ref{p:lp} 允许测度随 $p$ 变化。定理~\ref{t:usc} 中构造的稠密 $G_\delta$ 集面积为零。仅取 $t=1$，入集就要求 $\rho_1$ 在 $o_y-o_x$ 处的对称上密度为无穷。由有限测度微分定理，这样的差值组成的集合长度为零，富比尼定理遂给出面积为零。此论证只针对所构造的子集。}

\Bi{No numerical search or floating-point calculation enters the proofs. The companion Lean module \code{ExactResults.Angular} constructs the probability law of the angle in radians. Its theorems \code{base_nine} and \code{no_uniform_exponent} prove the obstruction and the logarithmic dimension inequalities in Proposition~\ref{p:lp}. The module \code{ExactResults.Endpoint} adds the equality case by local integration. The modules \code{DigitPlane} and \code{CantorFourier} in the same namespace prove non-absolute continuity of the rational line projections in \eqref{eq:res}. \code{LinearMass} and \code{Observers} establish the concentration argument, the nonempty dense $G_\delta$ and the obstruction to upper semicontinuity on the radian interval. The identification of the digit-count dimension with the dimension of a planar measure and the arc length chart are mathematical arguments here. The projection and slicing theorems, including the external dimension formulas, are not certified by these modules.}%
{证明不依赖数值搜索或浮点计算。配套 Lean 模块 \code{ExactResults.Angular} 构造以弧度计的角度概率律。其中 \code{base_nine} 和 \code{no_uniform_exponent} 证明命题~\ref{p:lp} 的不可积障碍及对数维数不等式。\code{ExactResults.Endpoint} 通过局部积分补入临界等号。同一命名空间的 \code{DigitPlane} 和 \code{CantorFourier} 证明了 \eqref{eq:res} 中有理斜率线性像不绝对连续。\code{LinearMass} 和 \code{Observers} 证明局部质量集中、非空稠密 $G_\delta$ 集的存在性和弧度区间上的上半连续性障碍。数字计数维数与平面测度维数的对应、弧长坐标的换算在本文中以数学论证给出。这些模块尚未验证投影及切片定理，也未验证所引外部维数公式。}
\Disclosure
\begin{sources}
\bibitem{ARW1} Amir Algom, Federico Rodriguez Hertz, and Zhiren Wang. Smooth projections of self-similar measures.
Preprint (2026). \RefArxiv{2607.15635v1}.
\bibitem{ARW2} Amir Algom, Federico Rodriguez Hertz, and Zhiren Wang. Absolutely continuous convolutions and projections of fractal measures.
Preprint (2026). \RefArxiv{2609.36035v1}.
\bibitem{BY} Amlan Banaji and Han Yu. Fourier transform of nonlinear images of self-similar measures: quantitative aspects.
\emph{Peking Mathematical Journal} (2026). \DOI{10.1007/s42543-026-00134-5}. \RefArxiv{2503.07508v3}.
\bibitem{JS1} Xiong Jin and Tuomas Sahlsten. Absolute continuity of projections and dimension conservation for self-similar sets and measures.
Preprint (2026). \RefArxiv{2609.29301v2}.
\bibitem{JS2} Xiong Jin and Tuomas Sahlsten. Diophantine conditions for absolute continuity of projections for self-similar measures.
Preprint (2026). \RefArxiv{2611.12607v1}.
\bibitem{Miwa} Yuuki Miwa. A thickness boundary and modular obstructions for two-set radial projections.
Preprint (2026). \RefArxiv{2609.03400v1}.
\bibitem{Rap} Ariel Rapaport. On self-similar measures with absolutely continuous projections and dimension conservation in each direction.
\emph{Ergodic Theory and Dynamical Systems} \textbf{40} (2020), 3438–3456. \DOI{10.1017/etds.2019.39}. \RefArxiv{1809.09923v1}.
\bibitem{Sh} Pablo Shmerkin. On Furstenberg's intersection conjecture, self-similar measures, and the $L^q$ norms of convolutions.
\emph{Annals of Mathematics} \textbf{189} (2019), 319–391. \DOI{10.4007/annals.2019.189.2.1}. \RefArxiv{1609.07802v3}.
\bibitem{SS} Pablo Shmerkin and Boris Solomyak. Absolute continuity of self-similar measures, their projections and convolutions.
\emph{Transactions of the American Mathematical Society} \textbf{368} (2016), 5125–5151. \DOI{10.1090/tran6696}. \RefArxiv{1406.0204v1}.
\bibitem{YuET} Han Yu. Fractal projections with an application in number theory.
\emph{Ergodic Theory and Dynamical Systems} \textbf{43} (2023), 1760–1784. \DOI{10.1017/etds.2022.2}. \RefArxiv{2004.05924}.
\bibitem{Yu23} Han Yu. On the absolute continuity of radial and linear projections of missing digits measures.
Preprint (2023). \RefArxiv{2309.01298v1}.
\end{sources}
\end{document}
