\def\VersionDate{2027-01-02}
\def\PaperName{Unbounded angular densities of planar digit measures}
\def\ShortName{Unbounded angular densities}
\def\FieldName{GEOMETRIC MEASURE THEORY}
\def\DisplayTitle{Unbounded angular densities\\of planar digit measures}
\newcommand{\distZ}[1]{\lVert #1\rVert_{\R/\Z}}
\newcommand{\Obs}{\mathcal O}
\newcommand{\good}{\mathcal G}
\begin{document}
\Front{For any prescribed finite $p>1$ we construct a planar measure with independent uniform digits whose radial projections have $L^p$ densities at every centre. Nevertheless, for a dense $G_\delta$ set of area zero in a fixed open square outside the support, the density is essentially unbounded on each open subarc of a fixed interval. This rules out even extended-valued upper semicontinuous versions. The measures can have dimension arbitrarily close to two, and the same centres work for all sufficiently large odd bases. The proof combines rational linear projections with an integrated Fourier estimate. A different alphabet gives an obstruction to $L^p$ integrability including the critical exponent.}{radial projections, missing digits, Cantor measures, upper semicontinuity\par
\smallskip\noindent{\emph{2020 Mathematics Subject Classification.}}\enspace 28A80, 28A78, 42B10}

\section{High integrability without local boundedness}
Given a finite measure $\mu$ on $\R^2$ and $o\in\R^2$ with $\mu(\{o\})=0$, write $\nu_o$ for its image under $z\mapsto(z-o)/|z-o|$. We use arc length on the unit circle, identified locally with Lebesgue measure in radians. A density is a nonnegative function representing this measure by integration.

Yu \cite[Conjecture 1.3]{Yu} asks whether missing-digit measures of dimension greater than one in the plane have absolutely continuous radial projections from every external centre. The stronger questions ask for $L^2$, all finite $L^p$ with $p>1$, and upper semicontinuity. We study the distinction between these regularity requirements.

For an odd integer $b\ge3$ let $m=(b+1)/2$. Let $\lambda_b$ be the law of $\sum_{j\ge1}D_j b^{-j}$ for independent $D_j$ uniform on $\{0,2,\ldots,b-1\}$. Set
\[
 \mu_b=\lambda_b\times\lambda_b,\qquad
 \Obs=(-11/10,-9/10)^2,\qquad I=(\arctan 1,\arctan(3/2)).
\]
Write $\nu_{b,o}$ for the angular law of $\mu_b$. Put $\eta_b=2\log(4+2\log b)/\log b$.

\begin{thm}\label{th:main}
The measure $\mu_b$ has Hausdorff dimension $2\log m/\log b>1$, tending to two.

(i) If $1<p<\infty$ and $\eta_b<1/p$, every $\nu_{b,o}$ has a density $g_{b,o}\in L^p(S^1)$, including at centres in the support. As a map into $L^p$, $o\mapsto g_{b,o}$ is locally H\"older continuous of each order $0<\sigma<1/p-\eta_b$.

(ii) There is a dense $G_\delta$ subset $\good$ of $\Obs$, of area zero, such that for every $o\in\good$, every odd $b\ge3$ and every nonempty open subinterval $J\subset I$,
\begin{equation}\label{eq:ratio}
 \sup_{u<v,\ (u,v)\subset J}
 \frac{\nu_{b,o}((u,v))}{v-u}=\infty .
\end{equation}
Consequently every density, when one exists, is essentially unbounded on each such $J$. No upper semicontinuous density on $I$ exists, even allowing the value $+\infty$.
\end{thm}

For the dimension assertion, each level-$n$ square has side $b^{-n}$ and mass $m^{-2n}$. A ball of radius $b^{-n}$ meets a bounded number of grid squares, and the square containing a given support point fits in the ball about that point of radius $2b^{-n}$. Thus ball masses are comparable to radius raised to $2\log m/\log b$, with constants depending on $b$. Covering any positive-mass set by balls gives the lower dimension bound, while the level squares give the upper bound. Finally $m^2>b$.

Since $\eta_b\to0$, the two conclusions apply together for any fixed finite $p>1$ and all sufficiently large odd $b$. The base may depend on $p$. Yu's Fourier criterion \cite[Theorem 2.1]{Yu} gives $L^p$ bounds for integer $p>1$ at external centres under a Fourier $\ell^1$ dimension hypothesis. We retain the radial Jacobian in the Fourier argument to treat all centres and to estimate changes of centre.

\section{A Fourier estimate uniform on bounded sets of centres}
Use $\widehat\mu(\xi)=\int\exp(-2\pi\ii x\cdot\xi)\dd\mu(x)$.

\begin{lem}\label{le:angular}
Let $\mu$ be a compactly supported atomless probability on $\R^2$ and suppose
\begin{equation}\label{eq:growth}
 \int_{|\xi|\le R}|\widehat\mu(\xi)|\dd\xi\ll R^\eta\quad (R\ge1),
 \qquad 0\le\eta<1/p,\quad 1<p<\infty .
\end{equation}
Then the conclusions in Theorem~\ref{th:main}(i) hold for $\mu$ with $\eta$ in place of $\eta_b$.
\end{lem}
\begin{prf}
Restrict $o$ to a bounded set. Smooth $\mu$ by convolution with $\phi_\eps=\eps^{-2}\phi(\cdot/\eps)$, where $\phi$ is a smooth probability density supported in the unit disk and $0<\eps<1$. Take a smooth compactly supported function $\chi$ on $\R$ equal to one at all possible distances from these centres to the smoothed supports. Write $h(r)=\max(r,0)\chi(r)$. Its second distributional derivative is a finite measure, so $|\widehat h(t)|\ll(1+|t|)^{-2}$ by two integrations by parts.

For $\omega\in S^1$, polar coordinates and Fourier inversion give the angular density of the smoothing as
\begin{align*}
 g_{o,\eps}(\omega)
 &=\int_\R h(r)(\mu*\phi_\eps)(o+r\omega)\dd r\\
 &=\int_{\R^2}\ee^{2\pi\ii o\cdot\xi}
 \widehat\mu(\xi)\widehat\phi(\eps\xi)\widehat h(-\omega\cdot\xi)\dd\xi .
\end{align*}
For fixed $\eps$ this interchange follows from rapid decay of $\widehat\phi$. Rotating $\xi$ to the first axis gives
\[
 \|\widehat h(-\omega\cdot\xi)\|_{L^p_\omega}
 \ll (1+|\xi|)^{-1/p}.
\]
Indeed, $|\cos\theta|$ is comparable to distance from its zero set on the circle, and $\int_0^\pi(1+|\xi|u)^{-2p}\dd u\ll(1+|\xi|)^{-1}$. For $0\le\sigma<1/p-\eta$, summing \eqref{eq:growth} on dyadic annuli gives
\[
 \int_{\R^2}|\widehat\mu(\xi)|(1+|\xi|)^{\sigma-1/p}\dd\xi<\infty .
\]
By Minkowski's inequality and dominated convergence, $g_{o,\eps}$ converges in $L^p$ to the integral with $\widehat\phi(\eps\xi)$ replaced by one. This limit represents $\nu_o$, since for a continuous test function on the circle we may integrate its value in the direction of $x+\eps y-o$ against $\dd\mu(x)\phi(y)\dd y$ and pass to the limit away from the null set $x=o$. In the limiting Fourier integral the difference of the two phase factors at $o,o'$ is $O(|o-o'|^\sigma|\xi|^\sigma)$ for $\sigma>0$. The same estimate gives the asserted H\"older continuity.
\end{prf}

\begin{prf}[Proof of Theorem~\ref{th:main}(i)]
For the digit factor $A$ and distance $\distZ{x}$ to the nearest integer, geometric summation gives
\[
 A(x)=\frac1m\sum_{d=0}^{m-1}\ee^{-4\pi\ii d x},\qquad
 |A(x)|\le\min\{1,(2m\distZ{2x})^{-1}\},
\]
with the reciprocal interpreted as infinite at zero. For any $x$, the numbers $2(x+j)/b$ modulo one, $0\le j<b$, form a shifted $b$-point grid since $b$ is odd. At most two have distance to an integer in each half-open interval $[k/b,(k+1)/b)$. When $k\ge1$ the bound is at most $1/k$ as $2m>b$. Thus
\[
 \sup_x\sum_{j=0}^{b-1}|A((x+j)/b)|\le 2+2\sum_{k=1}^b k^{-1}
 \le 4+2\log b=:C_b.
\]
Write $P_n(t)=\prod_{j=1}^n|A(b^{-j}t)|$, with $P_0=1$. Independence gives $|\widehat\lambda_b(t)|\le P_n(t)$. Since $P_{n-1}$ has period $b^{n-1}$, splitting the integral into $b$ equal pieces yields
\[
 \int_0^{b^n} P_n(t)\dd t
 =\int_0^{b^{n-1}} P_{n-1}(t)
 \sum_{j=0}^{b-1}|A((t/b^{n-1}+j)/b)|\dd t\le C_b^n
\]
by induction. For $b^{n-1}<R\le b^n$ the integral of $|\widehat\mu_b|$ over the radius-$R$ disk is at most $4 C_b^{2n}\ll_b R^{\eta_b}$ by the product structure. Apply Lemma~\ref{le:angular}.
\end{prf}

\section{From line projections to observers}
Nazarov, Peres and Shmerkin \cite[Theorem 4.1]{NPS} obtain a dense $G_\delta$ of singular convolution parameters for certain pairs of Cantor measures with incommensurable contraction ratios. Here both ratios are $1/b$. We use elementary Fourier nondecay at rational slopes and vary the intercept through the observer.

\begin{lem}\label{le:line}
Let $(X,Y)$ have law $\mu_b$. For rational $1\le t\le3/2$, the law $\rho_{b,t}$ of $Y-tX$ has support $[-t,1]$ and fails to be absolutely continuous on every nonempty open subinterval of that support.
\end{lem}
\begin{prf}
The first digit pair gives contractions $u\mapsto (u+2i-2tj)/b$ with $0\le i,j<m$. Before dividing by $b$, for fixed $j$ the images of $[-t,1]$ overlap or touch, since $1+t\ge2$. Their union is $[-t-2tj,b-2tj]$. These intervals in turn overlap since $2t\le b+t$, and their union is $[-bt,b]$. Hence the contractions preserve $[-t,1]$ as their joint attractor. All digits have positive probability, so this is the support.

For $a\in\Z$ and $j\ge1$ the ratio $\ee^{-4\pi\ii a/b^j}$ of the geometric sum $A(a/b^j)$ has order dividing $b^j$. As $\gcd(m,b)=1$, this sum cannot vanish. Iterating $\widehat\lambda_b(u)=A(u/b)\widehat\lambda_b(u/b)$ and using continuity at zero therefore gives $\widehat\lambda_b(a)\ne0$. Write $t=u/v$ for positive integers $u,v$. At integral frequencies the same recursion yields
\[
 \widehat\rho_{b,t}(v b^n)
 =\widehat\lambda_b(v)\widehat\lambda_b(-u)\ne0\qquad(n\ge0).
\]
The Riemann--Lebesgue lemma excludes absolute continuity. Any open subinterval contains the image of the entire support under a finite word of contractions, by refining a coding of an interior point. The measure there dominates a positive multiple of this affine copy of the original law. Absolute continuity on the subinterval would imply absolute continuity of the original law.
\end{prf}

\begin{prf}[Proof of Theorem~\ref{th:main}(ii)]
For $l=1,2,\ldots$ define
\[
 V_{b,t,l}=\bigcup_{0<r<1/l}
 \{w\in(-t,1):\rho_{b,t}((w-r,w+r))>lr\}.
\]
Each set is open, by lower semicontinuity of open-interval mass under translation. It is dense in $(-t,1)$. Otherwise some open interval would contain no such centre $w$. Cover any null subset of this interval by intervals of arbitrarily small total length and individual length below $1/l$. Recentring each at a point of the subset it meets and taking its former length as radius gives an upper bound $l$ times the original total length for the mass. This contradicts Lemma~\ref{le:line}.

For $o=(o_x,o_y)$ put $w_t(o)=o_y-to_x$. On $\Obs$ this is an open continuous map into $(-t,1)$ since
\[
 -t < (9t-11)/10 < w_t(o) < (11t-9)/10 < 1.
\]
By Baire's theorem the intersection of $w_t^{-1}(V_{b,t,l})$ in $\Obs$ over all the odd bases, rational slopes in $[1,3/2]$ and positive integers $l$ is a dense $G_\delta$. Take this intersection as $\good$. Already $b=3,t=1$ forces infinite upper symmetric density of $\rho_{3,1}$ at $o_y-o_x$. By the differentiation theorem for finite measures this happens on a set of differences of length zero. Fubini's theorem gives area zero for $\good$.

Given $o\in\good$ and $J$ as in the statement, choose a rational $t$ with $\arctan t\in J$. Since $X-o_x>9/10$,
\[
 |Y-tX-w_t(o)|<r\quad\Longrightarrow\quad
 \left|\arctan\frac{Y-o_y}{X-o_x}-\arctan t\right|<2r.
\]
For all large $l$, the interval of radius $2r$ supplied by $V_{b,t,l}$ lies in $J$ and has angular mass greater than $lr$. Its mass-to-length ratio exceeds $l/4$, proving \eqref{eq:ratio}. Any upper semicontinuous density finite at one point would be bounded above on a neighbourhood of that point. It cannot be infinite throughout $I$, as the measure is finite.
\end{prf}

\section{Failure of integrability for a different alphabet}
The following construction excludes a prescribed finite exponent by concentrating mass along a ray.

\begin{prop}\label{pr:lp}
For odd $b\ge3$ use independent uniform coordinates with digits $\{0,\ldots,(b-1)/2\}$ and $\{0,1\}$ respectively, in base $b$. From $o=(-1,0)$ the angular law has no $L^p$ density if
\[
 1<p<\infty,\qquad 1-1/p\ge\log 2/\log b,
\]
so $b=9$ excludes $p=2$.
\end{prop}
\begin{prf}
There are $b+1$ digit pairs, so the dimension is $\log(b+1)/\log b>1$ by the same square count. When the first $n$ digits of the second coordinate vanish, $0\le Y\le b^{-n}/(b-1)$ and $0\le\arctan(Y/(1+X))\le b^{-n}$. Thus $J_n=[0,b^{-n}]$ has mass at least $2^{-n}$. An $L^p$ density $g$ would satisfy
\[
 2^{-n}\le\|g\|_{L^p(J_n)} b^{-n(1-1/p)}
 \le 2^{-n}\|g\|_{L^p(J_n)}.
\]
The local norm tends to zero by absolute continuity of the integral, a contradiction even at equality.
\end{prf}

\section{Relation to the earlier preprint and proof coverage}
The project preprint \cite[Section 6]{AF} contains Proposition~\ref{pr:lp} and the ternary obstruction in Theorem~\ref{th:main}(ii). Here the latter argument works simultaneously for all odd bases. Lemma~\ref{le:angular} and the digit estimate in Section~2 give a direct way to combine the obstruction with high integrability and continuity in the centre. No assertion of general absolute continuity is needed. These estimates leave open the optimal range of $p$ for an individual $\mu_b$.

The archived Lean sources cover the angular obstruction in Proposition~\ref{pr:lp}, including equality (\code{Angular}, \code{Endpoint}), and the ternary argument for unboundedness, upper semicontinuity and area zero (\code{DigitPlane}, \code{CantorFourier}, \code{LinearMass}, \code{Observers}, \code{NullObservers}). The dimension and arc length identifications, the Fourier estimates in Section~2 and the extension to all odd bases have written proofs here.
\Disclosure
\begin{sources}
\bibitem{AF} Arithmetic and Fractals. Nonlinear images and slices of planar digit measures. Project preprint, version 0.1.0 (2026), Sections 6--7.
\bibitem{NPS} Fedor Nazarov, Yuval Peres, and Pablo Shmerkin. Convolutions of Cantor measures without resonance. \emph{Israel Journal of Mathematics} \textbf{187} (2012), 93--116. \RefArxiv{0905.3850v1}.
\bibitem{Yu} Han Yu. On the absolute continuity of radial and linear projections of missing digits measures. Preprint (2023). \RefArxiv{2309.01298v1}.
\end{sources}
\end{document}
