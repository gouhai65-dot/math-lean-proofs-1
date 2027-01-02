\def\VersionDate{2027-01-02}
\def\PaperName{A sharp remainder for zeros of exponential polynomials in a single critical strip}
\def\DisplayTitle{A sharp remainder for zeros of exponential\\polynomials in a single critical strip}
\def\ShortName{Zeros in a single critical strip}
\def\FieldName{COMPLEX ANALYSIS}

\begin{document}
\Front{We count zeros with multiplicities up to radius $R$ around one critical ray of an exponential polynomial of degree $q$. If the lower exponents in each leading group have degree at most $q-p$, the unintegrated count has remainder $O(R^{q-p})$. This order is optimal for every $1\le p\le q$. We control the net argument on transition arcs by uniform finiteness in an o-minimal structure. A separate comparison around zeros of multipliers then transfers the count from a fixed sector to the shrinking strip.}{exponential polynomials, zero distribution, critical rays, argument principle\par
\smallskip\noindent{\emph{2020 Mathematics Subject Classification.}}\enspace 30C15, 30D10}

\section{Counting without integration}
Near a critical ray the term of largest modulus may change several times. Zeros of a multiplier may cause cancellations far from the ray. This note develops the analytic argument of the project preprint \cite[Section 17]{AF} and gives a simpler boundary example. No transcendence hypothesis is used. All counts include multiplicity. Changing the fixed inner circle affects the count by $O(1)$.
In an exterior domain let
\begin{equation}\label{eq:strips}
 G(z)=\sum_{j=1}^m e^{a_jz^q}A_j(z),\qquad
 A_j(z)=\sum_\nu b_{j\nu}(z)e^{Q_{j\nu}(z)},\quad
 \deg Q_{j\nu}\le d=q-p,\quad 1\le p\le q .
\end{equation}
Here $q,p$ are integers, the $m\ge2$ complex numbers $a_j$ are distinct, the $b_{j\nu}$ are nonzero meromorphic germs at infinity, and each inner sum is finite and nonempty. Within each sum the polynomials are distinct modulo constants. In particular, if $d=0$, each $A_j$ is a single nonzero meromorphic germ after the constant exponential factor is absorbed into its coefficient. Shrink the domain so that all coefficients are finite and nonzero. We count up to $|z|\le R$ from a fixed large inner circle. An angle $\theta_*$ is critical if the maximum of $\Re(a_je^{\ii q\theta_*})$ is attained at least twice. Let $a_-,a_+$ be the maximizers just before and just after it, in increasing angular order. For angular distance modulo $2\pi$ put
\[
 \Lambda_p(\theta_*,c)=
 \{z=r e^{\ii\theta}:r>1,\ \operatorname{dist}(\theta,\theta_*)<c r^{-p}\log r\}.
\]

\begin{thm}\label{th:strip}
For each critical angle, with $c$ sufficiently large,
\begin{align}
 n(R,\Lambda_p(\theta_*,c))&=\frac{|a_--a_+|}{2\pi}R^q+O(R^{q-p}),\label{eq:strip}\\
 n(R)&=\frac{q}{2\pi}\operatorname{per}(\operatorname{conv}\{a_j\})R^q
                                +O(R^{q-p}).\label{eq:round}
\end{align}
The exterior of all these strips contributes $O(R^{q-p})$. Count a segment's length twice in the perimeter. When $d>0$, any fixed $c>0$ works, and even half-width $C r^{-p}$ works for sufficiently large $C$. The remainder orders in \eqref{eq:strip} and \eqref{eq:round} are best possible for every $(q,p)$, already for exponential polynomials.
\end{thm}

The lower obstruction for $d>0$ was already pointed out in the discussion of Problem~2 in \cite[Example~3.4 and p.~17]{HITW}, using a product due to Steinmetz. We align the two zero rays to exhibit the contribution inside one prescribed strip for each pair $(q,p)$.

For polynomial $b_{j\nu}$, \eqref{eq:strip} answers Problem~2 of Heittokangas, Ishizaki, Tohge and Wen \cite[pp.~16--17, (3.10)]{HITW}, with the numbering of the preprint. Heittokangas and Wen \cite[Theorem~2.1, (2.4)]{HW} obtain $O(R^{q-p}(\log R)^{3+\eps})$ and discuss the anticipated scale. Their geometry uses conjugated frequencies, equivalently the real projection convention above. The question concerns the unintegrated count in one strip. A global integrated count with a small error does not suffice. For $q=1$ Dickson already gives a bounded remainder in individual logarithmic strips \cite[p.~299, (4)]{Dickson}. The classical degree-one results and examples giving the lower obstruction are discussed in \cite[\S\S2--3]{HITW}. We first give a stronger expansion for fixed sectors and for certain strips, then bound the error incurred in restricting a sector to a strip in general.

\section{Small values and net argument}
\begin{lem}\label{lem:small}
Let $T=\sum_{i=1}^k T_i$, $T_i=b_i e^{P_i}$, with nonzero meromorphic germs at infinity and polynomials of degree at most $h\ge1$ distinct modulo constants. Then $T$ is not identically zero, has $O(R^h)$ zeros up to radius $R$ in a fixed exterior domain, and for each fixed $B>h$ there exists $K$ such that
\begin{equation}\label{eq:localmin}
 |T(z)|\ge R^{-K}\max_i |T_i(z)|
 \qquad\big(|z|=R\gg1,\ \operatorname{dist}(z,T^{-1}(0))\ge R^{-B}\big).
\end{equation}
\end{lem}
\begin{prf}
With current coefficients $\tilde b_i$, eliminate term $j$ by the monic operator $\partial_z-P'_j-\tilde b'_j/\tilde b_j$. Each other coefficient acquires the factor
\[
          (P_i-P_j)' +\tilde b'_i/\tilde b_i-\tilde b'_j/\tilde b_j .
\]
It is a nonzero meromorphic germ, since the logarithmic derivatives are $O(1/z)$. Leaving any one term to the end proves nonvanishing. For the global bound the mean $\log |T|$ on circles has slope in $\log R$ equal to the inner winding number plus the intervening zero count, by the argument principle. Its upper bound is $O(R^h)$, and its lower bound is $-O(1+\log R)$ by the fixed inner slope. Compare $R$ and $2R$.

Eliminate the last term as well. In the resulting order-$k$ equation the coefficient of $\partial_z^j$ is $O(R^{(k-j)(h-1)})$ on comparable radii, by composition and differentiation of meromorphic germs. At $|z|=R$ put
\[
    \delta=R^{1-h},\qquad M=\max_{0\le j<k}\delta^j|T^{(j)}(z)|,\qquad
    g(u)=T(z+\delta u)/M .
\]
Leaving term $i$ last gives $M\ge R^{-C}|T_i(z)|$. Indeed the partial operator has coefficients of polynomial growth, and the final multiplier of $T_i$ is meromorphic and nonzero at the level of germs, with reciprocal of polynomial growth. In the scaled equation all coefficients are bounded on $|u|\le 4$. Its initial jet has maximum norm one. The first-order system and Gronwall's inequality make these functions a normal family with no identically zero limit.

Consequently $|g(0)|$ is bounded below by a positive constant times a fixed power of the smaller of one and the distance to the nearest zero in $|u|\le 2$ (take one when there is none). Indeed, along a convergent subsequence choose a zero-free limit circle of radius between one and two. Rouché bounds the number of zeros within it. Divide them out and use the maximum principle on the reciprocal, since on this circle the factors are bounded above and the function is bounded away from zero. A contradiction sequence gives the uniform assertion. The distance in the $u$ coordinate is at least $R^{-B}/\delta$ under the stated hypothesis.
\end{prf}

\section{The contribution of a circular arc}
\begin{thm}\label{th:poly}
Expand \eqref{eq:strips} to $\sum b_i e^{P_i}$. For each difference $D=P_i-P_j$ of degree $e$, mark all angles where $\Re(\operatorname{lc}(D)e^{\ii e\theta})=0$. Consider any of the following regions.
\begin{enumerate}
\item The full exterior domain or a fixed sector with both boundary angles unmarked.
\item A strip $\Lambda_p(\theta_*,c)$ with $c$ large enough, provided every difference of degree $e<p$ has nonconstant real part on the central ray. The requirement is void for $p=1$.
\end{enumerate}
Then the count in the region is a real polynomial in $R$ of degree at most $q$, plus $O(1)$. The polynomial with constant term deleted is independent of the germs $b_i$. To compute it, on the outer arc record each change of maximizer of $\Re P_i$ at $z_s=Re^{\ii\theta_s}$ from $i_s^-$ to $i_s^+$ in increasing angular order, once even at a multiple tie. Keep all strictly positive powers of $R$ in
\begin{equation}\label{eq:changes}
             \frac1{2\pi}\sum_s \Im (P_{i_s^-}-P_{i_s^+})(z_s).
\end{equation}
\end{thm}
\begin{prf}
Take $B>2q+1$. In each interval of length $R^{1-q}$ immediately above or below $R$, choose a radius whose circle stays at distance at least the radius to power $-B$ from all zeros of all nonempty subsums. This is possible by Lemma~\ref{lem:small}, since the lost length is $O(R^{q-B})$. For now write $R$ for such a good radius. Put $F_i(\theta)=\Re P_i(Re^{\ii\theta})$. On any arc of angular length at most $2\pi$ let $i_0$ maximize $F_i$ and put
\[
          J=\{i:F_{i_0}-F_i\le L\log R\}.
\]
Cut into $O(1)$ intervals on which $i_0,J$ are fixed. Indeed pairwise differences and their shifts by the threshold are nonconstant trigonometric polynomials of bounded degree. Choose $L$ larger than the common $K$ of \eqref{eq:localmin} for all subsums plus a bound for the polynomial growth exponents of all coefficient ratios plus two. The modulus of the sum over $J$ then exceeds twice the sum of the moduli of the discarded terms. Replacing $G$ by it costs $O(1)$ in net argument change, since the quotient lies in a disk centred at one that excludes the origin.

Factor out $e^{P_{i_0}}$. For $i\in J\setminus\{i_0\}$ put $D=P_i-P_{i_0}$, $e=\deg D$. On the interval $|\Re D|\le L\log R$ so its length is $O(R^{-e}\log R)$, by the simple zeros of the limiting projection and convergence in $C^1$ after division by $R^e$. But
\[
     \partial_\theta\Im D(Re^{\ii\theta})=\Re(zD'(z))
                      = e\Re D(z)+O(R^{e-1}).
\]
Thus the oscillation of each relative imaginary phase on the whole interval is $O(R^{-e}\log^2 R+R^{-1}\log R)=o(1)$. This avoids a loss proportional to the number of short arcs in a logarithmic transition zone.

Translate the arc by an integral multiple of $2\pi$ into $[0,4\pi]$. Subtract one constant multiple of $2\pi$ from each such phase so that the resulting arguments stay in $[-4,4]$. On a piece $I$ set $D_i=P_i-P_{i_0}$ and write the normalized sum as
\[
 \sum_{i\in J}\frac{b_i(z)}{b_{i_0}(z)}
  \exp(\Re D_i(z))\,\exp\!\bigl(\ii(\Im D_i(z)-2\pi k_i)\bigr),
 \qquad z=R e^{\ii\theta}.
\]
Here $k_i\in\Z$ is constant on $I$, since $\operatorname{osc}_I\Im D_i=o(1)$. The factor $b_{i_0}(z)$ removed in this normalization has bounded net argument change on $I$: it is a power of $z$ times a unit at infinity. The normalized sum belongs to a fixed definable family in $\R_{\rm an,\exp}$, treating the subtracted constants, the radius and the interval endpoints as real parameters. Indeed the germs are powers times restricted analytic functions of $1/z$, and sines and cosines now have bounded arguments. The uniform component bound \cite{DMM,KPS} bounds the number of sign intervals of its imaginary part. On each the net argument change of the nonvanishing sum is bounded by $\pi$, also when the imaginary part is identically zero. This includes the singleton case. We have proved, differentiating at a fixed index before evaluation,
\begin{equation}\label{eq:arcarg}
   \Delta_I\arg G=
       \int_I\left.\partial_\theta\Im P_i(Re^{\ii\theta})
                       \right|_{i=i_0(\theta)}\dd\theta+O(1).
\end{equation}

On an unmarked ray every real difference has fixed sign and grows in modulus at least as a positive power. On a moving boundary the only additional case is a marked center for a particular $D$. There
\[
 \Re D(re^{\ii(\theta_*\pm cr^{-p}\log r)})
 =\Re D(re^{\ii\theta_*})\ \pm c\kappa r^{e-p}\log r
                  +o(r^{e-p}\log r),
 \qquad \kappa=\Re(\ii e\operatorname{lc}(D)e^{\ii e\theta_*})\ne0.
\]
Either a nonconstant polynomial term of degree greater than $e-p$ prevails, or $e\ge p$ and the logarithmic term prevails. Hence for large $c$ the boundary has one fixed maximizer dominating the other terms even with the meromorphic factors. The latter change argument by $O(1)$ along the boundary, by their Laurent forms. On traversing both boundaries their leading exponential phases cancel the endpoint terms of \eqref{eq:arcarg}. Cut a full circle in an unmarked direction. With a fixed zero-free inner arc the argument principle yields \eqref{eq:changes} up to $O(1)$.

Finally $u^e\Re D(u^{-1}e^{\ii\theta})$ is real analytic near $u=0$ and all its angular zeros there are simple. Thus all possible switches lie on finitely many real analytic branches in $u=1/R$. Merge identical germs. The order and intervening winners stabilize. A moving strip takes exactly the branches at angular distance $O(u^p)$ from its center. Expression \eqref{eq:changes} has a convergent Laurent expansion, so the positive powers give the asserted polynomial. Its variation over distances $R^{1-q}$ is bounded. Squeeze an arbitrary radius between the two good radii by monotonicity.
\end{prf}

\section{From sectors to shrinking strips}
\begin{prf}[Proof of Theorem~\ref{th:strip}]
Choose a small fixed sector around one critical ray with unmarked boundary angles and no other critical ray. Write $\Theta$ for the set of critical angles. The gap between the two largest distinct-index projections of the leading frequencies is at least $c_0\operatorname{dist}(\theta,\Theta)$, by simplicity of pairwise projection zeros and compactness. In \eqref{eq:changes} any switch of leading frequency is therefore within $O(R^{-p})$ of $\theta_*$. A switch internal to a leading group contributes $O(R^d)$. There are boundedly many switches, so in all leading terms one can replace $\theta_s$ by $\theta_*$ at total cost $O(R^d)$. The sum telescopes to
\[
 \frac{R^q}{2\pi}\Im\big((a_--a_+)e^{\ii q\theta_*}\big)+O(R^d)
       =\frac{R^q}{2\pi}|a_--a_+|+O(R^d).
\]
The sign follows from the decreasing real difference through the switch. The same proof on the full circle gives \eqref{eq:round} since every edge supplies $q$ switches.

If $d=0$, the ratios of the meromorphic coefficients grow at most polynomially, so outside the stated strips one term dominates the sum of all the others in modulus for sufficiently large $c$. Let $d>0$. By Lemma~\ref{lem:small} applied to the $A_j$, for fixed $B>2q+1$ one has $e^{-K r^d}\le|A_j(z)|\le e^{K r^d}$ away from the $r^{-B}$ neighborhoods of their zeros, $r=|z|$. Thus, outside those neighborhoods, if the angular distance to $\Theta$ is at least $C_0 r^{-p}$ for sufficiently large $C_0$, the leading term with its multiplier exceeds the sum of the moduli of the rest.

In $R\le r\le 2R$, cover the exceptional neighborhoods by disks of common radius $D R^{-B}$ centered at multiplier zeros of moduli between $R/2$ and $3R$, choosing a generic $2^B<D<2^{B+1}$. Each component of the union has diameter $O(R^{d-B})=o(R^{1-p})$. Any zero beyond angular distance $2C_0 r^{-p}$ lies in such a component, and the entire component remains beyond $C_0|z|^{-p}$. Its leading index is fixed. On all boundary arcs, including those of holes, the dominance inequality applies. By Rouché the component contributes exactly the number of zeros of its leading multiplier there. Summing gives $O(R^d)$, and summing dyadically preserves this order since $d>0$. This transfers the sector count to the strip. The same error bound holds for either convention on the boundary.

For the sharpness illustration with $d>0$ we adapt the product in \cite[Example~3.4]{HITW}. Take $(e^{z^q}-1)(e^{\omega z^d}-1)$, $\theta_*=\pi/(2q)$, $\omega=e^{\ii(\pi/2-d\theta_*)}$. On this strip the two factors contribute $\lfloor R^q/(2\pi)\rfloor$ and $\lfloor R^d/(2\pi)\rfloor$ up to fixed inner counts. For $d=0$, the step function from $e^{z^q}-1$ alone rules out $o(1)$. The same examples work on full circles.
\end{prf}

\section{A boundary example}
The condition on the low-degree differences in Theorem~\ref{th:poly} cannot simply be omitted. Here is a short example derived during the AI-assisted revision. The construction in \cite[Proposition 17.5]{AF} concerns a different multiplier. Let $q=3$, $p=2$, $\theta_*=0$, $\alpha=\sqrt2$ and
\[
 G(z)=(e^{\ii z^3}-1)H(z),\qquad H(z)=2-e^{\ii z}-e^{\ii\alpha z}.
\]
In $\Lambda_2(0,c)$ for any fixed $c>0$, the first factor contributes $R^3/(2\pi)+O(1)$ zeros. The second factor contributes
\[
 n_H(R,\Lambda_2(0,c))\sim
 \frac{\sqrt{c(1+\alpha)^3}}{\pi^2}\sqrt{R\log R}.
\]
Thus no polynomial approximates the total count to within $O(1)$.

At zeros of $H$ tending to infinity in the strip we have $\Im z=o(1)$. Both exponentials have moduli tending to one and their sum is two, so each tends to one. Write $z=2\pi n+w$ with $w=o(1)$ and $t=2\pi(n\alpha-m)=o(1)$ for integers $n,m$. By the analytic implicit function theorem,
\[
 2-e^{\ii w}-e^{\ii\alpha w+\ii t}=0
 \quad\Longleftrightarrow\quad w=w(t)=-\frac{t}{1+\alpha}-\frac{\ii t^2}{(1+\alpha)^3}+O(t^3)
\]
locally at $(0,0)$. The derivative in $w$ is $-\ii(1+\alpha)$, and substitution gives the two coefficients. Each sufficiently large admissible $n$ contributes one simple zero. Its modulus is $2\pi n+O(|t|)$ and its angular distance from the ray is asymptotic to $t^2/(2\pi n(1+\alpha)^3)$. Put
\[
 A=\sqrt{c(1+\alpha)^3/(8\pi^3)},\qquad
 g(x)=\sqrt{(\log x)/x},\qquad N=\lfloor R/(2\pi)\rfloor .
\]
For fixed $0<\varepsilon<1$ and all large $n$, the condition $\|n\alpha\|<(1-\varepsilon)Ag(n)$ suffices for membership in the strip and $\|n\alpha\|<(1+\varepsilon)Ag(n)$ is necessary. Here $\|\cdot\|$ denotes distance to the nearest integer. Replacing the radial cutoff by $n\le N$ costs $O(1)$.

For any interval $I$ in $\R/\Z$, a block of $M$ successive indices contains $M|I|+O(\log(2M))$ visits of $n\alpha\bmod 1$ to $I$. For a convergent denominator $h$ of $\sqrt2=[1;2,2,\ldots]$, replace the step on a block of length $h$ by the corresponding convergent, preserving the starting point. Each point moves by less than $1/h$ relative to a translated regular grid, giving bounded error. Decomposing $M$ greedily into convergent denominators takes $O(\log(2M))$ blocks since successive denominators have ratios between two and three.

For $B>0$ split $3\le n\le N$ at successive powers of a fixed $\lambda>1$. On each block the maximum and minimum of $g$ differ by a factor at most $\sqrt\lambda$. Apply the interval estimate at both radii $B\min g$ and $B\max g$, ignoring finitely many initial blocks. The total error is $O_\lambda(\log^2 N)$. Letting $N\to\infty$ and then $\lambda\downarrow1$ gives
\[
 \#\{3\le n\le N:\|n\alpha\|<Bg(n)\}
 \sim 2B\sum_{n=3}^N g(n)\sim4B\sqrt{N\log N},
\]
where the last step follows by integral comparison. Taking $B=(1\pm\varepsilon)A$ and letting $\varepsilon\downarrow0$ gives the stated constant.

The constants in our estimates may depend on the functions and region. No uniformity as frequencies coalesce is asserted. The count requires multiplicity, as $(e^{z^q}-1)^2$ illustrates. All arguments here are written proofs. The earlier Lean development does not formalize this count.
\Disclosure
\clearpage\begin{sources}
\bibitem{AF} Arithmetic and Fractals.
Independence over Liouvillian numbers and the cost of exponential systems.
\href{https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.15.0/papers/liouvillian/en.pdf}{Project preprint, version 0.15.0}, 29 December 2026.
\bibitem{Dickson}
D. G. Dickson.
Asymptotic distribution of zeros of exponential sums.
\emph{Publicationes Mathematicae Debrecen} \textbf{11}, no.~1-4 (1964), 297--300.
\DOI{10.5486/PMD.1964.11.1-4.33}.
\href{https://publi.math.unideb.hu/paper/2944/download/10_5486_PMD_1964_11_1-4_33.pdf}{{\refital Source}}.
\bibitem{HITW}
Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen.
Value distribution of exponential polynomials and their role in the theories of complex differential equations and oscillation theory.
\emph{Bulletin of the London Mathematical Society} \textbf{55}, no.~1 (2023), 1--77.
\DOI{10.1112/blms.12719}.
\RefArxiv{2202.01574v2}.
\bibitem{HW}
Janne Heittokangas, Zhi-Tao Wen.
Generalization of {Pólya}'s zero distribution theory for exponential polynomials, and sharp results for asymptotic growth.
\emph{Computational Methods and Function Theory} \textbf{21} (2021), 245--270.
\DOI{10.1007/s40315-020-00336-7}.
\RefArxiv{1905.08919v2}.
\bibitem{KPS}
Julia F. Knight, Anand Pillay, Charles Steinhorn.
Definable sets in ordered structures. {II}.
\emph{Transactions of the American Mathematical Society} \textbf{295}, no.~2 (1986), 593--605.
\DOI{10.1090/S0002-9947-1986-0833698-1}.
\bibitem{DMM}
Lou van den Dries, Angus Macintyre, David Marker.
The elementary theory of restricted analytic fields with exponentiation.
\emph{Annals of Mathematics} \textbf{140}, no.~1 (1994), 183--205.
\DOI{10.2307/2118545}.
\end{sources}
\end{document}
