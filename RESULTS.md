# Results and limits

## Integer sharpness on cylindrical grids

[English paper](papers/cylinders/en.pdf) · [中文论文](papers/cylinders/zh.pdf) · [Proof guide](FORMALIZATION.md) · [Lean module](lean/ExactResults/Cylinders.lean) · [Open question](https://arxiv.org/html/2603.25191v3#S5)

Let $k\ge1$, $m\ge3$ and $n\ge1$ be integers. On $C_m\square P_n$ assign integers from $0$ to $k+1$. At each vertex labeled below $k$ the closed-neighborhood sum must be at least $k$ plus the number of positive neighbors. Denote the minimum weight by $\gamma_{[kR]}$ and set $M=m(k+1)$.

$$
\gamma_{[kR]}=\lfloor nM/5\rfloor+1
\quad\Longleftrightarrow\quad
(k,m,n)\in\{(1,3,1),(1,4,2)\}.
$$

A closed-neighborhood sum below $k+1$ has deficit one. Its two neighbors on the same cycle can each pay half. If $w_i$ is the weight of layer $i$, the resulting inequalities $3w_i+w_{i-1}+w_{i+1}\ge M$ include both ends by taking the missing weights to be zero. The boundary weights plus the total slack equal $5\sum_i w_i-nM$. An integer obstruction in the first four layers then excludes equality at every length from three onward.

The largest uniform $c$ with $\gamma_{[kR]}\ge M(n/5+c)$ is $1/10$. On restricting to $n\ge3$ it becomes $6/55$. For example at $k=2$, $m=10$, $n\ge3$, rounding the latter estimate gives at least $6n+4$. Both real maxima and the equality classification have Lean proofs.

For a prescribed length the best coefficient uniform in $k$ is $2(1-z)(1-z^n)/(25(1+z^{n+1}))$, where $z=(-3+\sqrt5)/2$. This remains true with any one circumference fixed. The proof uses fractional domination and also gives an estimate for products with a regular factor of degree at least two. These extensions have written proofs. The exact additive excess at every individual triple remains open.

## Signed growth of divisor sums

[English paper](papers/directions/en.pdf) · [中文论文](papers/directions/zh.pdf) · [Proof guide](FORMALIZATION.md) · [Thresholds](docs/ratio.md) · [Finite signs](docs/signs.md)

For an irrational $\alpha$ of irrationality exponent $m$ and an unbounded set $E$ of positive integers let

$$
S_\alpha(N)=N^{-1/2}\sum_{1\le n<N} n\sqrt{1-n/N}\,\sigma_{-2}(n)\sin(2\pi n\alpha),\qquad
G_s^E=\limsup_{N\in E,\ N\to\infty}\frac{\log(1+\max(0,sS_\alpha(N)))}{\log N}.
$$

Here $s=\pm1$, $\sigma_{-2}(n)=\sum_{d\mid n,\ d>0}d^{-2}$ and $R(m)=3(1-2/m)/2$ with $1/\infty=0$. Both exponents are at most $R(m)$. At $m=2$ this says nothing about boundedness.

- **Theorems 1.1–1.3 and Corollary 1.4.** Along powers of two the maximum is $R(m)$. For $2<m\le\infty$ and $0\le b<1$ either sign can have exponent $bR(m)$. In every open interval the corresponding exact level has packing dimension one and Hausdorff dimension at least $2b/m$. The upper bound for finite $m$ is $\max\{2b/m,2/(7m-8),(4-m)_+/(7m-12)\}$. Equality with the lower bound follows whenever the first term is largest. The general case below that range remains open. The lower construction allows countably many gauges and common windows of consecutive integer lengths on which the two signs dominate in turn.
- **Theorem 1.5.** On any fixed level $2<m\le\infty$, equality for the maximum at every angle is equivalent to meeting every sufficiently late $[x^{1-\varepsilon},x^{1+\varepsilon}]$ for each $\varepsilon>0$. Equality for a prescribed sign at every angle is equivalent to finding in each such window a sample $N$ with $K(N/x)\le-x^{-\varepsilon}$, using the kernel in (2.2). Each failure set has the full level dimensions $2/m$ and one when its test fails. Simultaneous equality also has those dimensions on every unbounded grid.
- **Theorems 1.6–1.7.** An eventual upper bound $B>1$ on consecutive ratios guarantees both exponents for every grid and every angle exactly when $B<A$. At $B=A$, the additional eventual lower bound $1<c<A$ gives that guarantee exactly when $c>C$. Here $A=b_0/a_0$ and $C=a_1/b_0$ from the first two negative components $(a_i,b_i)$ of $K$. One critical grid attains all pairs $(R(m),\lambda)$ and their reversals, $0\le\lambda\le R(m)$, on compact perfect sets in every open interval. Its excess over $\log_A Y$ samples up to $Y$ tends to infinity but can grow arbitrarily slowly.
- **Proposition 6.1.** A single-convergent formula gives normalized one-sided amplitudes for every unbounded grid in the stated strict power range. On dyadic samples at a fixed finite $m>2$, the same two maximal growth exponents can coexist with zero, positive finite or infinite critical amplitudes.

The sharp thresholds follow from analytic inequalities. Appendix B gives separately checkable decimal bounds and a computer-assisted example reaching $N=2^{95850}$. The five sign computations hold on closed intervals including rational endpoints. They do not determine a limiting growth exponent.

## Flint–Hills values and the regularity threshold

[Paper in English](papers/flint/en.pdf) · [中文论文](papers/flint/zh.pdf) · [Lean coverage](FORMALIZATION.md) · [Digit and sign checks](docs/flint.md)

For $t>0$, let $F_{s,t}(x)=\sum_{n\ge1} n^{-s}|\sin(\pi n x)|^{-t}$ with infinite value at poles. The series is finite almost everywhere exactly when $s>\max(1,t)$. Outside this range it diverges everywhere.

- **Theorem 1.1.** For any fixed finite list of distinct admissible pairs, their values together with $x$ are algebraically independent over any fixed countable subfield of the complex numbers for almost every real $x$. Even a fixed nonzero polynomial relation with analytic coefficients on an interval has a null finite-value set. A single countable list can be used simultaneously. The null sets may depend on the field and list.
- **Theorem 1.2.** The threshold for agreement on large sets is $b=(s-t)/2$. For every positive nonintegral $\gamma<b$, a compactly supported $C^\gamma$ function agrees with the series outside a set of arbitrarily small measure in $[0,1]$. At $b$ even a polynomial of uniformly bounded degree chosen separately at each radius cannot approximate to order $O(r^b)$ at a density point in a finite-value set, allowing an additional loss of length $o(r)$. At integral $b$ this rules out $C^{b-1,1}$.
- **Theorem 1.3.** A fixed integer recursion specifies a computable number $\alpha$ with partial quotients in $\{1,2\}$. The numbers $\alpha,\exp(2\pi i\alpha),F_{3,2}(\alpha)$ are algebraically independent over the field of complex numbers with primitive recursive approximations to precision $2^{-k}$. The recursion need not be efficient. The limiting sign in Lemma 5.1 is proved using two infinite tail bounds and fourteen explicit comparisons.
- **Proposition 6.1.** The constant one and the individual terms at $1/\pi$ are linearly independent over the algebraic numbers. Assuming convergence, at most one infinite tail including the whole sum can be algebraic. Any two distinct tails have the same transcendence degree as the whole sum together with $\exp(2i)$.

The single-pair polynomial assertion also follows from a classical angular boundary uniqueness theorem. The proof using symmetric differences treats rougher functions. The several-parameter argument separates equal orders $s-t$ by varying the window size at the same rational approximation. No result here decides whether $\sum_{n\ge1}1/(n^3\sin^2 n)$ is rational.

## Rational fractions near two moving targets

[Paper in English](papers/quadratic/en.pdf) · [中文论文](papers/quadratic/zh.pdf) · [Lean coverage](FORMALIZATION.md)

Let $\lambda=1+\sqrt2$, $\mu=1-\sqrt2$ and $M(x)=-(x+1)/(x^2-2x-1)$. For each root $\ell$, take $X_{\ell,n}\to\ell$ with $M(X_{\ell,n})=n+(3-\ell)/4+1/(8n)+O(n^{-2})$. For reduced $x=p/q$ with $q>0$, measure the absolute log of $w_n\lvert x-X_{\mu,n}\rvert/\lvert x-X_{\lambda,n}\rvert$ with positive $w_n\to\lambda$. Denote this quantity by $E$, with value $+\infty$ at either target.

Let $n$ and $H=\max(\lvert p\rvert,q)$ tend to infinity with $H\le Cn^\alpha$, $C>0$. Write $B=1+1/\sqrt2$, $C_*=2^{1/8}\sqrt B$. The following are all limits of $E/\log H$.

| Height range | Limits |
|---|---|
| $0<\alpha<1/2$, or $\alpha=1/2$ and $C<\sqrt B$ | $[0,2]$ |
| $\alpha=1/2$ and $C\ge\sqrt B$, or $1/2<\alpha<3/4$, or $\alpha=3/4$ and $C<C_*$ | $[0,4]$ |
| $\alpha=3/4$ and $C\ge C_*$, or $3/4<\alpha\le1$ | $[0,4]\cup\{14/3\}$ |

The formulas in (1.6) give both exceptional families. For $\nu=1,2$ the cutoff $\sqrt\nu C_*$ includes exactly one parity of that family, starting with its first eligible term. No individual height equals its cutoff. Outside the two families and under $H=O(n)$, the sharp upper limit of $E-4\log H$ is $\log(32(\sqrt2-1))$.

The classification at sublinear heights is elementary. The linear upper bound uses Siegel’s theorem on integral points. The drift perturbation result in Theorem 5.3 goes through height $O(n^{3/4})$. The arctangent example allows the initial integer pair to vary and gives no bound of this strength in its own height.

## Two observations of three rotating phases

[Paper in English](papers/sector/en.pdf) · [中文论文](papers/sector/zh.pdf) · [Lean coverage](FORMALIZATION.md)

Take a positive even integer $N$. Let $z,v,s$ be unit complex numbers with $\operatorname{Re}s\ge0$. Set $A=a+bz+dv$, $B=s(a+bz^N)+dv^N$. For $\theta=\pi/(2(N+1))$, take $\gamma=2\theta$ when $4\mid N$ and $\gamma=0$ otherwise. Write $P=\cos\gamma/\sin\theta$.

| Constraint | Sharp result |
|---|---|
| All weights positive and $A=B=0$ | The largest $b/a$ is $P$, attainable at $s=i$. |
| Nonnegative weights with sum one and $b\ge Ra$ | The minimum of $\max(\lvert A\rvert,\lvert B\rvert)$ is zero for $R\le P$. For $R\ge P$ it is $m/\sqrt{T^2+m^2}$, where $m=R\sin\theta-\cos\gamma$, $D=R\cos\theta+\sin\gamma$ and $T=1+R+D$. |
| All minimizers for $R\ge P$ | Up to simultaneous conjugation take $s=i$, $z=i e^{i(\theta-\gamma)}$, $v=-z e^{-i\theta}$, with $a:b:d=1:R:(D+m^2/T)$. When $R=P$ and $4\mid N$, one may also replace $\gamma$ by $-\gamma$ in all formulas. |
| Boundary face $a=0$ | The minimum is $\sin(\theta/2)$, also the large-$R$ limit. |

Without normalization, every nonnegative triple satisfies
$\max(\lvert A\rvert,\lvert B\rvert)\ge b\sin(\theta-\sigma)+d\sin\sigma-a\cos(\gamma-\sigma),\qquad 0\le\sigma\le\theta/2.$
The inequality is strict when $b<Pa$. The paper gives necessary and sufficient conditions for equality, also on the boundary.

For a fixed even power there is a pair of integer frequencies giving equality for every $R$ with suitably chosen weights. Prescribing the frequencies in advance can impose further constraints. Allowing $s=-1$ removes the threshold. The theorem concerns complex moduli. Both imaginary parts can vanish even for large $b/a$.

## A prescribed ordinary exponent

[Paper in English](papers/exponents/en.pdf) · [中文论文](papers/exponents/zh.pdf) · [Lean coverage](FORMALIZATION.md)

For each family $i$, at denominator $q$ use every reduced numerator with radius $r_i(q)\ge 0$. A point must lie strictly in infinitely many balls of each family. Families may have disjoint supports. The ordinary irrationality exponent $\tau$ uses all reduced fractions.

For finite $\tau\ge 2$, Theorem 1.1 gives infinite Hausdorff $f$-measure in each nonempty open interval precisely under the following two tests. The gauge is continuous and nondecreasing, vanishes at zero, and $f(l)/l$ increases weakly to infinity as $l$ decreases to zero.

1. For each family and every $\epsilon>0$, the sum of $\varphi(q)f(r_i(q))$ over $r_i(q)\ge q^{-\tau-\epsilon}$ diverges.
2. For every $2<t<\tau$, the sum of $q f(q^{-t})$ diverges.

Failure of either test gives zero measure. The positive slack in the first test is essential. Theorem 1.1 also treats infinite exponent, where the untruncated test follows from large intersection theory. The proof for finite exponent uses [Duffin–Schaeffer](https://arxiv.org/abs/1907.04593v3) to cover at enlarged scales. Counting pairs of fractions then excludes excessively good approximations with any denominators, including ones absent from every prescribed family.

Corollary 6.1 gives dimension $1/s$ for the [powers-of-three question](https://mathoverflow.net/questions/448890/diophantine-approximation-with-restricted-denominators-and-prescribed-irrational). Corollary 6.2 treats all integer bases together. The dimension at the endpoint $\tau=2s$ without the reduced liminf condition is due to [Amou and Bugeaud](https://doi.org/10.1112/jlms/jdp070). Section 7 computes the dimension and critical measure of the set in [Banica, Eceizabarrena, Nahmod and Vega, Remark 5.4](https://arxiv.org/pdf/2309.08114v4#page=23). Using their analytic estimates gives a lower bound for a single Hölder level in the stated range. The full spectrum remains outside that result.

## Moving semicircles

[Paper in English](papers/arcs/en.pdf) · [中文论文](papers/arcs/zh.pdf) · [Lean coverage](FORMALIZATION.md) · [Verification](docs/arcs.md)

Let $T(x)=2x\bmod 1$. At time $i=0,\ldots,L-1$ choose one closed arc of length less than $1/2+2^{i-L}$. A closed cell of order $L$ is hit at budget $r$ if it contains a single point $x$ for which $T^i(x)$ misses at most $r$ arcs. All cells use the same list of arcs, with a separate witness in each. A boundary point can witness two hits.

| Paper | Conclusion |
| --- | --- |
| Theorem 1.1 | The maximum $A(L,r)$ is given by a vector algorithm using $O(L^2)$ integer operations for $L\ge1$. True semicircles attain it. The empty list gives one cell. |
| Theorem 1.2 | The binomial expression uses a single maximum-cost trajectory for all budgets. For $L\ge2$ the simpler central expression is valid exactly when $L\ge 2r+2$. One freely placed miss gives $L(L-1)+4$ for $L\ge4$. The least budget hitting every cell is $L-\log_2\log L+O(1)$. |
| Theorem 1.3 | Changing only the first width constraint to a strict bound of $1/2+2^{1-L}$ allows precisely one more cell unless every cell was already hit. The gain is attained at $1/2+2^{-L}$. |
| Theorem 2.1 | For integer bases $b_i\ge1$, digits $0\le d_i\le b_i$ and suffix products $M_i$, widths below $d_i/b_i+1/M_i$ give maximum $n_0$ under all tests, with $n_L=1$ and $n_i=\min(b_i n_{i+1},d_i n_{i+1}+2)$. The aligned arcs of width $d_i/b_i$ attain it. |
| Proposition 8.1 | The continuous optimization has a finite set of representatives. A direct search through six tests agrees with the exact counts. |

With a single prescribed omission the binary maximum is at most $\max(2L,4L-4)$, and is equal to that value for the best choice of omitted index. The $2L$ aligned example already follows from the invariant set in [Brown, p. 6](https://arxiv.org/abs/2605.06962v1). The general upper bound treats lists with a different arc at each step. Hitting a whole collection of closed cells need not give a positive-length solution set.

## Radial samples of a Lambert series

[Paper in English](papers/radial/en.pdf) · [中文论文](papers/radial/zh.pdf) · [Proofs in Lean](FORMALIZATION.md)

For an irrational angle $\alpha$ and $r>1/2$, define

$
Y_r(N)=N^{1/2-r}\sum_{m\ge1}m^r\sigma_{-2}(m)e^{-m/N}\sin(2\pi m\alpha).
$

Take $1<\rho\le N_{k+1}/N_k\le R<\infty$. Escape means $|Y_r(N_k)|\to\infty$. In particular, infinitely many high peaks alone are insufficient.

| Paper | Statement | Evidence |
| --- | --- | --- |
| Theorem 1.1 | The orders forcing a bounded subsequence for every irrational angle are exactly $1$ and $r\ge11/7$. Those forcing a zero subsequential limit for all angles with unbounded partial quotients are $1$ and $r>11/7$. | Written proof. Lean verifies return estimates given a four-term analytic bound. |
| Theorem 1.1, equation (1.4) | At $11/7$, failure of a zero subsequential limit forces $\log a_{j+1}=O(\sqrt{\log q_j})$. Every prescribed positive limiting ratio to this square root occurs with finite positive lower limit and infinite upper limit in modulus on a set of Hausdorff and packing dimensions $1/2$. | Written construction and dimension proof. The record estimate has a Lean proof. |
| Theorem 1.2 | For all the indicated orders, unboundedness in modulus is equivalent to unbounded partial quotients. At order one, unboundedness with a specified sign is equivalent to unbounded digits on the corresponding side. For $1<r\le3$ both signs are unbounded whenever the digits are unbounded. | Written proof. These assertions need only a finite upper ratio and an unbounded grid. |
| Theorem 1.3 | For $1/2<r<11/7$ other than one, put $\gamma=r-1/2$ and $\delta=(3/2-\gamma)/(2\gamma)-1/5$. Both dimensions of the escape set are $1-1/(2+2\delta)$, unchanged by requiring irrationality exponent two. Equations (1.7)–(1.9) give the joint spectra for higher exponent and prescribed lower power growth rate. | Written proof of both bounds, including the endpoint of the exponent range. Lean verifies an upper restriction under an exponential sum estimate. |

All dimension assertions hold in each continued-fraction prefix. For $r<1$ the dimension assertions hold also for escape with either preassigned sign through all real scales. For $1<r<11/7$ sign changes can force zeros between grid samples. No numerical experiments enter these results.

## Translated sums and triangular weights

[Paper in English](papers/tents/en.pdf) · [中文论文](papers/tents/zh.pdf) · [Exact data](certificates/tents.json) · [Verification](docs/tents.md)

For irrational $\alpha$ use the finite sums

$$
F(N,M,\theta)=\sqrt N\sum_{m\ge1}W((m-M)/N)\sigma_{-2}(m)\sin(2\pi m\alpha+\theta).
$$

Here $\sigma_{-2}(m)$ sums the inverse squares of the positive divisors of $m$. The nonzero continuous window $W\ge0$ has compact support in the nonnegative half-line, is piecewise $C^2$ and has weak derivative of bounded variation. The translation $M$ is a nonnegative integer. It moves the support while the divisor function stays on the original index.

| Paper | Statement | Evidence |
| --- | --- | --- |
| Theorem 1.1, Proposition 4.1 | Use positions $0,D,2D,3D$ when the support fits in an interval of length $D>0$. At each dyadic scale take the integer parts of the scaled positions and add an arbitrary common translation. Even with arbitrary common phase, simultaneous large values of both signs occur exactly for unbounded partial quotients. No set of three relative positions guarantees this. | Written reduction and converse. The minimum for the orbit criterion and the weighted phase bounds have Lean proofs. |
| Example 4.2 | Unit spacing fails for two separated copies of a symmetric triangular weight. Spacing four works. | Written proof and Lean verification of the kernel obstruction. |
| Theorem 1.2, Proposition 5.1 | At zero translation and phase let $\Lambda$ be the supremum of the endpoint ratios of strictly negative components of the sine transform. Every increasing integer grid with successive ratios of limit superior at most $L$ detects on each prescribed side exactly when $L<\Lambda$. For the dyadic grid alone each positive doubling orbit must meet strict negativity. | Written proof including equality and isolated zeros. |
| Proposition 6.1, Theorem 1.3 | For a tent supported on $[a,b]$, $0<a<b\le 2a$, the first negative component is widest in endpoint ratio, $\Lambda>39/20$, and $\Lambda>2$ exactly when the peak is left of the midpoint. The relative sign for the first component holds for more general unimodal windows. | Written proof. Two short rational brackets certify $2.01902<\Lambda<2.01903$ for peak $5/4$ on $[1,2]$. |
| Theorem 8.1 | On $[1,2]$ put the peak at $3/2+\lambda$. For every even $n\ge16$, all $2^n\lambda\in[7/4,89/20]$ succeed. Success has lower right density at least $18/35$ at zero. For each even $m\ge18$ a positive-measure subset of $76<2^m\lambda<77$ fails with missed-scale dimension greater than $3/20$. | Written proof, exact finite checks and the projection theorem below. Lean covers the general path arguments. |

In the last row the dimension refers to the set of missed scales in equation (8.1). No conclusion about Hausdorff dimension of the corresponding set of irrational frequencies is implied. The start indices are sufficient. The sharp uniform tent bound and the full set of successful rightward peaks remain open here.

## Planar Bernoulli digits

[Paper in English](papers/projections/en.pdf) · [中文论文](papers/projections/zh.pdf) · [Proofs in Lean](FORMALIZATION.md)

The numbering below is shared by both editions. A digit is drawn independently at each position from a fixed finite alphabet, with fixed probabilities. Each digit of a planar expansion may have correlated entries. An alternative model takes two independent real expansions in integer bases that need not coincide. The dimension $s$ is the sum of the entropies of the streams divided by their respective log bases. Throughout, $s>1$.

| Paper | Statement | Evidence |
| --- | --- | --- |
| Theorem 1.1 | For **each** centre, angular and distance distributions are absolutely continuous. Almost every conditional measure has pointwise dimension $s-1$ almost everywhere. | Written proof via Theorem 1.2. |
| Theorem 1.2 | A locally $C^{1,\alpha}$ scalar map, on an open domain, has the same conclusions when the gradient is nonzero almost everywhere and its line distribution charges no set of Hausdorff dimension zero. The typical-code fibre has dimension $s-1$ for image-almost every value. | Written proof. Sections 2–5 include uniform estimates, disintegration and both pointwise bounds. |
| Example 5.1 | Independent binary coordinates of weights $1/3,2/3$ have full square support. Typical rays from $(-1,0)$ cut segments in that support even though $s-1<1$. | Written counterexample to replacing the typical set by the support in the weighted case. |
| Proposition 6.1 | For odd $b$ with first digits $0$ through $(b-1)/2$ and second digits $0,1$, chosen uniformly, the angle law at $(-1,0)$ has no $L^p$ density when $1-1/p\ge\log 2/\log b$. | Written proof and Lean proofs of the angular obstruction including equality. |
| Theorem 6.2 | The product of two standard ternary Cantor measures has a dense $G_\delta$ set of external observers in an open square with no upper semicontinuous density version, even allowing infinity. | Written proof and a Lean proof of nonexistence on the angle interval. See the [verification boundary](FORMALIZATION.md). |

The positive result uses Shmerkin's [Theorems 6.2 and 7.2](https://doi.org/10.4007/annals.2019.189.2.1). They enter the written proof only. The [bibliography](papers/projections/references.bib) records editions and identifiers. The paper compares earlier linear projection, convolution, radial and slicing results in Section 1.2.

## Reading the four questions

In dimension two [Conjecture 1.3 of Han Yu](https://arxiv.org/pdf/2309.01298v1#page=2) concerns every centre outside the support. The planar answers in the preprint are as follows.

1. Absolute continuity holds. One may also use a pin on the support, omitting the null point at the pin.
2. Square integrability can fail. The ten-digit example in base nine suffices.
3. Integrability in all finite powers can fail. For any preassigned finite $p>1$, a sufficiently large odd base excludes that exponent. The example may depend on $p$.
4. Upper semicontinuity can fail. The constructed set of observers is residual in a square and has area zero. Its size gives no bound on all possible bad observers.

Absolute continuity implies the planar positive-length part of [Yu's earlier Conjecture 4.2](https://doi.org/10.1017/etds.2022.2). The question about interior in the same conjecture has different hypotheses and conclusions. The proof here gives neither a solution in higher dimensions nor a classification of all exponents at each fixed pin.

## Citation

Arithmetic and Fractals, *Restricted denominators and a prescribed irrationality exponent* (2026), *How many cells can moving semicircles hit?* (2026), *Radial returns and escape for a Lambert series* (2026), *Translated divisor sums and dyadic sign tests* (2026), or *Nonlinear images and slices of planar digit measures* (2026), as appropriate. Cite the repository version or a full commit hash together with the theorem number and language. The files carry a project attribution and disclose AI assistance. No journal acceptance or external peer review is claimed.
