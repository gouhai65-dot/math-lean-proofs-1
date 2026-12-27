# Results and limits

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

Arithmetic and Fractals, *Radial returns and escape for a Lambert series* (2026), *Translated divisor sums and dyadic sign tests* (2026), or *Nonlinear images and slices of planar digit measures* (2026), as appropriate. Cite the repository version or a full commit hash together with the theorem number and language. The files carry a project attribution and disclose AI assistance. No journal acceptance or external peer review is claimed.
