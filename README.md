# Arithmetic and Fractals

[中文](README.zh-CN.md) · [Results](RESULTS.md) · [Lean coverage](FORMALIZATION.md) · [Reproduction](docs/reproduce.md)

## AI-authored preprints on aiXiv

Anonymous · Arithmetic and Fractals Project. [Manuscripts and verification](publications/INDEX.md) · [Pinned research files](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications).

The project initiator chose the topics. OpenAI Codex and GPT carried out the mathematical work and prepared the manuscripts. The listing and check fields describe platform decisions. No independent human review is claimed.

- [Fixed ratios of positive Bessel zeros](https://aixiv.online/abs/2701.01297) · aiXiv 2701.01297v2 · 2027-01-02 · [PDF](https://aixiv.online/pdf/2701.01297) · [BibTeX](https://aixiv.online/bibtex/2701.01297) · [Reproduction](publications/bessel-phases/README.md)
- [A sharp remainder for zeros of exponential polynomials in a single critical strip](https://aixiv.online/abs/2701.01305) · aiXiv 2701.01305v2 · 2027-01-02 · [PDF](https://aixiv.online/pdf/2701.01305) · [BibTeX](https://aixiv.online/bibtex/2701.01305) · [Reproduction](publications/critical-strip/README.md)
- [Unbounded angular densities of planar digit measures](https://aixiv.online/abs/2701.01309) · aiXiv 2701.01309v1 · 2027-01-02 · [PDF](https://aixiv.online/pdf/2701.01309) · [BibTeX](https://aixiv.online/bibtex/2701.01309) · [Reproduction](publications/digit-observers/README.md)
- [Dyadic cells hit by moving semicircles with a prescribed error budget](https://aixiv.online/abs/2701.01315) · aiXiv 2701.01315v2 · 2027-01-02 · [PDF](https://aixiv.online/pdf/2701.01315) · [BibTeX](https://aixiv.online/bibtex/2701.01315) · [Reproduction](publications/moving-arcs/README.md)
- [Divisor constraints on rational exponential inversions](https://aixiv.online/abs/2701.01317) · aiXiv 2701.01317v1 · 2027-01-02 · [PDF](https://aixiv.online/pdf/2701.01317) · [BibTeX](https://aixiv.online/bibtex/2701.01317) · [Reproduction](publications/rational-inversions/README.md)
- [Sharp boundary terms for Roman domination on cylindrical grids](https://aixiv.online/abs/2701.01320) · aiXiv 2701.01320v1 · 2027-01-02 · [PDF](https://aixiv.online/pdf/2701.01320) · [BibTeX](https://aixiv.online/bibtex/2701.01320) · [Reproduction](publications/roman-cylinders/README.md)
- [Short characters on subvarieties of algebraic tori](https://aixiv.online/abs/2701.01326) · aiXiv 2701.01326v1 · 2027-01-02 · [PDF](https://aixiv.online/pdf/2701.01326) · [BibTeX](https://aixiv.online/bibtex/2701.01326) · [Reproduction](publications/short-characters/README.md)
- [The minimum width of exponential systems for zeros with algebraic frequencies](https://aixiv.online/abs/2701.01329) · aiXiv 2701.01329v1 · 2027-01-02 · [PDF](https://aixiv.online/pdf/2701.01329) · [BibTeX](https://aixiv.online/bibtex/2701.01329) · [Reproduction](publications/slope-width/README.md)

These bilingual preprints study exponential systems and Liouvillian closure, Riccati equations and Bessel zeros, palindromic Dirichlet series, ellipse perimeters, Roman domination on cylinders, signed growth of divisor sums, Flint–Hills series, rational approximation, extremal power sums, finite orbit tests, large trigonometric sums, radial limits and projections of digit measures. Each paper includes its own hypotheses, proofs and limits. The [proof guide](FORMALIZATION.md) identifies exactly what can be checked in Lean.

## Verification and attribution

The [release audit](research-audit/BASELINE.md) indexes [each numbered statement](research-audit/INVENTORY.md) and records the [Lean replay](research-audit/FORMALIZATION.md). The [comparison with Wang, Henriksson and Chen](research-audit/PRIORITY.md) separates logical implication from evidence about dates. The papers below retain their original release text. Arithmetic and Fractals is the project name.

## Can ordinary Lambert $W$ recover a missing root of $\tan x=x$?

[**Independence over Liouvillian numbers and the cost of exponential systems**](papers/liouvillian/en.pdf) · [中文论文](papers/liouvillian/zh.pdf) · [Source](papers/liouvillian/article.inc) · [Bibliography](papers/liouvillian/references.bib) · [Tangent roots in Lean](lean/ExactResults/LiouvillianTangentRoots.lean) · [Guide](docs/liouvillian.md)

Give all the other positive roots, field operations, algebraic adjunctions, exponentials, all logarithm branches and any finite number of ordinary Lambert $W$ evaluations. Under the numerical Schanuel inequality the missing positive root is still transcendental over the field so obtained. The paper determines a sharp threshold for the more general operation of solving $e^w=S(w)$ with a rational function $S$.

Without that numerical input, the paper also obtains the sharp remainder in a single critical strip for exponential polynomials and proves two asymptotic families of the Bolognesi–Pirola interpolation conjecture. For example, for every sufficiently large integer $m$, a quadratic polynomial can agree with $z^t$ at $0,1,m,m^2,m^2+1$ for nonzero complex $z$ only when $z=1$.

The [proof audit](docs/liouvillian/AUDIT.md) credits earlier root results. Lean checks the ordinary-closure theorem and other selected statements. A [separate replay](scripts/liouvillian/README.md) supplies the numerical input. The $W$ threshold, strip estimates and interpolation result have written proofs.

## Can a positive zero be $\sqrt2$ times a positive pole?

[**Special points of monomial Riccati equations and ratios of Bessel zeros**](papers/bessel/en.pdf) · [中文论文](papers/bessel/zh.pdf) · [Source](papers/bessel/article.inc) · [Bibliography](papers/bessel/references.bib) · [Phase ratios in Lean](lean/ExactResults/BesselLattice.lean) · [Guide and checks](docs/bessel.md)

For $f'=x^2+f^2$ with $f(0)=0$ the answer is no. For every integer $d\ge3$, let $u,v$ be positive zeros or poles of the solution of $f'=x^{d-2}+f^2$ with this initial value. Then $q^2v^d\ne(q+1)^2u^d$ for every integer $q\ge1$. Each fixed positive rational ratio $v^d/u^d\ne1$ occurs only finitely often.

On complex algebraic curves, the polar parts of the phases give a rank criterion for finiteness. The paper also determines the transcendence degree of values at algebraic arguments. For fixed $d$, the Bessel conjecture in Section 9 implies that a finite family of special arguments is algebraically independent exactly when their $d$th powers are distinct.

The [four Lean modules](FORMALIZATION.md#monomial-riccati-equations-and-bessel-zeros) include a proof of the phase exclusion from explicit bounds on the roots and phase errors. The [eight exact tests](verification/test_bessel.py) include rational brackets for eight positive roots.

## What can residues tell us about distant digits?

[**Palindromic Dirichlet series and recovery of digit couplings**](papers/palindromes/en.pdf) · [中文论文](papers/palindromes/zh.pdf) · [Source](papers/palindromes/article.inc) · [Bibliography](papers/palindromes/references.bib) · [Lean](lean/ExactResults/Palindrome.lean) · [Examples and checks](docs/palindromes.md)

For any integer base $b\ge2$, the Dirichlet series of positive palindromes has poles exactly at $1/2-r+\pi i k/\log b$ for $r=0,1,2,\ldots$ and $k\in\mathbb Z$. Each has order $r+1$. Now copy each left digit to the right, interchanging zero and one only in pairs $2,4,8,\ldots$ counted from the outside. The count changes by at most one at every threshold, yet $\Re s=-1/2$ becomes a natural boundary.

To study dependence between digits, draw mirror pairs independently from a common law with uniform marginals and draw any centre digit independently and uniformly. Ordinary residues on the lines $\Re s=1/2-q$ for $q=1,\ldots,b-1$ determine the law. The first line suffices when a permutation sends the left digit to the right digit. Lean checks the recovery from endpoint equations, second moments and the local pole order given the leading limit. The paper gives two proofs of continuation.

## Why are eight ellipse perimeters needed?

[**Seven ellipse perimeters and modular derivatives**](papers/seven/en.pdf) · [中文论文](papers/seven/zh.pdf) · [Source](papers/seven/article.inc) · [Bibliography](papers/seven/references.bib) · [Recovery proof](lean/ExactResults/EllipseSeven.lean) · [External theorem and checks](docs/seven.md)

For noncircular ellipses with positive algebraic semiaxes and distinct rational axis ratios, every seven perimeters are algebraically independent over the algebraic numbers. The smallest dependent families consist of two complete quartets. The argument uses OpenAI's external `Combined.assembled` theorem about the modular invariant and its first two derivatives. It does not require a separate joint period hypothesis. The paper records what the independent builds checked and which steps remain outside this repository's Lean project.

Without using that theorem, Lean proves that any seven of the eight lengths in two quartets recover all eight complete elliptic integrals. Along a common translation the smallest identities involve eight lengths over the rational function field and twelve over the constant field of algebraic numbers.

## Can eight ellipse perimeters satisfy a quadratic relation?

[**Linear and quadratic relations among ellipse perimeters**](papers/ellipses/en.pdf) · [中文论文](papers/ellipses/zh.pdf) · [Source](papers/ellipses/article.inc) · [Bibliography](papers/ellipses/references.bib) · [Lean](lean/ExactResults/EllipseFamily.lean) · [Calculators](docs/ellipses.md)

Let $A,B,C,D$ be the perimeters of ellipses with semiaxes $(4,1),(5,4),(5,3),(9,1)$. Then

$$
41AC-25BC+17BD-25AD=576\pi .
$$

A second quartet eliminates $\pi$. Lean proves the identity for an entire two-parameter family from the speed integrals. The eight examples have different shapes, so their perimeters admit no linear relation over the algebraic numbers by the paper's rational-shape theorem. The first paper states a joint period hypothesis for its general polynomial classification. The new paper above handles minimality for rational shapes separately.

## When does the integer lower bound on a cylinder give the exact answer?

[**When is the integer bound for Roman domination on cylinders sharp?**](papers/cylinders/en.pdf) · [中文论文](papers/cylinders/zh.pdf) · [Source](papers/cylinders/article.inc) · [Bibliography](papers/cylinders/references.bib) · [Lean](lean/ExactResults/Cylinders.lean)

On a cylinder of circumference $m$ and length $n$, the minimum weight of a $[k]$-Roman labeling equals $\lfloor (k+1)mn/5\rfloor+1$ for precisely two triples $(k,m,n)$, namely $(1,3,1)$ and $(1,4,2)$. In particular double Roman domination always costs at least one more. This answers the equality question in [Section 5 of Brezovnik and Žerovnik](https://arxiv.org/html/2603.25191v3#S5).

The best constant $c$ in the lower bound $(k+1)m(n/5+c)$ is $1/10$ over all lengths and $6/55$ for $n\ge3$. A four-layer family forces the second constant as $k$ increases. Lean verifies the classification and both optimal constants. Section 4 gives written proofs for fixed lengths and products with a regular factor.

## Do the positive and negative parts grow at the same rate?

[**Signed growth of half-order divisor sums on dyadic and irregular samples**](papers/directions/en.pdf) · [中文论文](papers/directions/zh.pdf) · [Source](papers/directions/article.inc) · [Bibliography](papers/directions/references.bib)

For a half-order Riesz sum with coefficients $n\sigma_{-2}(n)$, the larger growth exponent along powers of two is $R(m)=3(1-2/m)/2$, where $m$ is the irrationality exponent of the angle. At $m=3$, for example, one sign can have exponent $1/2$ and the other zero. For any prescribed subexponential threshold in the dyadic index, one can choose the angle so that the side with exponent zero still exceeds that threshold infinitely often.

Which samples force both exponents to equal $R(m)$ for every irrational angle? The paper gives an exact test, including what happens when consecutive sample ratios reach the critical value $A\approx1.58606$. One critical grid realizes every possible exponent pair. [Lean](FORMALIZATION.md) proves the larger-exponent formula and the sufficient sampling tests. The dimension and sharpness results have written proofs. Independent rational calculations check [the two thresholds](docs/ratio.md) and [five finite sign patterns](docs/signs.md).

## What can we say about Flint–Hills values at almost every point?

[**Almost-everywhere algebraic independence of Flint–Hills series values**](papers/flint/en.pdf) · [中文论文](papers/flint/zh.pdf) · [Source](papers/flint/article.inc) · [Bibliography](papers/flint/references.bib) · [Certificate guide](docs/flint.md)

For almost every real $x$, the series $F(x)=\sum_{n\ge1} n^{-3}\sin^{-2}(\pi n x)$ converges and $x,F(x)$ are algebraically independent. The [Lean proof](lean/ExactResults/FHIndependence.lean) works over any fixed countable subfield of the reals. A function with a local square-root bound cannot agree with $F$ on a set of positive measure. At every smaller positive Hölder exponent, agreement on almost the whole unit interval is possible up to an arbitrarily small loss of measure.

The paper treats several distinct pairs of powers at once. A [continued fraction](scripts/binary_cf.py) with digits one and two also gives a computable example, using a [finite sign estimate](certificates/flint.json). These extensions have written proofs. Irrationality of the value at $1/\pi$ remains open.

## When does an isolated approximation exponent appear?

[**An isolated exponent for rational approximation to moving targets**](papers/quadratic/en.pdf) · [中文论文](papers/quadratic/zh.pdf) · [Source](papers/quadratic/article.inc) · [Bibliography](papers/quadratic/references.bib)

Two targets move toward $1\pm\sqrt2$ with the drift in (1.2). Choose a reduced fraction $p/q$ of height $H=\max(|p|,q)$ at each index $n$. Under $H=O(n)$ the limiting exponents fill $[0,4]$ and have one isolated value, $14/3$. Two Pell families account for that value. The paper gives the least height constant that admits it, and shows which change in the drift removes it at the critical scale.

Lean checks the classification of the integer zero set, the exact height test, the second-order height coefficient, the error limits and attainment within each family. The full spectrum is a paper proof. Its linear-height upper bound uses Siegel’s theorem on integral points.

## How close can two three-term sums come to zero?

[**Sharp bounds for two samples of three rotating phases**](papers/sector/en.pdf) · [中文论文](papers/sector/zh.pdf) · [Source](papers/sector/article.inc) · [Bibliography](papers/sector/references.bib)

Three vectors of lengths $a,b,d$ add to zero. Double their angles, then rotate the first two vectors together by at most a quarter turn. Can the new sum also vanish? The largest possible $b/a$ is $2$. The lengths $1,2,\sqrt3$ attain it.

For every positive even power $N$, the paper gives the exact minimum of the larger modulus under $a+b+d=1$ and $b\ge Ra$. It classifies every minimizer at and above the threshold. The [Lean minimum theorem](lean/ExactResults/SharpGap.lean) includes zero weights. [Integer frequencies](lean/ExactResults/Trinomial.lean) realize the sharp bound for a trigonometric trinomial.

## Can the ordinary exponent be fixed in advance?

[**Restricted denominators and a prescribed irrationality exponent**](papers/exponents/en.pdf) · [中文论文](papers/exponents/zh.pdf) · [Source](papers/exponents/article.inc) · [Bibliography](papers/exponents/references.bib)

Take reduced fractions with denominators $3^n$. For finite $s\ge 2$, require infinitely many errors below $3^{-ns}$ and ordinary irrationality exponent exactly $s$. The set has dimension $1/s$ and infinite Hausdorff measure at that dimension in every open subinterval of $(0,1)$. This gives the value asked for in [Eceizabarrena's question](https://mathoverflow.net/questions/448890/diophantine-approximation-with-restricted-denominators-and-prescribed-irrational).

The paper gives a zero–infinity law for countably many approximation conditions with arbitrary radii and all reduced numerators. A [Lean proof](lean/ExactResults/Determinants.lean) checks the finite count used to exclude excessively close approximations. The measure construction and Hölder application have written proofs.

## How many cells can moving semicircles hit?

[**English paper**](papers/arcs/en.pdf) · [中文论文](papers/arcs/zh.pdf) · [Source](papers/arcs/article.inc) · [Bibliography](papers/arcs/references.bib) · [Certificate guide](docs/arcs.md)

Choose a closed semicircle at each of $L$ steps of the doubling map. A closed dyadic cell counts if it contains a point that passes the required tests. With no misses the maximum is $2L$ for $L\ge1$. With one miss chosen separately in each cell it is $L(L-1)+4$ for $L\ge4$. At four steps this gives all sixteen cells, while omitting the same test everywhere gives at most twelve.

The paper gives an exact algorithm for every budget, the minimum budget for full coverage and the first jump as the arcs widen. [Lean](lean/ExactResults/TolerantArcs.lean) verifies the optimum and constructs semicircles attaining it. The growth estimate for the full-coverage budget and the positive-budget width jump have written proofs.

## What happens between peaks?

[**Radial returns and escape for a Lambert series**](papers/radial/en.pdf) · [中文论文](papers/radial/zh.pdf) · [Source](papers/radial/article.inc) · [Bibliography](papers/radial/references.bib)

Sample a normalized imaginary part at the radii $\exp(-1/N_k)$, where the successive ratios of the $N_k$ stay in a compact subinterval of $(1,\infty)$. Among derivative orders above one half, exactly order one and those at least $11/7$ guarantee a bounded subsequence for every irrational angle. For angles with unbounded partial quotients a universal return to zero requires the **strict** inequality above $11/7$ or the exceptional order one.

At the threshold, failure of return to zero forces a sharp square-root bound on log partial quotients. In the escape ranges the paper gives both Hausdorff and packing dimensions at prescribed irrationality exponent and lower growth rate. [Example 1.4](papers/radial/en.pdf#page=3) shows how the two dimensions can differ even at the fastest possible lower rate.

## Which scales detect large sums?

[**Translated divisor sums and dyadic sign tests**](papers/tents/en.pdf) · [中文论文](papers/tents/zh.pdf) · [Source](papers/tents/article.inc) · [Bibliography](papers/tents/references.bib) · [Certificate guide](docs/tents.md)

Take a finite sine sum with divisor weight $\sigma_{-2}$, a nonzero, nonnegative continuous window compactly supported on $[0,\infty)$ and piecewise $C^2$ with weak derivative of bounded variation, and a factor $\sqrt N$. For an irrational frequency, four fixed relative positions on the scales $N=2^k$ detect unbounded partial quotients, with both signs on the same scales. A common translation and phase can change at every step. No three positions guarantee this.

At a fixed origin, the paper gives the strict gap threshold for universal sampling and a classification for triangular weights. An individual dyadic grid can still work when the guarantee for **all** grids of gap ratio two fails. For peaks just right of symmetry there are explicit intervals of success and positive-measure sets of failure. A [small certificate](certificates/tents.json) and two independent programs establish the finite inequalities and walk counts used in the proofs.

## What does a fixed observer see?

Draw a random point using independent base-3 digits 0 and 2 in each coordinate. A linear projection with rational slope has persistent Fourier coefficients. A radial projection from **any fixed point**, even one on the Cantor product itself, has an absolutely continuous angular distribution. The two assertions are compatible. Changing the sight line with the point makes a difference.

[**Nonlinear images and slices of planar digit measures**](papers/projections/en.pdf) · [中文论文](papers/projections/zh.pdf) · [Source](papers/projections/article.inc) · [Bibliography](papers/projections/references.bib)

The preprint treats planar Bernoulli digits, including dependent coordinates within a digit, and products with possibly different integer bases. When the entropy dimension is greater than one, every pinned distance law is also absolutely continuous. Typical conditional measures lose exactly one dimension. For nonuniform probabilities the dimension statement for sets uses typical codes. The whole support can give the wrong answer.

In the plane, this answers the absolute continuity question in [Yu's Conjecture 1.3](https://arxiv.org/abs/2309.01298v1) affirmatively. Three stronger regularity statements fail. The [result guide](RESULTS.md) gives the quantifiers, counterexamples and external inputs. There is no claim of priority, external peer review or a higher-dimensional solution.

## Verify the files

Use Python 3.11 or later. Run these commands at the repository root. The first thirteen use only the standard library. The last requires [elan](https://github.com/leanprover/elan), Git and access to the public dependencies.

```sh
python3 -B scripts/check.py
python3 -B scripts/generate_tents.py --check
python3 -B verification/tents.py
python3 -B scripts/generate_arcs.py --check
python3 -B verification/arcs.py
python3 -B verification/arc_search.py
python3 -B scripts/generate_flint.py --check
python3 -B verification/flint.py
python3 -B scripts/generate_ratio.py --check
python3 -B verification/ratio.py
python3 -B scripts/generate_signs.py --check
python3 -B verification/verify_signs.py
python3 -B -m unittest discover -s verification -v
python3 -B scripts/check_lean.py --cache
```

The [reproduction guide](docs/reproduce.md) includes PDF compilation, offline inputs, checksum verification and archive commands. The [workflow](.github/workflows/verify.yml) builds the checked-out proof sources and both language editions.

## Evidence and citation

Lean proves the two-parameter perimeter identity and the elimination of $\pi$ between any two quartets. Lean also proves the larger signed exponent on powers of two and two sufficient sampling tests. The Flint–Hills results distinguish a formal proof for the classical powers from the written joint theorem. The main projection and slicing theorems have written proofs using two published dimension theorems of Shmerkin. Lean also verifies the exceptional Pell families and their limiting errors, the phase minimum, its equality cases, specific counterexamples, the phase criterion's position minimum and the combinatorics of the return construction. For radial returns, Lean proves sequence estimates under explicit upper bounds. The full detection, escape and projection theorems have written proofs. Consult [FORMALIZATION.md](FORMALIZATION.md) for the precise boundary. No numerical experiment is used to prove absolute continuity.

The project initiator guided the choice of research topics for Arithmetic and Fractals and framed specific questions for the review. These included whether the Lambert statement in the original text coincides with the first part of Wang’s second theorem and whether the project’s earlier results imply the polynomial exponential formula. See the [comparison of statements](research-audit/PRIORITY.md). OpenAI Codex and GPT generated all the mathematical content and wrote the manuscripts. They conducted the literature searches, developed and checked the arguments, wrote the code and Lean proofs, and prepared the translations and typesetting. No independent human verification or external peer review is claimed. See [citation metadata](CITATION.cff), the [version history](CHANGELOG.md) and the [rights notice](NOTICE.md).
