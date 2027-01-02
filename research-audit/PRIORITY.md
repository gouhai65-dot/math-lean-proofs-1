# The scope of the December preprint

The comparison below concerns [the released text](../papers/liouvillian/en.pdf), [Wang, version 1](https://aixiv.online/html/2612.13819v1), [Henriksson, Theorem 1 and Lemma 4](https://zenodo.org/records/25138081/files/Roots-v1.pdf), and [Chen's collection](https://doi.org/10.5281/zenodo.25453093). It concerns implications between statements. None of the dates establishes who first obtained an argument or what any author had seen.

## Evidence and notation

Git records the Liouvillian article at 07:58:00 UTC on 29 December 2026. GitHub gives 08:09:20 UTC that day as the publication time of the release containing it. See the [release data](releases.json) and [path history](sources.json). Henriksson and Chen already had related public manuscripts. The [aiXiv record](https://aixiv.online/abs/2612.13819) dates Wang's submission to 31 December 2026 at 17:25 UTC. The following comparisons were made on 2 January 2027 with AI assistance. No independent peer review is claimed.

Write $k=\overline{\mathbb Q}$ and let $L$ be its algebraically closed extension in $\mathbb C$ obtained by closing under exponentials and all logarithms. Throughout the comparison assume the numerical Schanuel inequality, as in the main project library. The [separate replay](../scripts/liouvillian/README.md) has a different toolchain.

## Wang, Theorem 1

Let $c_i\in k$ be rationally independent, $x\ne0$, and let the irreducible polynomial $f(X,Y_1,\ldots,Y_s)$ involve $X$ and at least one $Y_i$. Suppose $f(x,e^{c_1x},\ldots,e^{c_sx})=0$. The graph field of $U=\sum_i\mathbb Q c_ix$ has transcendence degree at least $s$ by the numerical inequality and at most $s$ by this equation. Its algebraic closure is the algebraic closure of the field of the displayed point. The kernel of evaluation is therefore a height-one prime, necessarily $(f)$.

Every nonzero $u\in U$ is a nonzero algebraic multiple of $x$. If $u$ were algebraic, the kernel would contain a nonzero polynomial in $X$ alone. If $e^u$ were algebraic, clearing denominators and separating positive and negative powers would put a nonzero binomial in the $Y_i$ alone in the kernel. Both alternatives contradict mixedness. [Corollary 2.5](../papers/liouvillian/article.inc#L253-L260) now excludes $x$ from $L$, which is algebraically closed. This proves the required implication without assuming that $x$ and $e^x$ are algebraic over each other. For a single direction compare [Chow, Theorem 1](https://arxiv.org/pdf/math/9805045#page=5), including his attribution to Lin. We could verify the [bibliographic record for Lin](https://www.jstor.org/stable/43836165) only.

## Wang, Theorem 2

[Lines 677–678](../papers/liouvillian/article.inc#L677-L678) give the two languages of one paragraph. Its assertion over $L$ about distinct solutions of $w e^w\in k^\times$ agrees with the first assertion of Theorem 2. Passing between the whole family and finite subfamilies is legitimate by finite character. Indeed the graph degrees are both one, so the proportionality alternative in Henriksson's result reduces to equality or negation. Opposite solutions would have product of targets $-w^2\in k$, impossible. The paragraph also permits ordinary closure of a disjoint subfamily before adjoining the remaining solutions. That change of base requires a separate argument. Algebraic independence alone does not imply stability under taking logarithms and exponentials.

The second assertion is a consequence of the rank argument. It is absent from those two lines. For distinct solutions $w_1,\ldots,w_m$ and polynomials $P_i$ as in Wang, put

$$
r=\dim_{\mathbb Q}\operatorname{span}\{[P_i]\}
\quad\text{in}\quad L[X_1,\ldots,X_m]/(L+\textstyle\sum_j\mathbb Q X_j).
$$

Evaluation is injective by the first assertion. The tuple consisting of the $w_j$ and $P_i(w)$ has rational rank $m+r$ modulo $L$. Apply Proposition 2.3 over the ordinary base. Since $P_i(w)$ and $e^{w_j}$ belong to $L(w)$, the resulting lower bound for $\operatorname{trdeg}_L L(w,e^{P_i(w)}:i)$ is $m+r$. Choose polynomial representatives from the list for a basis of the indicated span. Clearing rational denominators makes a positive power of each remaining exponential a product of powers of the chosen exponentials and elements of $L(w)^\times$. This gives the matching upper bound. A quotient by all linear forms over $L$ would already fail for $\sqrt2 X_1$.

The earlier [root](https://doi.org/10.5281/zenodo.25436024) and [permutation](https://doi.org/10.5281/zenodo.25436031) papers and the collection by Chen require separate attention to the coefficient field and permitted inverse operations. The special Lambert and tangent assertions alone cannot support a priority claim. The simultaneous cost table, its realization and the schedule restrictions in the project article are separate questions.

## Reference correction

In [the palindrome article, lines 50–51](../papers/palindromes/article.inc#L50-L51), the generating-function quotient should also refer to [Burnol, version 2, equation (30) and Theorem 7.4](https://arxiv.org/pdf/2602.19727v2#page=18). Proposition 7.2 gives the recurrences. The alphabet comparison uses $1<N<b$. The two fixed marginals in the project problem impose a different constraint. This clarification leaves the archived proofs and files unchanged.
