# Results and limits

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

The positive result uses Shmerkin's [Theorems 6.2 and 7.2](https://doi.org/10.4007/annals.2019.189.2.1). These are external mathematical inputs, not axioms added to Lean. The [bibliography](papers/projections/references.bib) records editions and identifiers. The paper compares earlier linear projection, convolution, radial and slicing results in Section 1.2.

## Reading the four questions

In dimension two [Conjecture 1.3 of Han Yu](https://arxiv.org/pdf/2309.01298v1#page=2) concerns every centre outside the support. The planar answers in the preprint are as follows.

1. Absolute continuity holds. One may also use a pin on the support, omitting the null point at the pin.
2. Square integrability can fail. The ten-digit example in base nine suffices.
3. Integrability in all finite powers can fail. For any preassigned finite $p>1$, a sufficiently large odd base excludes that exponent. The example may depend on $p$.
4. Upper semicontinuity can fail. The constructed set of observers is residual in a square and has area zero. Its size gives no bound on all possible bad observers.

Absolute continuity implies the planar positive-length part of [Yu's earlier Conjecture 4.2](https://doi.org/10.1017/etds.2022.2). The question about interior in the same conjecture has different hypotheses and conclusions. The proof here gives neither a solution in higher dimensions nor a classification of all exponents at each fixed pin.

## Citation

Arithmetic and Fractals, *Nonlinear images and slices of planar digit measures*, preprint (2026). Cite the repository version or a full commit hash together with the theorem number and language. The files carry a project attribution and disclose AI assistance. No journal acceptance or external peer review is claimed.
