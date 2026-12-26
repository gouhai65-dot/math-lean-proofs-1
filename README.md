# Arithmetic and Fractals

[中文](README.zh-CN.md) · [Results](RESULTS.md) · [Lean coverage](FORMALIZATION.md) · [Reproduction](docs/reproduce.md)

Two questions connect this collection. How can a sparse set of observations detect large values of a trigonometric sum? How large is the set of scales that an observation misses? A projection theorem for planar digit measures supplies the geometric step in a family of counterexamples.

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

Use Python 3.11 or later. Run these commands at the repository root. The first four use only the standard library. The last requires [elan](https://github.com/leanprover/elan), Git and access to the public dependencies.

```sh
python3 -B scripts/check.py
python3 -B scripts/generate_tents.py --check
python3 -B verification/tents.py
python3 -B -m unittest discover -s verification -v
python3 -B scripts/check_lean.py --cache
```

The [reproduction guide](docs/reproduce.md) includes PDF compilation, offline inputs, checksum verification and archive commands. The [workflow](.github/workflows/verify.yml) builds the checked-out proof sources and both language editions.

## Evidence and citation

The main projection and slicing theorems have written proofs using two published dimension theorems of Shmerkin. Lean proofs cover specific counterexamples, the phase criterion's position minimum and the combinatorics of the return construction. The full detection and projection theorems have written proofs. Consult [FORMALIZATION.md](FORMALIZATION.md) for the precise boundary. No numerical experiment is used to prove absolute continuity.

Arithmetic and Fractals is a project attribution. AI systems assisted in the mathematics, writing and verification. See [citation metadata](CITATION.cff), the [version history](CHANGELOG.md) and the [rights notice](NOTICE.md).
