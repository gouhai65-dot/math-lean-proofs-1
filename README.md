# Arithmetic and Fractals

[中文](README.zh-CN.md) · [Results](RESULTS.md) · [Lean coverage](FORMALIZATION.md) · [Reproduction](docs/reproduce.md)

## What does a fixed observer see?

Draw a random point using independent base-3 digits 0 and 2 in each coordinate. A linear projection with rational slope has persistent Fourier coefficients. A radial projection from **any fixed point**, even one on the Cantor product itself, has an absolutely continuous angular distribution. The two assertions are compatible. Changing the sight line with the point makes a difference.

[**Nonlinear images and slices of planar digit measures**](papers/projections/en.pdf) · [中文论文](papers/projections/zh.pdf) · [Source](papers/projections/article.inc) · [Bibliography](papers/projections/references.bib)

The preprint treats planar Bernoulli digits, including dependent coordinates within a digit, and products with possibly different integer bases. When the entropy dimension is greater than one, every pinned distance law is also absolutely continuous. Typical conditional measures lose exactly one dimension. For nonuniform probabilities the dimension statement for sets uses typical codes. The whole support can give the wrong answer.

In the plane, this answers the absolute continuity question in [Yu's Conjecture 1.3](https://arxiv.org/abs/2309.01298v1) affirmatively. Three stronger regularity statements fail. The [result guide](RESULTS.md) gives the quantifiers, counterexamples and external inputs. There is no claim of priority, external peer review or a higher-dimensional solution.

## Verify the files

Use Python 3.11 or later. Run these commands at the repository root. The first two use only the standard library. The third requires [elan](https://github.com/leanprover/elan), Git and access to the public dependencies.

```sh
python3 -B scripts/check.py
python3 -B -m unittest discover -s verification -v
python3 -B scripts/check_lean.py --cache
```

The [reproduction guide](docs/reproduce.md) includes PDF compilation, offline inputs, checksum verification and archive commands. The [workflow](.github/workflows/verify.yml) builds the checked-out proof sources and both language editions.

## Evidence and citation

The main projection and slicing theorems have written proofs using two published dimension theorems of Shmerkin. Selected counterexample arguments have independent Lean proofs. Consult [FORMALIZATION.md](FORMALIZATION.md) for the precise boundary. No numerical experiment is used to prove absolute continuity.

Arithmetic and Fractals is a project attribution. AI systems assisted in the mathematics, writing and verification. See [citation metadata](CITATION.cff), the [version history](CHANGELOG.md) and the [rights notice](NOTICE.md).
