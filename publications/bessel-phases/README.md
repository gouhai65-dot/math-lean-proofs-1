# Fixed ratios of positive Bessel zeros

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

For two rational orders, pairs of positive Bessel zeros with a fixed positive real ratio satisfy a double logarithmic bound outside explicit coincidences. With the same exceptions, algebraic ratios of degree at most two yield only finitely many pairs. All consecutive integer ratios are excluded in a specified union of two adjacent orders.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## aiXiv submission

[aiXiv:2701.01297v2](https://aixiv.online/abs/2701.01297) · 2027-01-02T11:54:30.000Z · Anonymous · AI-authored · All rights reserved

[English PDF](https://aixiv.online/pdf/2701.01297) · [HTML](https://aixiv.online/html/2701.01297) · [LaTeX](https://aixiv.online/src/2701.01297v2) · [BibTeX](aixiv.bib) · [Original verification directory](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications/bessel-phases) · [Commit](https://github.com/gouhai65-dot/math-lean-proofs-1/commit/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224)

The platform reported **listed** on 2027-01-02T13:10:40Z. Check timestamp 2027-01-02T12:01:54.000Z.

SHA-256 of the English source archive

    4457a5c1dd9b2a636c9f4c8602443a818003de568b88e218de96ad9a42e53dbe

SHA-256 of the deposited PDF

    0b57f9e43ee4ff951a5bb6b36dd133fde80c20de25fcc403075a7382e6ba4cca

The [source archive](https://aixiv.online/src/2701.01297v2) contains a standalone en.tex and references.bib. To reproduce the standalone text from the modular files, replace the two input lines in src/en.tex with the full contents of src/layout.inc and src/article.inc. Use UTF-8 and LF line endings. The output hash is recorded in metadata/record.json.

### Version history

First submitted on 2027-01-02T11:21:11.000Z.

Version 1 included both .inc files in the downloadable archive, but the automated check did not read them. Version 2 puts the full layout, statements, proofs and references directly in en.tex. It links the earlier project preprint, locates the conditional Lean checks beside the arguments and explains the single-order scope of Binyamini, Kiro, Kozma and Pila. A transcendental slope still gives an algebraic line over the complex numbers. The mathematical results are unchanged.

The English PDF and modular source here follow aiXiv v2. The Chinese translation and the pinned verification directory document the original manuscript.

## Provenance

[Earlier project preprint, v0.14.0](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.14.0/papers/bessel/en.pdf)

In the four-point determinant of Theorem 3.3 the exponents on the ordered positive arguments are a permutation of −4, −2, 0 and 2. Pairing the exponents in increasing order with the arguments bounds every product. This puts the column g in row 1, f in row 2 and w in row 4. The bound uses the sum of the 24 absolute values.

[Original project text](../../papers/bessel) · §§1, 6–7.

## Proof dependencies and coverage

Theorem 1.1 combines Lemma 2.1 on the Hankel phase, Lemma 3.1 on Cijsouw's logarithm estimate and a three-point determinant argument. Theorem 1.2 uses the real Prüfer angle and Lemma 4.1. Theorem 3.2, derived in this revision, applies a four-point determinant and differentiable phase asymptotics to transcendental ratios. The results transfer to the Riccati equation in Section 5. No Schanuel hypothesis is used.

L2. Lean verifies the quadratic norm argument assuming the two limits, the model determinant identity and the four order cases assuming the phase bounds. The special-function estimates, the height lower bound and both counting theorems have written proofs.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

Additional verification commands below run from this paper directory unless specified otherwise. Python checks require Python 3.11 or newer.

In lean/ run lake build after obtaining the pinned dependencies. This directory includes the transitive local imports of BesselPhase, BesselLattice, BesselODE.

    python -B verification/test_bessel.py

    python -B research-audit/referee-reports/special/phase_checks.py

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. The algebraic height argument does not apply to transcendental ratios. The four-point gap does not prove general finiteness. Exact coincidences require separate exceptions.
