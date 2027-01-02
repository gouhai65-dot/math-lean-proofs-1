# Fixed ratios of positive Bessel zeros

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

For two rational orders, pairs of positive Bessel zeros with a fixed positive real ratio satisfy a double logarithmic bound outside explicit coincidences. With the same exceptions, algebraic ratios of degree at most two yield only finitely many pairs. All consecutive integer ratios are excluded in a specified union of two adjacent orders.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## Provenance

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
