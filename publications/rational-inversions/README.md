# Divisor constraints on rational exponential inversions

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

Under the numerical Schanuel inequality, the signed orders of finite zeros and poles govern which rational exponential inversions can introduce independent target roots in one construction.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## Provenance

[Original project text](../../papers/liouvillian) · §41.4–41.5.

## Proof dependencies and coverage

Lemma 2.1 and the rank bound imply Lemma 2.2 by comparing affine linear divisors. The new matching formulation iterates that lemma. Ordinary Lambert inversion permits a single finite order.

L1. The field argument assumes the numerical Schanuel inequality. Matching.lean checks the injection given the transition hypotheses, the cardinal inequality and the integer sign obstruction.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

Additional verification commands below run from this paper directory unless specified otherwise. Python checks require Python 3.11 or newer.

Use lake env lean Matching.lean from lean/ with the locked Mathlib dependencies.

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. Counting distinct points of the divisor loses signs and multiplicities. The sufficiency argument allows a free choice of coefficients and solution at each admissible step.
