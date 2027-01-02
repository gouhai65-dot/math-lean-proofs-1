# A sharp remainder for zeros of exponential polynomials in a single critical strip

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

Counting with multiplicity in a single critical strip has remainder of order R^(q-p). The sector expansion and the example concerning low-degree ties delimit the result.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## Provenance

[Original project text](../../papers/liouvillian) · 2077–2211.

## Proof dependencies and coverage

Lemma 2.1 controls small values. Theorem 3.1 uses uniform finiteness for restricted analytic functions with the exponential. Rouché's theorem transfers the sector count to a strip. The example in Section 5 includes a secondary asymptotic of order sqrt(R log R) from this revision.

L0. Written proofs. No Schanuel input.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

Additional verification commands below run from this paper directory unless specified otherwise. Python checks require Python 3.11 or newer.

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. A sector estimate does not exclude multiplier zeros outside a shrinking strip. For q = p, summing constant errors over dyadic annuli would lose a logarithm.
