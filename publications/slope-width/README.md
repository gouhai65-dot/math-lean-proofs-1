# The minimum width of exponential systems for zeros with algebraic frequencies

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

For the stated irreducible mixed Laurent equations with algebraic frequencies the rank of the frequency differences is the minimum serial width under the numerical Schanuel inequality. The note treats joint costs and finite tests for proportional roots.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## Provenance

[Original project text](../../papers/liouvillian) · §§2, 10, 15.

## Proof dependencies and coverage

The intersection and step lemmas, Laurent support widths and the direct sum argument imply the system bound. Finite-index character norms and Hadamard factorization give the ratio test. Both results were derived in the present comparison with Wang, after the project preprint.

L0 for the new results. Conditional on the numerical Schanuel inequality. Earlier Lean proofs cover selected structural ingredients only.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

Additional verification commands below run from this paper directory unless specified otherwise. Python checks require Python 3.11 or newer.

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. Counting unnormalized frequencies can overestimate width. Proportional roots must be identified before adding the costs of distinct classes.
