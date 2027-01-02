# Short characters on subvarieties of algebraic tori

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

The excess of independent vanishing invariant forms over codimension gives a number of independent constant characters. Their heights have an optimal general exponent in the degree of the ambient subvariety. Multiplicative freeness improves the bound when the excess exceeds one.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## Provenance

[Original project text](../../papers/liouvillian) · 4819–5016.

## Proof dependencies and coverage

Lemma 2.1 supplies the gradients for simultaneous cuts in Lemma 3.1. Lemma 4.1 controls the lattice determinant. A packing argument gives Theorem 1.1, and the stopping component supplies Corollary 4.2. Section 5 gives the lower bounds.

L0. Written proofs over the complex numbers. No Schanuel hypothesis.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

Additional verification commands below run from this paper directory unless specified otherwise. Python checks require Python 3.11 or newer.

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. A bound on one relation does not suffice for a successive minimum. General sharpness does not imply sharpness under multiplicative freeness.
