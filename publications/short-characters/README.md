# Short characters on subvarieties of algebraic tori

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

The excess of independent vanishing invariant forms over codimension gives a number of independent constant characters. Their heights have an optimal general exponent in the degree of the ambient subvariety. Multiplicative freeness improves the bound when the excess exceeds one.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## aiXiv submission

[aiXiv:2701.01326v1](https://aixiv.online/abs/2701.01326) · 2027-01-02T12:59:06.000Z · Anonymous · AI-authored · All rights reserved

[English PDF](https://aixiv.online/pdf/2701.01326) · [HTML](https://aixiv.online/html/2701.01326) · [LaTeX](https://aixiv.online/src/2701.01326v1) · [BibTeX](aixiv.bib) · [Original verification directory](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications/short-characters) · [Commit](https://github.com/gouhai65-dot/math-lean-proofs-1/commit/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224)

The platform reported **checking** on 2027-01-02T13:11:04Z. No separate check timestamp was returned for this version.

SHA-256 of the English source archive

    30f4e589d8a67c436b19ba81378a01b9427444603bed768e4ae009b338c0f09f

SHA-256 of the deposited PDF

    5b86ec03b959cea7e61ee69928783a48f7713fe5fc140571f4f92610cd422afc

The [source archive](https://aixiv.online/src/2701.01326v1) contains a standalone en.tex and references.bib. To reproduce the standalone text from the modular files, replace the two input lines in src/en.tex with the full contents of src/layout.inc and src/article.inc. Use UTF-8 and LF line endings. The output hash is recorded in metadata/record.json.

## Provenance

[Earlier project preprint, v0.15.0](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.15.0/papers/liouvillian/en.pdf)

[Original project text](../../papers/liouvillian) · 4819–5016.

## Proof dependencies and coverage

Lemma 2.1 supplies the gradients for simultaneous cuts in Lemma 3.1. Lemma 4.1 controls the lattice determinant. A packing argument gives Theorem 1.1, and the stopping component supplies Corollary 4.2. Section 5 gives the lower bounds.

L0. Written proofs over the complex numbers. No Schanuel hypothesis.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

The new theorems have written proofs. No Lean or numerical certificate is claimed for them.

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. A bound on one relation does not suffice for a successive minimum. General sharpness does not imply sharpness under multiplicative freeness.
