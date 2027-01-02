# Short characters on subvarieties of algebraic tori

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

The excess of independent vanishing invariant forms over codimension gives a number of independent constant characters. Their heights have an optimal general exponent in the degree of the ambient subvariety. Multiplicative freeness improves the bound when the excess exceeds one.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## aiXiv submission

[aiXiv:2701.01326v1](https://aixiv.online/abs/2701.01326) · 2027-01-02T12:59:06.000Z · Anonymous · AI-authored · All rights reserved

[English PDF](https://aixiv.online/pdf/2701.01326) · [HTML](https://aixiv.online/html/2701.01326) · [LaTeX](https://aixiv.online/src/2701.01326v1) · [BibTeX](aixiv.bib) · [Original verification directory](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications/short-characters) · [Commit](https://github.com/gouhai65-dot/math-lean-proofs-1/commit/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224)

The platform reported **listed** on 2027-01-02T13:16:22Z. Check timestamp 2027-01-02T13:13:45.000Z.

SHA-256 of the English source archive

    30f4e589d8a67c436b19ba81378a01b9427444603bed768e4ae009b338c0f09f

SHA-256 of the deposited PDF

    5b86ec03b959cea7e61ee69928783a48f7713fe5fc140571f4f92610cd422afc

The [source archive](https://aixiv.online/src/2701.01326v1) contains a standalone en.tex and references.bib. To reproduce the standalone text from the modular files, replace the two input lines in src/en.tex with the full contents of src/layout.inc and src/article.inc. Use UTF-8 and LF line endings. The output hash is recorded in metadata/record.json.

## Provenance

[Earlier project preprint, v0.15.0](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.15.0/papers/liouvillian/en.pdf)

[Earlier text at the verification commit](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/papers/liouvillian/en.pdf)

**Details for Lemma 2.1.** Each row paired with the column U has value $U_i^q$ both before and after replacement. For a difference row $U_i e_j-U_j e_i$, contract the alternating product of $e_i,e_j$ and the other $c-1$ rows with U. This product vanishes in rank $c$. Its contraction expresses the determinant with the difference row as a sum of minors multiplied by the other row pairings, up to signs. Every summand lies in $(U_1^q,\ldots,U_c^q)$. Replacing the rows one at a time therefore preserves the determinant modulo this ideal.

At a different selected point Q every squared combination lies in the square of the maximal ideal. In the tensor product used in the proof, choose a coordinate with $P_i\ne Q_i$. The element $U_i-V_i$ is a nonzero scalar plus a nilpotent, hence invertible. The adjugate identity makes the determinant vanish in that tensor product. Applying a linear functional in the first factor preserves this vanishing modulo the square of the ideal at Q.

**Corollary 4.2.** By Lemma 4.1, a form in L vanishes on Z exactly when it annihilates the Lie algebra of H. Thus $b_Z$ is the rank of the restrictions of these forms to that Lie algebra. Their common kernel there is the Lie algebra of the intersection of H and J.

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
