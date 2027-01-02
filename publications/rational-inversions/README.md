# Divisor constraints on rational exponential inversions

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

Under the numerical Schanuel inequality, the signed orders of finite zeros and poles govern which rational exponential inversions can introduce independent target roots in one construction.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## aiXiv submission

[aiXiv:2701.01317v1](https://aixiv.online/abs/2701.01317) · 2027-01-02T12:26:35.000Z · Anonymous · AI-authored · All rights reserved

[English PDF](https://aixiv.online/pdf/2701.01317) · [HTML](https://aixiv.online/html/2701.01317) · [LaTeX](https://aixiv.online/src/2701.01317v1) · [BibTeX](aixiv.bib) · [Original verification directory](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications/rational-inversions) · [Commit](https://github.com/gouhai65-dot/math-lean-proofs-1/commit/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224)

The platform reported **listed** on 2027-01-02T13:16:18Z. Check timestamp 2027-01-02T12:37:59.000Z.

SHA-256 of the English source archive

    52d740b833dd94a2fa20319e36099ee3a55e80e4c135a9ad996004ac9eff37bb

SHA-256 of the deposited PDF

    1e52925b873ec426c33ad5a31e2d16b5662186b558d94b9eb8a86af335b888d0

The [source archive](https://aixiv.online/src/2701.01317v1) contains a standalone en.tex and references.bib. To reproduce the standalone text from the modular files, replace the two input lines in src/en.tex with the full contents of src/layout.inc and src/article.inc. Use UTF-8 and LF line endings. The output hash is recorded in metadata/record.json.

## Provenance

[Earlier project preprint, v0.15.0](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.15.0/papers/liouvillian/en.pdf)

The paper takes the complex Schanuel inequality as an explicit hypothesis. The [upstream Lean statement and proof entry point](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) and [Sutherland’s verification report](https://math.mit.edu/~drew/schanuel/) document the external input. Those checks cover the upstream statements. The proof coverage below concerns the results of this paper.

[Earlier text at the verification commit](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/papers/liouvillian/en.pdf) The original discussion is in Theorem 41.4 and Corollary 41.5. Obtaining the target set means that every target belongs to the final field. In the factorization step of Lemma 2.2 a constant rational function would make the left side constant while the right side varies.

[Original project text](../../papers/liouvillian) · §41.4–41.5.

## Proof dependencies and coverage

Lemma 2.1 and the rank bound imply Lemma 2.2 by comparing affine linear divisors. The new matching formulation iterates that lemma. Ordinary Lambert inversion permits a single finite order.

L1. The field argument assumes the numerical Schanuel inequality. Matching.lean checks the injection given the transition hypotheses, the cardinal inequality and the integer sign obstruction.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

The Lean checks below cover the statements identified in the proof coverage section.

Use lake env lean Matching.lean from lean/ with the locked Mathlib dependencies.

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. Counting distinct points of the divisor loses signs and multiplicities. The sufficiency argument allows a free choice of coefficients and solution at each admissible step.
