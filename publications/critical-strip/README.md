# A sharp remainder for zeros of exponential polynomials in a single critical strip

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

Counting with multiplicity in a single critical strip has remainder of order R^(q-p). The sector expansion and the example concerning low-degree ties delimit the result.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## aiXiv submission

[aiXiv:2701.01305v2](https://aixiv.online/abs/2701.01305) · 2027-01-02T12:05:10.000Z · Anonymous · AI-authored · All rights reserved

[English PDF](https://aixiv.online/pdf/2701.01305) · [HTML](https://aixiv.online/html/2701.01305) · [LaTeX](https://aixiv.online/src/2701.01305v2) · [BibTeX](aixiv.bib) · [Original verification directory](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications/critical-strip) · [Commit](https://github.com/gouhai65-dot/math-lean-proofs-1/commit/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224)

The platform reported **listed** on 2027-01-02T13:10:42Z. Check timestamp 2027-01-02T12:11:11.000Z.

SHA-256 of the English source archive

    8124781a43c2155f159a58fb5db62fd861ec875036a7f54bc23421793a238e62

SHA-256 of the deposited PDF

    df27aff0b366497d43911ccab74dd7d34161fb2c32230aec73699b0c6ebd32cb

The [source archive](https://aixiv.online/src/2701.01305v2) contains a standalone en.tex and references.bib. To reproduce the standalone text from the modular files, replace the two input lines in src/en.tex with the full contents of src/layout.inc and src/article.inc. Use UTF-8 and LF line endings. The output hash is recorded in metadata/record.json.

### Version history

First submitted on 2027-01-02T11:31:46.000Z.

The downloadable v1 archive contained the two .inc files, but the check did not see their contents. The full manuscript is now in en.tex and was built independently. We explicitly credit the product obstruction in Example 3.4 and the discussion of Problem 2, spell out the d=0 consequence of distinctness modulo constants, and display the normalized sum, phase shifts and bounded argument of the removed coefficient in the proof of Theorem 3.1. The statements are unchanged.

The English PDF and modular source here follow aiXiv v2. The Chinese translation and the pinned verification directory document the original manuscript.

## Provenance

[Earlier project preprint, v0.15.0](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.15.0/papers/liouvillian/en.pdf)

The optimal remainder in Theorem 1.1 is measured from the displayed leading term alone. When p = q the bound is O(1). The expansion in a fixed sector in Theorem 3.1 can retain additional lower powers. The product obstruction for positive q − p was already known.

[Original project text](../../papers/liouvillian) · 2077–2211.

## Proof dependencies and coverage

Lemma 2.1 controls small values. Theorem 3.1 uses uniform finiteness for restricted analytic functions with the exponential. Rouché's theorem transfers the sector count to a strip. The example in Section 5 includes a secondary asymptotic of order sqrt(R log R) from this revision.

L0. Written proofs. No Schanuel input.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

The new theorems have written proofs. No Lean or numerical certificate is claimed for them.

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. A sector estimate does not exclude multiplier zeros outside a shrinking strip. For q = p, summing constant errors over dyadic annuli would lose a logarithm.
