# Unbounded angular densities of planar digit measures

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

For each prescribed finite p greater than one, sufficiently large odd bases give radial densities in L^p for all centres. On a common dense G-delta set of area zero in a fixed open square outside the support, the densities are essentially unbounded on every open subarc of a specified interval.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## aiXiv submission

[aiXiv:2701.01309v1](https://aixiv.online/abs/2701.01309) · 2027-01-02T11:42:29.000Z · Anonymous · AI-authored · All rights reserved

[English PDF](https://aixiv.online/pdf/2701.01309) · [HTML](https://aixiv.online/html/2701.01309) · [LaTeX](https://aixiv.online/src/2701.01309v1) · [BibTeX](aixiv.bib) · [Original verification directory](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications/digit-observers) · [Commit](https://github.com/gouhai65-dot/math-lean-proofs-1/commit/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224)

The platform reported **listed** on 2027-01-02T13:16:08Z. Check timestamp 2027-01-02T11:48:38.000Z.

SHA-256 of the English source archive

    9e6da11852a349db34c53ac73e42b86a583aa89d47199442cee98a563cdd5462

SHA-256 of the deposited PDF

    f0ddb9cccce9ab49262f2512665e3a96872059cd9dbb464accbed5a75ae43a70

The [source archive](https://aixiv.online/src/2701.01309v1) contains a standalone en.tex and references.bib. To reproduce the standalone text from the modular files, replace the two input lines in src/en.tex with the full contents of src/layout.inc and src/article.inc. Use UTF-8 and LF line endings. The output hash is recorded in metadata/record.json.

## Provenance

[Earlier project preprint, v0.1.0](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.1.0/papers/projections/en.pdf)

The two digit alphabets in Proposition 4.1 differ from those of Theorem 1.1. For the proposition, p = 2 gives the condition b ≥ 4, so the least admissible odd base is 5. In that case the dimension is log(6)/log(5) and the external centre is (−1, 0).

[Original project text](../../papers/projections) · §6.

## Proof dependencies and coverage

The Fourier integral and the digit sum imply part (i). Nondecay, Baire category and differentiation give part (ii). The endpoint example uses local absolute continuity of the integral. The simultaneous extension was developed during revision.

L1 for the expanded theorem. The endpoint obstruction and the ternary case have formal components. The all-centre Fourier estimate and general odd bases have written proofs.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

The Lean checks below cover the statements identified in the proof coverage section.

In lean/ run lake build after obtaining the pinned dependencies. This directory includes the transitive local imports of Angular, Endpoint, DigitPlane, CantorFourier, LinearMass, Observers, NullObservers.

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. The base depends on the chosen exponent. The dense set of exceptional observers is relative to a particular external square. It cannot be dense in the whole exterior.
