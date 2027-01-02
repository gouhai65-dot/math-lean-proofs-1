# Sharp boundary terms for Roman domination on cylindrical grids

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

Two triples attain the integer lower bound for [k]-Roman domination on cylindrical grids. A fixed-length dual weighting yields the optimal constants 1/10 and 6/55 for all lengths and lengths at least three, respectively.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## aiXiv submission

[aiXiv:2701.01320v1](https://aixiv.online/abs/2701.01320) · 2027-01-02T12:37:40.000Z · Anonymous · AI-authored · All rights reserved

[English PDF](https://aixiv.online/pdf/2701.01320) · [HTML](https://aixiv.online/html/2701.01320) · [LaTeX](https://aixiv.online/src/2701.01320v1) · [BibTeX](aixiv.bib) · [Original verification directory](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications/roman-cylinders) · [Commit](https://github.com/gouhai65-dot/math-lean-proofs-1/commit/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224)

The platform reported **listed** on 2027-01-02T13:11:02Z. Check timestamp 2027-01-02T12:44:39.000Z.

SHA-256 of the English source archive

    c32206aadd3ac9806a2e7e770c44826be411e78b5fab80f6bdaf1ecd54b75a3b

SHA-256 of the deposited PDF

    0a749792ef6e8b552fc03ce9babf901735abf834df269b1b793b80ee4d210001

The [source archive](https://aixiv.online/src/2701.01320v1) contains a standalone en.tex and references.bib. To reproduce the standalone text from the modular files, replace the two input lines in src/en.tex with the full contents of src/layout.inc and src/article.inc. Use UTF-8 and LF line endings. The output hash is recorded in metadata/record.json.

## Provenance

[Earlier project preprint, v0.10.0](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.10.0/papers/cylinders/en.pdf)

For each length the optimal correction is uniform over strengths. The optimum at a prescribed strength remains open in general. In the equality argument the chosen end has weight at least two, and its zero slack gives 3w₁ ≤ M ≤ 8, forcing w₁ = 2. The original declarations are in [Cylinders.lean](lean/ExactResults/Cylinders.lean). The subsequent [fixed-length proof](lean/FixedLength.lean) covers the lower bound in Proposition 4.1 under the root hypothesis.

[Original project text](../../papers/cylinders) · §§1–4.

## Proof dependencies and coverage

Same-cycle deficit distribution gives the layer bound. Summing the slacks gives the integer classification. The positive solution of a tridiagonal recurrence gives the fixed-length profile and both uniform constants. The final rigidity corollary uses Brezovnik and Žerovnik, Theorem 2.

L3 for Theorems 1.1 and 1.2. FixedLength.lean proves the lower bound from legal labellings for a root of the quadratic in (-1,0). Sharpness at each fixed length and minimization over lengths have written proofs. The finite script is an independent check.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

Additional verification commands below run from this paper directory unless specified otherwise. Python checks require Python 3.11 or newer.

In lean/ run lake build after obtaining the pinned dependencies. This directory includes the transitive local imports of Cylinders.

The [research summary](research-summary.md) describes the manuscript at the time of writing. A later [Lean supplement](lean/FixedLength.lean) proves the fixed-length lower bound under the root hypothesis. After the build, run the following command in lean/ to check the supplement.

    lake env lean FixedLength.lean

The [axiom report](verification/FixedLength-axioms.txt) covers six theorems. The final theorem starts from the legality predicate. Existence of the root, the rounding argument for sharpness and the minimization over lengths remain outside this theorem.

    python -B research-audit/referee-reports/special/cylinder_certificate.py

    python -B verification/test_cylinders.py

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. A global deficit count drops the endpoint data. Sharpness for variable strength does not determine the optimum for every fixed strength.
