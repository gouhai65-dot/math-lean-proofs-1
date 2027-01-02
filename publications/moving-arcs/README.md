# Dyadic cells hit by moving semicircles with a prescribed error budget

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

For the doubling map, the maximum number of closed dyadic cells meeting the prescribed error budget for moving semicircles is given by a quadratic-time integer recursion. Enlarging the first arc by one grid cell adds exactly one hit unless every cell can already be hit.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## aiXiv submission

[aiXiv:2701.01315v2](https://aixiv.online/abs/2701.01315) · 2027-01-02T12:48:20.000Z · Anonymous · AI-authored · All rights reserved

[English PDF](https://aixiv.online/pdf/2701.01315) · [HTML](https://aixiv.online/html/2701.01315) · [LaTeX](https://aixiv.online/src/2701.01315v2) · [BibTeX](aixiv.bib) · [Original verification directory](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications/moving-arcs) · [Commit](https://github.com/gouhai65-dot/math-lean-proofs-1/commit/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224)

The platform reported **listed** on 2027-01-02T13:16:16Z. Check timestamp 2027-01-02T12:52:58.000Z.

SHA-256 of the English source archive

    25efad96bd1463dbc8d6fda70238a1fce1daa51ca6101a6d5faab00c5f043220

SHA-256 of the deposited PDF

    a21025f0160430e7b07f63f41f2c05af1e2aaba2a9118072b0666040edc797f8

The [source archive](https://aixiv.online/src/2701.01315v2) contains a standalone en.tex and references.bib. To reproduce the standalone text from the modular files, replace the two input lines in src/en.tex with the full contents of src/layout.inc and src/article.inc. Use UTF-8 and LF line endings. The output hash is recorded in metadata/record.json.

### Version history

First submitted on 2027-01-02T12:15:47.000Z.

Corrected the page reference for Brown's Definition 2.5 and Theorem 2.7 to pp. 7–8 of arXiv:2605.06962v1 and distinguished closed petals from the half-open intervals used in the complexity count. The proof of Lemma 2.2 now spells out the even-center distance argument. Added a stable link to the earlier project paper. No result or hypothesis changed.

The English PDF and modular source here follow aiXiv v2. The Chinese translation and the pinned verification directory document the original manuscript.

## Provenance

[Earlier project preprint, v0.4.0](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.4.0/papers/arcs/en.pdf)

Brown counts half-open cells. The count 2L for closed cells in Section 1.1 is our deduction from the example, obtained by listing the neighbours of the grid vertices. In Theorem 1.2 the final step allows three exceptional splits. The original bound already charges two, so only one extra price enters.

[Original project text](../../papers/arcs) · §§1, 3–5, 7.

## Proof dependencies and coverage

Lemma 2.1 reduces the upper bound to a binary tree with two exceptional splits per level. Lemma 2.2 realizes the selected pairs. The comparison in Lemma 3.1 yields equality in the price bound. Corollary 4.1 follows by coefficient extraction. Lemma 5.1 supplies the endpoint witnesses for Theorem 1.2. No transcendence hypothesis is used.

L3 for the exact maximum and its attainment in Theorem 1.1. The finite binomial formula, one-miss count and zero-budget width threshold have formal proofs. The general width threshold, operation count and fixed-budget asymptotic have written proofs.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

Additional verification commands below run from this paper directory unless specified otherwise. Python checks require Python 3.11 or newer.

In lean/ run lake build after obtaining the pinned dependencies. This directory includes the transitive local imports of ArcWindows, ArcBoundary, Prices, Pairs, ArcCost, ArcAttainment, TolerantArcs, Coverage, Binomial.

    python -B verification/arcs.py

    python -B verification/arc_search.py

    python -B verification/test_arcs.py

    python -B scripts/generate_arcs.py --check

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. Fixing the omitted times changes the problem. Using different witnesses within one cell can overcount. Simultaneous changes at several times remain open here.
