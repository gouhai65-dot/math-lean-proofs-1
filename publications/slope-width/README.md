# The minimum width of exponential systems for zeros with algebraic frequencies

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

For the stated irreducible mixed Laurent equations with algebraic frequencies the rank of the frequency differences is the minimum serial width under the numerical Schanuel inequality. The note treats joint costs and finite tests for proportional roots.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## aiXiv submission

[aiXiv:2701.01329v1](https://aixiv.online/abs/2701.01329) · 2027-01-02T13:09:41.000Z · Anonymous · AI-authored · All rights reserved

[English PDF](https://aixiv.online/pdf/2701.01329) · [HTML](https://aixiv.online/html/2701.01329) · [LaTeX](https://aixiv.online/src/2701.01329v1) · [BibTeX](aixiv.bib) · [Original verification directory](https://github.com/gouhai65-dot/math-lean-proofs-1/tree/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/publications/slope-width) · [Commit](https://github.com/gouhai65-dot/math-lean-proofs-1/commit/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224)

The platform reported **listed** on 2027-01-02T13:16:26Z. Check timestamp 2027-01-02T13:13:52.000Z.

SHA-256 of the English source archive

    81f026a8b1b38de6708f05af13835e441c3818c62e2c880edb93eace10dfbf44

SHA-256 of the deposited PDF

    a50d40ba22dc71d5fc9a7173a634f9b4b32596f065b0dee1f8337f90399ca21a

The [source archive](https://aixiv.online/src/2701.01329v1) contains a standalone en.tex and references.bib. To reproduce the standalone text from the modular files, replace the two input lines in src/en.tex with the full contents of src/layout.inc and src/article.inc. Use UTF-8 and LF line endings. The output hash is recorded in metadata/record.json.

## Provenance

[Earlier project preprint, v0.15.0](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.15.0/papers/liouvillian/en.pdf)

The paper takes the complex Schanuel inequality as an explicit hypothesis. The [upstream Lean statement and proof entry point](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) and [Sutherland’s verification report](https://math.mit.edu/~drew/schanuel/) document the external input. Those checks cover the upstream statements. The proof coverage below concerns the results of this paper.

[Earlier text at the verification commit](https://github.com/gouhai65-dot/math-lean-proofs-1/blob/14b45fe94ef2ca1910c3ce1aa2aa91050f7e5224/papers/liouvillian/en.pdf)

In Lemma 2.2 the substituted equations have coefficients in $K_T$, since the entries of $v$ and $\exp v$ belong to that field. They vanish at the tuple defining its algebraic locus, so they lie in the defining ideal over $K_T$. The argument takes (SC) as a hypothesis throughout. It does not use the cited external Lean file to establish (SC). The two references to Henriksson use the titles on the PDFs [Roots-v1.pdf](https://doi.org/10.5281/zenodo.25138081) and [Powers-v1.pdf](https://doi.org/10.5281/zenodo.25138599).

[Original project text](../../papers/liouvillian) · §§2, 10, 15.

## Proof dependencies and coverage

The intersection and step lemmas, Laurent support widths and the direct sum argument imply the system bound. Finite-index character norms and Hadamard factorization give the ratio test. Both results were derived in the present comparison with Wang, after the project preprint.

L0 for the new results. Conditional on the numerical Schanuel inequality. Earlier Lean proofs cover selected structural ingredients only.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

The new theorems have written proofs. No Lean or numerical certificate is claimed for them.

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. Counting unnormalized frequencies can overestimate width. Proportional roots must be identified before adding the costs of distinct classes.
