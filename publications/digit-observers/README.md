# Unbounded angular densities of planar digit measures

Anonymous · Arithmetic and Fractals Project

Manuscript 0.2.0 · 2027-01-02. English preprint and verification materials.

For each prescribed finite p greater than one, sufficiently large odd bases give radial densities in L^p for all centres. On a common dense G-delta set of area zero in a fixed open square outside the support, the densities are essentially unbounded on every open subarc of a specified interval.

[English PDF](en.pdf) · [中文 PDF](zh.pdf) · [Research summary](research-summary.md) · [English source](src/en.tex) · [Bibliography](references.bib)

## Provenance

[Original project text](../../papers/projections) · §6.

## Proof dependencies and coverage

The Fourier integral and the digit sum imply part (i). Nondecay, Baire category and differentiation give part (ii). The endpoint example uses local absolute continuity of the integral. The simultaneous extension was developed during revision.

L1 for the expanded theorem. The endpoint obstruction and the ternary case have formal components. The all-centre Fourier estimate and general odd bases have written proofs.

## Reproduction

From the src directory run the following command three times with XeLaTeX and a recent TeX Live distribution. The bundled layout uses Latin Modern. The references in article.inc use the keys in references.bib.

    xelatex -no-shell-escape -halt-on-error en.tex

Additional verification commands below run from this paper directory unless specified otherwise. Python checks require Python 3.11 or newer.

In lean/ run lake build after obtaining the pinned dependencies. This directory includes the transitive local imports of Angular, Endpoint, DigitPlane, CantorFourier, LinearMass, Observers, NullObservers.

## Research contributions and verification

The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.

AI contribution is classified as ai-authored. The base depends on the chosen exponent. The dense set of exceptional observers is relative to a particular external square. It cannot be dense in the whole exterior.
