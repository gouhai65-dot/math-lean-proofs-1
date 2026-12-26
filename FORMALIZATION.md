# Proof status

[Paper](papers/projections/en.pdf) · [Chinese edition](papers/projections/zh.pdf) · [Audit script](scripts/check_lean.py) · [Full list of checked names](lean/Audit.lean)

The toolchain is [Lean 4.37.1](lean/lean-toolchain) with [Mathlib commit 58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The [manifest](lean/lake-manifest.json) fixes the transitive package revisions.

## Which statements have proofs?

A completed row describes the precise statement in that row. It does not extend to all theorems in the cited section.

| Mathematical statement | Lean declaration or source | Status |
| --- | --- | --- |
| The independent digit law has angular mass at least $2^{-n}$ in the interval of radians $[0,b^{-n}]$ from $(-1,0)$. | [Angular.arc_lower](lean/ExactResults/Angular.lean) | FORMALIZED |
| The base-nine example excludes square integrability. For every fixed finite $p>1$ an odd base and an alphabet size exist that exclude that exponent. The log digit-count ratio exceeds one. | [Angular.base_nine and Angular.no_uniform_exponent](lean/ExactResults/Angular.lean) | FORMALIZED |
| For conjugate $p,q$ the same obstruction holds throughout $2^q\le b$, **including equality**. | [Endpoint.no_density_including_endpoint](lean/ExactResults/Endpoint.lean) | FORMALIZED |
| The four equally likely digit pairs generate a probability on infinite words. The first-letter decomposition is exact. | [DigitPlane.prepend_law and DigitPlane.integral_first](lean/ExactResults/DigitPlane.lean) | FORMALIZED |
| For every integer numerator and positive natural denominator the line law of $Y-tX$ at the corresponding rational slope is not absolutely continuous. | [CantorFourier.rational_projection](lean/ExactResults/CantorFourier.lean) | FORMALIZED |
| Open sets of high local mass ratio meet every neighbourhood of the interval attractor when the line law fails absolute continuity. | [LinearMass.peaks_open and LinearMass.peaks_near](lean/ExactResults/LinearMass.lean) | FORMALIZED |
| There is a nonempty dense $G_\delta$ of observers in the specified open square whose angle laws have arbitrarily high mass ratios in every open subarc. No extended-valued upper semicontinuous density exists there. | [Observers.cantor_observers](lean/ExactResults/Observers.lean) | FORMALIZED |
| Every representing density on that arc is essentially unbounded in every open subarc. | [Observers.no_essential_bound](lean/ExactResults/Observers.lean) | FORMALIZED |
| Identification of the log digit-count ratios with Hausdorff dimension and the transfer between a circle and its radian chart. | Written proof in the paper | PENDING |
| Absolute continuity, exact dimensionality of conditionals and typical set slices in Theorems 1.1 and 1.2. | Written proof in the paper | PENDING |
| Area zero of the particular residual set constructed in Section 6. | Written proof in Section 7 | PENDING |

Propositions and theorems that combine a completed obstruction with an unformalized dimension or density-existence assertion have **PARTIAL** overall coverage. None of the completed statements assumes the main projection theorem. In particular the density obstructions do not supply an existence proof for a density.

## Interpretation of the two models

**Odd bases.** The first sample space is the product of independent infinite sequences with uniform letters in `Fin m` and `Fin 2`. Digits start at index zero and have weight $b^{-(i+1)}$. The angle is $\arctan(Y/(1+X))$. The obstruction is formulated using existence of a nonnegative real function in the corresponding Lebesgue space which represents the angle measure on every finite-length measurable set. The statement about $m$ as a function of $p$ is existential after $p$ has been fixed.

**Cantor product.** An independent uniform letter in `Fin 4` is mapped in order to $(0,0),(0,2),(2,0),(2,2)$, with base three on both coordinates. Both coordinates lie between zero and one. Observers range over the open square $(-11/10,-9/10)^2$, with its relative topology. The obstruction is on the interval of angles $(\arctan 1,\arctan(3/2))$. The proof works with the angle distribution of the actual random point. Upper semicontinuity is relative to that interval. An extended-valued representative must give the correct nonnegative integral on every measurable subset of it. No measurability assumption is needed to derive the contradiction under that identity.

## Trust and rerunning

```sh
python3 -B scripts/check_lean.py --cache --output build/axioms.json
```

The script checks the declared file list and the pinned revisions, runs `lake build` and evaluates [Audit.lean](lean/Audit.lean) with `lake env lean`. Its audit covers all the named theorems, lemmas and instances in this edition. It fails on missing reports or an unlisted axiom. The accepted set is propositional extensionality (`propext`), classical choice (`Classical.choice`) and quotient soundness (`Quot.sound`). No custom axiom or native decision oracle is used.

This check trusts the Lean kernel, the pinned installation and the imported compiled libraries. Fetching the Mathlib cache avoids rebuilding Mathlib from source. The checker does not turn the published external analytic theorems into kernel-verified statements. A successful build also does not establish equivalence to mathematical prose by itself. The statement descriptions above specify the model and the limits of the translation.
