# Proof status

For the two toolchains, assumptions, and the L0–L4 scale of this audit, see the [replay report](research-audit/FORMALIZATION.md). Historical coverage labels below retain their original definitions.

[Liouvillian closure](papers/liouvillian/en.pdf) · [Riccati and Bessel](papers/bessel/en.pdf) · [Palindromes](papers/palindromes/en.pdf) · [Seven perimeters](papers/seven/en.pdf) · [Ellipses](papers/ellipses/en.pdf) · [Cylinders](papers/cylinders/en.pdf) · [Signed growth](papers/directions/en.pdf) · [Flint–Hills series](papers/flint/en.pdf) · [Moving quadratic targets](papers/quadratic/en.pdf) · [Three phases](papers/sector/en.pdf) · [Prescribed exponents](papers/exponents/en.pdf) · [Moving arcs](papers/arcs/en.pdf) · [Planar projections](papers/projections/en.pdf) · [Translated sums](papers/tents/en.pdf) · [Radial returns](papers/radial/en.pdf) · [Audit script](scripts/check_lean.py) · [Full list of checked names](lean/Audit.lean)

The toolchain is [Lean 4.37.1](lean/lean-toolchain) with [Mathlib commit 58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The [manifest](lean/lake-manifest.json) fixes the transitive package revisions.

## Liouvillian closure and exponential systems

[Paper](papers/liouvillian/en.pdf) · [中文论文](papers/liouvillian/zh.pdf) · [Guide](docs/liouvillian.md) · [Full inventory](docs/liouvillian/RESULTS.json) · [Tests](verification/test_liouvillian.py)

Version 0.15.0 adds 804 named declarations in 82 modules, bringing the main audit to 2,146. Every declaration is listed in [Audit.lean](lean/Audit.lean). In this build `SC` is a statement about finite rationally independent families in the ordinary complex exponential field. Where needed it is a theorem argument. An axiom report alone cannot detect such an argument.

|Selected modules|What to look for|
|---|---|
|[Basic](lean/ExactResults/LiouvillianBasic.lean), [Tower](lean/ExactResults/LiouvillianTower.lean), [Closure](lean/ExactResults/LiouvillianClosure.lean)|Numerical statement, all logarithm branches, finite tower coverage and the rank increment in a strict step.|
|[Main](lean/ExactResults/LiouvillianMain.lean), [Applications](lean/ExactResults/LiouvillianApplications.lean), [CurveDegree](lean/ExactResults/LiouvillianCurveDegree.lean)|Transfer, rational rank, the relation ideal, mixed curves and the normalized separation test.|
|[Tangent](lean/ExactResults/LiouvillianTangent.lean), [TangentAnalytic](lean/ExactResults/LiouvillianTangentAnalytic.lean), [TangentRoots](lean/ExactResults/LiouvillianTangentRoots.lean), [Disjoint](lean/ExactResults/LiouvillianDisjoint.lean)|Exponential reduction, positive-root enumeration, independence over the ordinary closure, disjoint subfamilies and countable transcendence degree.|
|[PowerUniversal](lean/ExactResults/LiouvillianPowerUniversal.lean), [PowerTower](lean/ExactResults/LiouvillianPowerTower.lean)|Relative independence and logarithm witnesses for nonrational self-power values with algebraic target.|
|[FieldThreshold](lean/ExactResults/LiouvillianFieldThreshold.lean), [RowMatrix](lean/ExactResults/LiouvillianRowMatrix.lean), [Incidence](lean/ExactResults/LiouvillianIncidence.lean)|Widths, rank and order arguments under the given system or matrix assumptions. The general analytic realization is a paper proof.|
|[CharacterCount](lean/ExactResults/LiouvillianCharacterCount.lean)|The quasipolynomial count for a specified character system. The reduction from moving varieties and the interpolation application have written proofs.|

The [additional replay](scripts/liouvillian/README.md) uses Lean 4.34.1 and a separately pinned Mathlib. The [bridge and applications](scripts/liouvillian/Unconditional.lean) start by assigning `OAI.NumberTheory.Transcendence.schanuel` to `Liouvillian.SC`. The [reference report](scripts/liouvillian/replay.json) lists 838 axiom checks, including 33 entry points and the external theorem. These overlap the main audit. The source of the numerical theorem is [OpenAI's pinned development](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean). The optional build uses a checked import split and runs separately from CI.

The sharp strip estimates, surface arguments, the general moving-power theorem and the new applications in Section 41, including the ordinary Lambert $W$ exclusion, have written proofs. [Dependencies](docs/liouvillian/DEPENDENCIES.md) lists the numerical and geometric hypotheses.

## Monomial Riccati equations and Bessel zeros

[Paper](papers/bessel/en.pdf) · [中文论文](papers/bessel/zh.pdf) · [Guide](docs/bessel.md) · [Tests](verification/test_bessel.py)

Version 0.14.0 added 48 declarations, bringing the audit to 1,342.

| Module | Lean statement and inputs |
| --- | --- |
| [BesselODE](lean/ExactResults/BesselODE.lean) | Twenty declarations about complex solutions of the first-order system. They include the logarithmic derivative, constant Wronskian, pole limit, transfer, rotation and cross-ratio. The normalized existence and uniqueness result starts with a fundamental frame. |
| [BesselRank](lean/ExactResults/BesselRank.lean) | Eleven declarations. `rank_obstruction` proves the field inequality $3r+\ell\le s+m$ for character rescaling under the explicit independence and parameter hypotheses. `simultaneous_rank` handles adapted triangular blocks. `numerical_transfer` and `independent_abscissae` use an independent tuple of the required size algebraic over the observations. |
| [BesselLattice](lean/ExactResults/BesselLattice.lean) | Eleven declarations. `consecutive_excluded` handles both orders and both mixed directions, given the grid conditions, root cutoffs, error estimates and same-order difference bound of Section 6. The predicates and `disjoint` specify the cases precisely. |
| [BesselPhase](lean/ExactResults/BesselPhase.lean) | Six declarations. `quadratic_finite` proves finiteness for integer pairs satisfying the two limits and a quadratic irrational slope. The proof uses Mathlib's transcendence of $\pi$. The module also proves the three-determinant identity and correction cancellation. |

The construction of the fundamental functions, Hankel and Prüfer estimates, joint differential group, geometric specialization, logarithm approximation and the full analytic theorems have written proofs. The numerical lower bound in Section 9 is a conjecture. No Lean proof of that lower bound or of the complete Bessel statements is claimed.

## Palindromic Dirichlet series

[Paper](papers/palindromes/en.pdf) · [中文论文](papers/palindromes/zh.pdf) · [Palindrome module](lean/ExactResults/Palindrome.lean) · [Finite checks](docs/palindromes.md)

Version 0.13.0 added 14 declarations, bringing the audit to 1,294.

- **Finite recovery.** `endpoint_recovery` proves equality of the two real tables from equal margins and the endpoint equations in Section 4 at orders 1 through $b-1$. It includes the finite moment argument in `table_recovery`. The deduction of these equations from residue data is a written proof.
- **Nonvanishing and order.** `leading_ne_zero` proves nonvanishing of the explicit expression for all bases and all indices. For an arbitrary meromorphic germ, `pole_order_of_limit` assumes the specified normalised limit and proves the order. The existence of the continuation and the limit are outside this module. `ContinuationTarget` is a proposition definition only.
- **Centred moments.** `padded_quadratic` and `normalized_second_moment` evaluate recursive finite digit averages for every length, including zero. Equivalence to a digit-list implementation is outside this argument.
- **Other results.** The cumulant classification, natural boundary, zero distribution, smoothing, special values and transcendence results are written proofs. The project does not require an upstream independence proof to build.

## Seven ellipse perimeters

[Paper](papers/seven/en.pdf) · [中文论文](papers/seven/zh.pdf) · [Independent tests](verification/test_seven.py) · [Upstream evidence and limitations](docs/seven.md)

Version 0.12.0 added 16 declarations to the local audit, bringing it to 1,280. The following are distinct claims.

- **Complete local proof of Proposition 2.1.** [EllipseSeven](lean/ExactResults/EllipseSeven.lean) proves `measured_seven_field` and `measured_seven_iff` for the full speed integrals. The input consists of two positive scales, two positive complementary pairs in the base real subfield and the index of the omitted length. `measuredFour_parameters` identifies these with the parameter family. All four missing coefficients are proved nonzero using actual inequalities. No non-CM or independence hypothesis occurs in the equivalence.
- **Algebraic deduction.** [EllipseModular](lean/ExactResults/EllipseModular.lean) proves `modular_projection`, `modular_to_periods`, `replace_common_period` and `modular_full_and_triples`. They keep the input independence tuple, the three value equations, the determinant equations and the appropriate row and quadratic data as explicit arguments. The coordinates use $u=2E$ and $v=2(K_c-E_c)$.
- **Written and external steps.** Theorem 1.1 cites the upstream mathematical theorem. Its analytic application, the rational isogeny classification, the construction and restriction of the measured blocks, the field-extension degree and Section 4 on translated functions are written proofs. The local project does not import the upstream library. No targeted upstream axiom audit or end-to-end Lean proof of Theorem 1.1 is claimed.

## Ellipse perimeters

[Paper in English](papers/ellipses/en.pdf) · [中文论文](papers/ellipses/zh.pdf) · [Computations](docs/ellipses.md) · [Independent tests](verification/test_ellipses.py)

The 17 modules below export 137 audited declarations. Each namespace is `ExactResults.` followed by the module name. The formal perimeter is the integral of Euclidean speed over a full turn. The area is the oriented integral of the parametrization. Equivalence to length by polygonal approximation and area by planar measure is outside this development.

| Scope | Lean statements and hypotheses |
|---|---|
| Theorem 1.1, complete | [EllipseFamily](lean/ExactResults/EllipseFamily.lean) defines `familyQuadric` with the four actual lengths. `perimeter_family` assumes only real $p>q>0$. `perimeter_two_families` eliminates $\pi$ for any two admissible pairs. Neither uses a period hypothesis. |
| Section 1, integral formulas | [EllipseAnalysis](lean/ExactResults/EllipseAnalysis.lean) proves both Landen formulas and the orbit recurrence. [EllipseGeometry](lean/ExactResults/EllipseGeometry.lean) proves the measurement formulas and `perimeter_example`. [EllipseLegendre](lean/ExactResults/EllipseLegendre.lean) proves Lemma 1.2 by iteration and an error bound, without evaluating the singular endpoint. |
| Integer and self-complementary examples | [EllipseInteger](lean/ExactResults/EllipseInteger.lean) and [EllipseEight](lean/ExactResults/EllipseEight.lean) prove both numerical specializations and `perimeter_eight`, a homogeneous identity among the eight integrals. |
| Section 2, analytic and algebraic components | [EllipseRelations](lean/ExactResults/EllipseRelations.lean) verifies the cubic, discriminant and elimination identities. [EllipseLattice](lean/ExactResults/EllipseLattice.lean) assumes a primitive of $-\wp$ off the given lattice and proves base point independence, uniqueness and additivity of its increments. `increment_half` also requires oddness and a half-point off the lattice. |
| Circle and noncircle | [EllipseCircle](lean/ExactResults/EllipseCircle.lean) proves `circle_trdeg` for every positive real algebraic radius. `trdeg_classification` is conditional on `PeriodInput` in the noncircular case. [EllipseBridge](lean/ExactResults/EllipseBridge.lean) records the full period and quasi-period identities in `PeriodData`. One branch needs four independent entries. The other needs two independent entries and explicit CM character equations. |
| Five-value and integer kernels | [EllipseCMKernel](lean/ExactResults/EllipseCMKernel.lean) proves the substitution lemma and primality. [EllipsePeriodKernel](lean/ExactResults/EllipsePeriodKernel.lean) identifies the actual kernels under the corresponding period inputs. [EllipseIntegralKernel](lean/ExactResults/EllipseIntegralKernel.lean) uses the four-entry input for the complementary triple and the first integer quartet's exact kernel. |
| Sections 3 and 4, partial | [EllipseShape](lean/ExactResults/EllipseShape.lean) proves strict decrease of $E(k)K(k')$. [EllipseTransport](lean/ExactResults/EllipseTransport.lean) assumes the transport equations, and for the exceptional-shape bound also ratio independence at one reference modulus. [EllipseShear](lean/ExactResults/EllipseShear.lean) proves `shear_step_four` with one-step stability, a transcendental determinant and a nonzero step as inputs. |
| Joint algebraic reductions | [EllipseAlgebra](lean/ExactResults/EllipseAlgebra.lean) proves recovery and independence lemmas. `product_independent` assumes joint independence of the coordinates, shared $p=yu-xv$ and nondegenerate rows. In the paper $p=\pi/2$, so the CM coefficient of $p/x$ must be doubled. The arbitrary-index implication uses finite restrictions. |

The geometric comparison, isogeny transport, classical transcendence inputs, Hypothesis H, general projected ideal, exceptional-pair bounds, rational classification and oval results have no end-to-end Lean verification here. The axiom list does not display theorem parameters. Theorem 4.2 and the lower bound of eight in Section 6 are conditional in the paper itself.

## Roman domination on cylinders

[Paper in English](papers/cylinders/en.pdf) · [中文论文](papers/cylinders/zh.pdf) · [Cylinders.lean](lean/ExactResults/Cylinders.lean) · [Independent tests](verification/test_cylinders.py)

The namespace `ExactResults.Cylinders` uses a cyclic row in `Fin m` and layers 1 through n. At circumference at least three the two cyclic neighbors are distinct. Zero layers at 0 and n+1 contribute neither weight nor positive neighbors. Other coordinates outside the cylinder are unused. Every finite labeling extends by zero and every legal grid restricts to a labeling of the same weight.

| Scope | Lean statements and hypotheses |
|---|---|
| Local rule (1.1) and Lemma 2.1 | `legalAt` and `Legal` allow each integer from 0 through k+1 and count positive open neighbors when the label is below k. `local_charge` and `layer_cover` prove the layer inequality. `total_identity` sums its slack with the two boundary weights. |
| Theorem 1.1, complete | For k ≥ 1, m ≥ 3, n ≥ 1, `sharp_iff` proves both directions. `IsMinimum` includes attainment and a lower bound on every legal labeling. `triangle_ok`, `prism_ok` and their cost lemmas supply the witnesses. `higher_strength` improves the lower bound for k ≥ 2. |
| Theorem 1.2, complete | `best_uniform` and `best_longer` prove real maxima of `coefficients 1` and `coefficients 3`. The lower estimates use `cylinder_boundary` and `longer_boundary`. The prism and `four_legal`, `four_cost` rule out larger coefficients. `uniform_optimal` and `longer_optimal` also give integer tests for rational proposals. |
| Section 4 | The product estimate, the fixed-length formula and the finite-strength equality discussion have written proofs only. |

The optional graph enumeration uses explicit adjacency sets. No enumeration result is assumed by the Lean development.

## Signed half-order sums

[Paper in English](papers/directions/en.pdf) · [中文论文](papers/directions/zh.pdf) · [Kernel certificates](docs/ratio.md) · [Five sign examples](docs/signs.md)

The proofs begin at the finite sum in (1.1). The term at $n=N$ vanishes. The logarithm is natural in Lean, and the quotient is independent of the base. A zero denominator in the initial logarithmic quotient has no effect on the limsup. The reciprocal irrationality exponent `rho` is defined using arbitrary integer numerators and unbounded positive denominators, with zero for unbounded orders.

| Scope | Lean statements and hypotheses |
|---|---|
| Theorem 1.1, complete | [DirectionalGrowth](lean/ExactResults/DirectionalGrowth.lean), `larger_exponent`, takes the maximum of two signed real limsups for every irrational angle. `finite_exponent` and `infinite_exponent` distinguish bounded and unbounded sets of orders. No extra approximation or sign hypothesis is used. |
| Theorem 1.5, upper bounds and sufficiency | [GridGrowth](lean/ExactResults/GridGrowth.lean), `growth_upper`, works along any nontrivial sampling filter. [LogDense](lean/ExactResults/LogDense.lean), `larger_of_dense`, proves the maximum formula from (D). [PowerWindows](lean/ExactResults/PowerWindows.lean), `growth_of_negative`, proves the formula for each prescribed sign from (T). Both sampling hypotheses quantify over real scales. They imply the required nontriviality. |
| Equivalent tests | `PowerWindows.detects_iff_negative` proves that (T) is equivalent to finding both signed integral tests in [SampleTests](lean/ExactResults/SampleTests.lean). The latter require arbitrarily small power losses and arbitrarily late samples. `positive_of_dense` derives a positive kernel test from (D). The kernel uses the integral of the actual weight. |
| Integer lengths and a concrete grid | `GridGrowth.signed_growth` applies to sets meeting all sufficiently late $[(1-2^{-24})x,x]$. `all_integers` covers the whole sequence. [IntegralSigns](lean/ExactResults/IntegralSigns.lean) separately checks explicit positive and negative intervals for the sine integral. |
| Section 7, implications from negative intervals | [RatioCriterion](lean/ExactResults/RatioCriterion.lean), `below_ratio`, needs a negative interval $(a,b)$ and coverage with ratio $1<R<b/a$. [TwoIntervals](lean/ExactResults/TwoIntervals.lean), `growth_next`, uses two negative intervals $(a,b),(d,e)$ with $aR\le b$, $d<cb$, $Rb<e$. It assumes coverage and, for every late sample $N$, another sample in $[cN,RN]$. These lemmas do not locate the zeros. |
| Section 9, closed arcs | [ArcWindows](lean/ExactResults/ArcWindows.lean) proves the counting bound under the stated width constraints, including an omitted test. The application to the actual phases uses the written argument. |

Appendix C describes the finite approach. [RieszBump](lean/ExactResults/RieszBump.lean) and [StrideEstimate](lean/ExactResults/StrideEstimate.lean) bound a shifted second difference. [DivisorBlocks](lean/ExactResults/DivisorBlocks.lean) interchanges the finite sums. [BlockBound](lean/ExactResults/BlockBound.lean), [FractionBins](lean/ExactResults/FractionBins.lean) and [BlockSum](lean/ExactResults/BlockSum.lean) prove the bound (C.1) for subsets of denominators, keeping repeated representations of a reduced fraction. [ResonantBlock](lean/ExactResults/ResonantBlock.lean) isolates one large group. [ApproximationOrder](lean/ExactResults/ApproximationOrder.lean), [PowerEnvelope](lean/ExactResults/PowerEnvelope.lean), [ResonantScales](lean/ExactResults/ResonantScales.lean) and [GrowthParameters](lean/ExactResults/GrowthParameters.lean) supply the power estimates and limiting argument.

For the signed bounds, [ReflectedBump](lean/ExactResults/ReflectedBump.lean) pairs reflected indices on a complete mesh. [PhaseRounding](lean/ExactResults/PhaseRounding.lean) estimates the cost of replacing the original phase. [FractionCopies](lean/ExactResults/FractionCopies.lean), [SignedGroups](lean/ExactResults/SignedGroups.lean) and [DenseSamples](lean/ExactResults/DenseSamples.lean) control all copies and the sample sequence. The second route uses [KernelIntegral](lean/ExactResults/KernelIntegral.lean) and [IntegralCopies](lean/ExactResults/IntegralCopies.lean) to compare blocks to the sine integral with a quantitative error.

The converse implications of Theorem 1.5, the dimension results, Proposition 6.1, the zero locations and optimality of the ratios, Theorem 1.7 and the numerical certificates have written or computer-assisted proofs outside Lean. The finite argument for Theorem 1.1 does not require formalizing the Fourier expansion in Section 2.

## Flint–Hills series

[English paper](papers/flint/en.pdf) · [中文论文](papers/flint/zh.pdf) · [Finite checks](docs/flint.md)

| Paper | Formal results |
|---|---|
| Section 2, Lemma 2.1 | [FHPoles](lean/ExactResults/FHPoles.lean), [FHClipping](lean/ExactResults/FHClipping.lean) and [FHTail](lean/ExactResults/FHTail.lean) prove the nearest-pole estimate with $4/C$ and the weak tail estimate with $16/\sqrt K$. The tail bound at $K=a^2$ requires all finite chunks past $N$ to be at most $a^2/N$ off the exceptional set. |
| Lemma 2.2 | [FHConvex](lean/ExactResults/FHConvex.lean) and [FHPeak](lean/ExactResults/FHPeak.lean) prove nonnegative symmetric differences and the peak bound for $\pi\varepsilon\le1$ by trigonometric identities. The paper uses partial fractions and $\varepsilon\le1/2$. |
| Proposition 2.3 | [FHDensity](lean/ExactResults/FHDensity.lean) finds a fixed density point at unboundedly many cutoffs and simultaneous shifts. [FHContact](lean/ExactResults/FHContact.lean) rules out positive-measure contact with point-dependent square-root bounds on the unit interval. [FHGlobal](lean/ExactResults/FHGlobal.lean) gives periodicity, almost-everywhere finiteness on the line and global Lipschitz null contact. |
| Corollary 2.4 and Theorem 1.1 for $(3,2)$ | [FHSlopes](lean/ExactResults/FHSlopes.lean) covers simple zeros by a countable basis. [FHSecants](lean/ExactResults/FHSecants.lean) proves polynomial slope identities and removes multiple zeros by degree induction. [FHIndependence](lean/ExactResults/FHIndependence.lean) proves almost-everywhere algebraic independence over a fixed countable field with a real embedding, its rational specialization and almost-everywhere transcendence. |
| Proposition 6.1 | [FHFinite](lean/ExactResults/FHFinite.lean) uses Mathlib's Lindemann theorem for the phase and proves linear independence over all algebraic complex numbers. [FHOriginal](lean/ExactResults/FHOriginal.lean) proves that differences of distinct tails are transcendental and at most one tail is algebraic, assuming summability. |

The statement `ae_independent` includes irrationality of $x$ and summability of the actual sequence at the same $x$. In the metric modules the index-zero term vanishes by the conventions of real division. Real division gives zero at poles as well, and `tsum` has a default at divergent series. The explicit hypotheses exclude both cases whenever values are used. For the tail estimate the rational poles form a countable null set. In the separate linear-independence module `atom 0` denotes the constant one. The tail `rest 0` is the full sum.

The several-parameter theorem, complex analytic argument, extension below the threshold, computable point, pairwise transcendence-degree identity and convergence of the original series are outside this Lean proof. In particular the finite sign checks do not formalize the underlying infinite limit.

## Moving quadratic targets

The [paper](papers/quadratic/en.pdf) works with a variable integer index and reduced fractions. In Lean the Pell parameter starts at zero to handle the small solution. Both main families start at one.

| Paper | Formal results |
|---|---|
| (2.9), Proposition 3.1 | [DriftTest](lean/ExactResults/DriftTest.lean) proves the integer identity, sign and prime restrictions. [PellIndex](lean/ExactResults/PellIndex.lean) proves existence and uniqueness of the negative Pell index by descent. [PellSquare](lean/ExactResults/PellSquare.lean) recovers both coefficients in the quadratic integer ring and fixes the sign. [DriftFamilies](lean/ExactResults/DriftFamilies.lean) proves the exact equivalence in both directions, including $(2,-1,3)$, and recovers the parameters from the fraction. |
| (1.8), (1.10) | [DriftHeight](lean/ExactResults/DriftHeight.lean) gives the strict side for every term and the equivalent parity condition. [PellGrowth](lean/ExactResults/PellGrowth.lean) proves growth of the actual index and height. [HeightExpansion](lean/ExactResults/HeightExpansion.lean) proves the second coefficient $(8\sqrt2+1)/32$ by taking fourth powers. |
| Leading term of (3.5), (1.9), (5.5) | [DriftCoordinate](lean/ExactResults/DriftCoordinate.lean) gives an exact signed residual. [MovingTarget](lean/ExactResults/MovingTarget.lean) handles the error hypothesis. [TargetDistance](lean/ExactResults/TargetDistance.lean) proves the signed distance limits via an exact divided difference. [HeightExcess](lean/ExactResults/HeightExcess.lean) proves eventual separation, the two additive constants and the exponents $14/3$ and $4$. |
| Cutoffs in (1.6)–(1.10) and Theorem 5.3 | [ExceptionalCutoff](lean/ExactResults/ExceptionalCutoff.lean) proves a necessary and sufficient bound on $C$ for simultaneous attainment along each specified family. It constructs targets with the prescribed expansions as well. |

Here $X$ tends to $\lambda$ and $Y$ tends to $\mu$. For the family limits it suffices to control the expansion at $Y$. The coefficient $\beta$ in the code is $\beta_\mu$. The little-o hypothesis says that $n\sqrt n$ times the residual tends to zero. A bound by $C/n^2$ implies it. The signed limit needed from (3.5) is proved. The sharper remainder there is a paper estimate. The two distances are eventually nonzero and the logarithm has a positive argument on the relevant tail.

The uniform remainder bound and cubic term in Appendix A are paper estimates. The proof of exhaustiveness outside the two families, the interval constructions, the fourth-order closure and sharp outer bound, the applications of Siegel’s theorem and the arctangent recurrence are paper arguments. Neither the full spectral theorem nor the full perturbation theorem has been formalized.

## Three rotating phases

The unit directions and the half-plane constraint on the multiplier are explicit. Each row below describes a formal result. Proofs can differ from the argument in the paper.

| Paper | Lean files and conclusions |
|---|---|
| Theorem 1.1 | [Recurrence](lean/ExactResults/Recurrence.lean) proves the pair of root alternatives. [Sector](lean/ExactResults/Sector.lean) finds the maximum over the two odd orders and constructs a witness. [Balance](lean/ExactResults/Balance.lean) gives the upper-order formula. [Trinomial](lean/ExactResults/Trinomial.lean) proves strict comparison by rigidity. |
| Theorem 1.2 | [SharpGap](lean/ExactResults/SharpGap.lean) gives `exact_minimum` as an `IsLeast` statement for every real bound on the ratio, including the faces of the closed simplex. At and above the transition, `equality_iff` and `witness` classify the minimizers and realize every allowed sign. The signed choices are in [PhaseChoice](lean/ExactResults/PhaseChoice.lean) and the third weight in [GapProfiles](lean/ExactResults/GapProfiles.lean). |
| Preliminary bounds | [Turning](lean/ExactResults/Turning.lean), [Separation](lean/ExactResults/Separation.lean) and [OptimalGap](lean/ExactResults/OptimalGap.lean) give explicit estimates and positivity statements, with the allowed shifts stated separately. |
| Variable projection | [CurveTest](lean/ExactResults/CurveTest.lean) and [Incline](lean/ExactResults/Incline.lean) give the global trigonometric estimate. [PhaseResidues](lean/ExactResults/PhaseResidues.lean), [BranchComparison](lean/ExactResults/BranchComparison.lean) and [RotationFrame](lean/ExactResults/RotationFrame.lean) give the angle comparison and a bound for $b\ge2a$. [GlobalSupport](lean/ExactResults/GlobalSupport.lean) proves the bound on the entire nonnegative cone, the exact equality condition including zero weights and strictness when $b<P_N a$. [GapLimits](lean/ExactResults/GapLimits.lean) includes the positive-first-weight configuration for the restricted bound, the right-hand slope, the large-ratio limit and the minimum on the face with zero first weight. |
| Two dyadic times | [DyadicPairs](lean/ExactResults/DyadicPairs.lean) proves the maximum ratio and the least gap for every starting time and every positive separation. [Resonance](lean/ExactResults/Resonance.lean) and [CubicTable](lean/ExactResults/CubicTable.lean) give the two-zero classification, third-sample moduli and the case of perpetual cancellation. |
| Two values of a trinomial | [Trinomial](lean/ExactResults/Trinomial.lean) proves the bound at any pair of natural frequencies and constructs strictly ordered positive frequencies attaining it. The frequencies are chosen before the ratio constraint. |

The periodic example, the asymptotic growth of the threshold and the closing observation on smaller arcs have written proofs.

## Restricted denominators

[Determinants](lean/ExactResults/Determinants.lean) verifies the finite numerator count in Sections 3 and 8 of the paper.

- For $q>0$ and integer $b$, take any set of distinct integers $0\le p<q$. If each has a witness $a$ with $0<|pb-aq|\le H$, then its cardinality is at most $2\lfloor H\rfloor$. The proof of `integer_count` is an injection using the gcd and a partition into blocks. The example `sharp_integer` attains the bound at every integer height in the unrestricted version.
- Given $0<b<q$ and reduced $p/q$, a common point of the two closed approximation intervals forces a nonzero determinant. `lost_numerators` counts such numerators and `total_loss` sums over an arbitrary finite set of smaller denominators. The second numerator and the common point may depend on $p$.

The zero–infinity test, the Hausdorff dimension and the application to the generalized Riemann function have mathematical proofs. Lean does not verify those conclusions or the analytic and measure-theoretic inputs.

## Moving arcs

The formal problem uses closed intervals with real endpoints on a circle. A cell is counted once when one point in that cell passes the required number of tests. The upper bound quantifies over all arc lists of the given length. Attainment gives one list for each length and budget.

| Claim | Checked declaration or scope | Status |
| --- | --- | --- |
| Theorem 2.1 and the binary counts with prescribed omissions | [ArcWindows.sharp_circle, binary_sharp and one_omission](lean/ExactResults/ArcWindows.lean) | FORMALIZED |
| Theorem 1.1, exact optimum and genuine semicircle witnesses, including the empty list | [TolerantArcs.maximum and empty](lean/ExactResults/TolerantArcs.lean) | FORMALIZED |
| Theorem 1.2, full coverage criterion | [Coverage.full_iff](lean/ExactResults/Coverage.lean) | FORMALIZED |
| Theorem 1.2, binomial sum, exact range of its shortcut, one free miss for four or more tests | [Binomial.formula, low_iff and one_free](lean/ExactResults/Binomial.lean) | FORMALIZED |
| Theorem 1.3 at budget zero for at least three tests | [ArcBoundary.binary_cap and sharp_threshold](lean/ExactResults/ArcBoundary.lean) | FORMALIZED |
| Theorem 1.3 for general budgets | The base-width problem and the zero-budget threshold above are verified. The extra three-point construction is in the paper. | PARTIAL |
| Asymptotic growth, operation count, finite representative search and implementation checks | Written proofs and separate executable checks | PENDING |

[Prices](lean/ExactResults/Prices.lean) proves a reflection comparison of marginal values. [Pairs](lean/ExactResults/Pairs.lean) gives an integer price certificate. [ArcCost](lean/ExactResults/ArcCost.lean) bounds the actual cell rewards. [ArcAttainment](lean/ExactResults/ArcAttainment.lean) builds the witnesses at even grid vertices. Nonnegative integer prices suffice. The recursion in Lean lists individual pairs. The implementation aggregates multiplicities. In the coverage and binomial modules the horizon parameter counts steps after the first.

## Planar projections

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
| The particular residual set of observers in Section 6 has zero area in the real plane. | [NullObservers.good_area_zero](lean/ExactResults/NullObservers.lean) | FORMALIZED |

Propositions and theorems that combine a completed obstruction with an unformalized dimension or density-existence assertion have **PARTIAL** overall coverage. None of the completed statements assumes the main projection theorem. In particular the density obstructions do not supply an existence proof for a density.

## Interpretation of the two models

**Odd bases.** The first sample space is the product of independent infinite sequences with uniform letters in `Fin m` and `Fin 2`. Digits start at index zero and have weight $b^{-(i+1)}$. The angle is $\arctan(Y/(1+X))$. The obstruction is formulated using existence of a nonnegative real function in the corresponding Lebesgue space which represents the angle measure on every finite-length measurable set. The statement about $m$ as a function of $p$ is existential after $p$ has been fixed.

**Cantor product.** An independent uniform letter in `Fin 4` is mapped in order to $(0,0),(0,2),(2,0),(2,2)$, with base three on both coordinates. Both coordinates lie between zero and one. Observers range over the open square $(-11/10,-9/10)^2$, with its relative topology. The obstruction is on the interval of angles $(\arctan 1,\arctan(3/2))$. The proof works with the angle distribution of the actual random point. Upper semicontinuity is relative to that interval. An extended-valued representative must give the correct nonnegative integral on every measurable subset of it. No measurability assumption is needed to derive the contradiction under that identity.

## Translated sums

| Mathematical statement | Lean declaration or source | Status |
| --- | --- | --- |
| A closed semicircle contains all positions on a suitable bad orbit when there are at most three positions. The unit-spaced four have sharp covering radius $1/5$ of a turn over $[1/5,2/5]$. | [Phase.three_bad_orbit and Phase.radius_is_sharp](lean/ExactResults/Phase.lean) | FORMALIZED |
| For a nonzero continuous nonnegative weight supported on a closed interval of length $D>0$, the minimum over finite nonnegative positions satisfying (4.1) on every dyadic orbit is four. | [Weight.kernel_ne and Weight.minimum_spaced](lean/ExactResults/Weight.lean) | FORMALIZED |
| The weighted main term in either orientation with error at most $B$ and amplitude $A\ge0$ gives bounds of opposite sign once $A$ times the gain exceeds $B$. | [Weight.weighted_signs](lean/ExactResults/Weight.lean) | FORMALIZED |
| For the actual two-peak kernel in Example 4.2 the unit positions fail (4.1) while spacing four works. | [TwoPeaks.two_peaks](lean/ExactResults/TwoPeaks.lean) | FORMALIZED |
| The recurrence counts walks with fixed endpoints. Restriction to a component preserving all return edges preserves the return count. For the grid, leading-bit labels recover distinct words. | [Walks.count_correct, component_count and grid_count](lean/ExactResults/Walks.lean) | FORMALIZED |
| Any infinite admissible path stays in the indicated closed cells after taking the binary tails. Local cell bounds transfer to every doubled pair. | [BinaryGrid.orbit_cell and BinaryGrid.transfer](lean/ExactResults/BinaryGrid.lean) | FORMALIZED |
| For any positive common block length and arbitrary admissible return blocks, the stream returns at every seam and satisfies the strict bound at all times. Positive count yields existence. | [Concatenation.transfer_blocks and exists_passed](lean/ExactResults/Concatenation.lean) | FORMALIZED |
| The full sum tests in Theorem 1.1, Proposition 4.1 and Example 4.2, including Poisson summation, error control, scale prescription and the converse. | Geometric parts listed above | PARTIAL |
| The fixed-origin grid criterion, first-component theorem and tent classification. | Theorems 1.2 and 1.3, Propositions 5.1 and 6.1 | PENDING |
| The two parameter families of Theorem 8.1, including the prefix, evaluated graph, concrete count, digit dimension and projection argument. | General return path and coding results above | PARTIAL |

The phase predicates use turns and closed semicircles. The orbit criterion is defined by the displayed mathematical condition (4.1). Equivalence with the original arithmetic test requires a further argument in the paper. Each list representing a walk includes its starting cell and omits its separately fixed final cell. A zero-length walk is possible exactly for equal endpoints. The infinite-path statements take the edge rules and a strict bound throughout each source cell as explicit local hypotheses. The [separate certificate](docs/tents.md) supplies the concrete finite checks outside Lean.

## Radial returns and escape

[Radial paper](papers/radial/en.pdf) · [中文论文](papers/radial/zh.pdf)

| Mathematical statement | Lean declaration or source | Status |
| --- | --- | --- |
| If the running maximum of $U$ starts at $E$, its jumps are at most $C\ge0$ and $X$ is nondecreasing with increments at least $U_i-E$, then $U_j\le E+C+\sqrt{2C(X_j-X_0)}$. | [Records.square_bound and sqrt_bound](lean/ExactResults/Records.lean) | FORMALIZED |
| Given the four-term bound on the sampling window, unbounded digit costs imply bounded return for $15/14\le\gamma\le3/2$ and zero return for $15/14<\gamma\le3/2$. At $\gamma=15/14$, the absence of zero return bounds the jumps of the running maximum, without the unboundedness assumption. | [Returns.Envelope, bounded_return, above_threshold and critical_growth](lean/ExactResults/Returns.lean) | CONDITIONAL |
| The cost inequality follows by induction from the existence of earlier indices as in Section 4.2. A sufficiently large future peak gives a predecessor strictly before any given late index, under the stated strict gap for the threshold. | [Chains.chain_bound and all_scales](lean/ExactResults/Chains.lean) | FORMALIZED |
| With a gap in $X$ every two steps the sum of earlier exponential weights is uniformly bounded. The proof also bounds the contribution when no digit satisfies the predecessor inequality. | [Escape.tail_bound and missing_link](lean/ExactResults/Escape.lean) | FORMALIZED |
| Given the summed upper bound in the earlier sampling window, escape forces predecessors for every cutoff and eventually $U_j<tX_j$ for every $t>5h-1$. | [Escape.Window, force_links and growth_ceiling](lean/ExactResults/Escape.lean) | CONDITIONAL |
| Fourier expansion and reduction to the two explicit window bounds, signs, existence of the extremal examples, and Hausdorff and packing dimensions. | Written proof | PENDING |

Here $X_j=\log q_j$, $U_j=\log(1/(q_j^2|\alpha-p_j/q_j|))$, $E=\log 2$, $Z_k=\log N_k$ and $Y_k=Y_r(N_k)$ in the application. The abstract results operate on real sequences. The grid gaps are bounded above on the logarithmic scale. The envelope for returns uses $0\le Z_k-2X_j\le U_j$. For escape the window starts at $2X_j+2U_j/5$, has width the upper log gap and uses $g=2\gamma$. The upper bounds in the two definitions are analytic inputs. The predecessor conclusion of `force_links` uses escape alone. For positive prescribed growth, the stronger predecessor relation is an explicit input to `Chains`. Coverage of the complete paper is **PARTIAL**.

## Trust and rerunning

```sh
python3 -B scripts/check_lean.py --cache --output build/axioms.json
```

The script checks the declared file list and the pinned revisions, runs `lake build` and evaluates [Audit.lean](lean/Audit.lean) with `lake env lean`. Its audit covers all the named theorems, lemmas and instances in this edition. It fails on missing reports or an unlisted axiom. The accepted set is propositional extensionality (`propext`), classical choice (`Classical.choice`) and quotient soundness (`Quot.sound`). No custom axiom or native decision oracle is used.

This check trusts the Lean kernel, the pinned installation and the imported compiled libraries. Fetching the Mathlib cache avoids rebuilding Mathlib from source. The checker does not turn the published external analytic theorems into kernel-verified statements. A successful build also does not establish equivalence to mathematical prose by itself. The statement descriptions above specify the model and the limits of the translation.
