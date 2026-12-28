# Seven perimeters and the external analytic input

[English paper](../papers/seven/en.pdf) · [中文论文](../papers/seven/zh.pdf) · [Local Lean coverage](../FORMALIZATION.md) · [Recorded checks](../certificates/seven.json)

## What is needed for a statement about fixed numbers?

Consider positive algebraic semiaxes with distinct rational ratios in $(0,1)$. The coefficient field initially consists of algebraic numbers. Areas and $\pi$ are excluded from the list. A complete quartet recovers $\pi$. Three entries of another quartet then recover its fourth. The [formal equivalence](../lean/ExactResults/EllipseSeven.lean) shows that even seven-length independence on two quartets entails joint transcendence degree seven. This makes it important to identify a genuinely joint theorem.

The pointwise lower bound in Theorem 1.1 cites the theorem `OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Combined.assembled` at OpenAI commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. It has a proof term and no period conjecture as a parameter. This paper derives the needed non-CM bound using that external theorem. Its proof would still require the indicated analytic independence input if the external result were withheld. Theorem 4.1 on functions and Proposition 2.1 on fields hold independently of it. No claim is made here about the general mixed CM case.

| Source | What to check |
| --- | --- |
| [Basic](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Basic.lean#L10-L18) | `qbar` is the algebraic closure of the rationals inside the complex numbers. |
| [J](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/J.lean#L19-L29) | $j=E_4^3/\Delta$. Both derivatives are ordinary complex derivatives. |
| [CombinedSpec](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/CombinedSpec.lean#L24-L47) | The tuple includes $\pi$, prime logarithms, odd zeta values and the triples $(\tau,j',j'')$. Check the same-index clause in `NoFractionalRelations`. |
| [JointPeriods](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/JointPeriods.lean#L313-L323) | The proof applies `Combined.assemblyStep` to the elliptic classification and `CombinedElliptic.assembled`. |
| [Capstone](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/Capstone.lean#L15-L26) | The joint result uses the elliptic period theorem over a larger coefficient field. |

At $x=k^2$ and $U=x(1-x)K^2$ the analytic bridge is equation (3.1). Its constants involve $4i/\pi$. Differentiation with respect to the nome would give different expressions. The inverse calculation recovers $K^2,KE,K_c/K$ because $J_x$ is nonzero away from the square lattice on this interval. The extension has degree $2^r$ under the cited independence result. We need only the forward calculation for the lower bound.

## What was replayed?

[Sutherland's independent record](https://math.mit.edu/~drew/schanuel/) concerns the Schanuel challenges. The proof module [imports JointPeriods](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L3-L8). Both the [module list](https://math.mit.edu/~drew/schanuel/logs/modules.txt) and [build log](https://math.mit.edu/~drew/schanuel/logs/build.log) include that module. The [fresh lean4lean run](https://math.mit.edu/~drew/schanuel/logs/fresh-lean4lean.log) reports 1,060,487 declarations and exit 0. The separate whole-closure Lean checker ran out of memory. [Perassi's second build](https://github.com/carlok/openai-schanuel-build-check/tree/173cc6dcbe62c13e4202412795857f39599769fc) records 5,984 input blobs and a hash for the compiled module.

This repository checks source and log consistency. The [external challenge scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) does not certify the general monodromy theorem. We found no separate Comparator run or targeted axiom printout for `Combined.assembled` in these records. A whole-closure replay can accept declared axioms. The static scan is a check for explicit tokens only. All 29 occurrences of `admit` in the listed sources are in comments.

To reproduce the optional offline check, prepare three directories.

1. Use the `lean` directory of the fixed OpenAI checkout with unchanged LF source bytes. Only the 5,993 modules in the MIT list are read.
2. Put `FreshAll.lean`, `modules.txt`, `build.log`, `scan.txt`, `fresh-lean4lean.log` and `axioms.log` from [the MIT logs](https://math.mit.edu/~drew/schanuel/) together under `mit`.
3. Use the [second build's manifests](https://github.com/carlok/openai-schanuel-build-check/tree/173cc6dcbe62c13e4202412795857f39599769fc/manifests) containing `built-blobs.txt` and `oai-oleans.sha256`. Input files are read as data. The command checks import lists, source hashes, recorded status and the archived report.

```sh
python3 -B scripts/check_seven_sources.py openai-math/lean mit manifests --compare certificates/seven.json
python3 -B -m unittest discover -s verification -p 'test_seven.py' -v
```

The [four tests](../verification/test_seven.py) include exact polynomial comparisons, forty missing-entry reconstructions, numerical checks using theta and Fourier expansions, and a square-lattice control. Finite decimal comparisons provide diagnostic checks only.

A further targeted check would use the upstream Lean 4.34.1 environment and its own pinned Mathlib. The following commands are provided for inspection. This project did not run that separate upstream build.

```sh
cd openai-math/lean
lake build OAI.NumberTheory.Transcendence.Proofs.JointPeriods
cat > InspectCombined.lean <<'EOF'
import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
#print Combined
#print NoFractionalRelations
#print CombinedAI
#print baseValues
#print triples
#print j
#print j'
#print j''
#check @Combined.assembled
#print axioms Combined.assembled
EOF
lake env lean InspectCombined.lean
```

## 中文说明

对互不相似、轴比有理、半轴代数的非圆椭圆，新稿第 1 节通过上游解析定理推出七项独立，证明无需另设 H。固定点值下界依赖这项外部成果。原稿有关混合复乘族的假设仍然保留。上游有确切的证明项，两份外部构建清单均包括所在模块。本地核对源文件、导入关系与日志，没有对上游定理做专门的公理检查或重编。第 2 节的七项恢复与第 4 节的平移族定理不依赖这项输入。对固定多项式只有有限个整数例外，与对固定整数排除全部多项式，是两个不同的量词顺序。
