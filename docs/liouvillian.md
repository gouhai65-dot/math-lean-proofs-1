# Independence over Liouvillian numbers and the cost of exponential systems

[English paper](../papers/liouvillian/en.pdf) · [中文论文](../papers/liouvillian/zh.pdf) · [Shared source](../papers/liouvillian/article.inc) · [BibTeX](../papers/liouvillian/references.bib)

[Statement index](liouvillian/INDEX.md) · [Claims and hypotheses](liouvillian/THEOREMS.md) · [Root proof audit](liouvillian/AUDIT.md) · [Prior work](liouvillian/ORIGINALITY.md) · [Sources](liouvillian/SOURCES.md) · [Dependencies](liouvillian/DEPENDENCIES.md) · [Open boundaries](liouvillian/OPEN_PROBLEMS.md) · [JSON](liouvillian/RESULTS.json)

## Three questions to start with

**Can a missing root of $\tan x=x$ be recovered from all the others?** Take the positive roots. Allow field operations, algebraic adjunctions, exponentials and every branch of the logarithm at nonzero arguments. Under the numerical Schanuel inequality, each subfamily is algebraically independent over the field obtained this way from its complement. Even allowing finitely many ordinary Lambert $W$ evaluations cannot recover a missing root. The ordinary-closure theorem is checked in Lean. The $W$ strengthening is a paper proof in Section 41.

**Can a low-degree polynomial fit a geometric sequence?** Fix $N\ge3$. Take the nodes $0,1,m,\ldots,m^{N-2},h(m)$, where $h$ is a fixed integer polynomial giving an eventually positive and distinct last node. For all sufficiently large positive integers $m$, if a polynomial of degree at most $N-2$ agrees with $z^t$ at all the nodes, then $z=1$ for $z\ne0$. This consequence of Corollary 41.2 uses no numerical transcendence input. Two families and arbitrary roots of unity as twists are treated there. The general [Bolognesi–Pirola conjecture](https://arxiv.org/pdf/0711.1487#page=5) remains beyond this assertion.

**How large can the error in one shrinking strip be?** For degree $q$ exponential polynomials grouped by their leading coefficient, suppose the lower exponential phases have degree at most $q-p$, $1\le p\le q$. In the notation of Theorem 17.1, the unintegrated count with multiplicity in a critical strip of angular half-width $c r^{-p}\log r$, for sufficiently large $c$, is

$$
\frac{|a_--a_+|}{2\pi}R^q+O(R^{q-p}).
$$

Here $a_-,a_+$ are the adjacent dominant coefficients. The order is sharp for every pair. This addresses [Heittokangas, Ishizaki, Tohge and Wen, Problem 2](https://arxiv.org/pdf/2202.01574#page=17) without SC. Their product example already gives the obstruction. The proof supplies the matching upper bound. For their [Problem 1](https://arxiv.org/pdf/2202.01574#page=13), the qualitative finiteness on vertical lines follows from earlier common-zero results under SC. Theorem 41.1 gives an explicit bound depending only on the number of terms for rationally independent normalized real frequencies. Three terms have sharp bound two without SC.

## How the parts fit together

|Sections|Question|Result and limits|
|---|---|---|
|1–2, 5|What can a mixed algebraic curve say about all its roots?|For paired arguments the relative transcendence degree is the dimension left after quotienting by the known rational span. The root classification and tower step have a direct predecessor in [Henriksson, Theorem 1 and Lemma 4](https://zenodo.org/records/25138081/files/Roots-v1.pdf).|
|6–12|Which finite systems can reach a field from a given base?|Under SC the strong subfields specified in the paper form a lattice of lower sets. One rational block matrix records the additional single-system costs across all pairs of base and target. Conversely all admissible tables occur. Theorem 9.1 separates schedules.|
|3–4, 13–18|How many roots are available and how many independent quantities do they carry?|The isolated count is $d(R/\pi)^n+O(R^{n-1})$ with the projection conventions in 4.1. Relative genericity needs extra hypotheses and SC. Later sections treat labeled systems and nested exponential sums.|
|19–26|How does the count change at different scales?|Bounds use the dimension of the phase image. Moving between an average and individual translates requires additional geometric conditions. The mixed-scale results include a logarithmic transition.|
|27–32|Which observables survive a prescribed schedule?|The critical quotient gives module and rank conditions. The numerical conclusions use the specified strong bases. Theorem 32.1 includes maximal flags with steps of size at most three.|
|33–39|Which common factors survive changing exponents?|A moving-power dimension bound leads to a fixed part, exact multiplicities and eventual quasipolynomial counts under the stated coefficient hypotheses, independent of SC. Theorem 37.4 on genericity uses SC.|
|40–41|What does this give for specific equations?|Corollary 40.5 treats two exponential sums with $x,y,P,Q$ rationally independent modulo constants and maximum degree $D\ge2$. Under SC, rational inversion also gives a strict sequence of closure fields. The general existence and interpolation conjectures are not claimed.|
|42|Which claims were checked by Lean?|The numerical premise is explicit in the main project. The additional replay supplies the imported proof. Neither a formal component nor the imported input certifies the full paper.|

## Reproduction

The [ordinary build](reproduce.md) checks 804 named declarations of this paper in 82 modules with Lean 4.37.1. Start with [the definition](../lean/ExactResults/LiouvillianBasic.lean), [transfer](../lean/ExactResults/LiouvillianMain.lean), [applications](../lean/ExactResults/LiouvillianApplications.lean), [tangent roots](../lean/ExactResults/LiouvillianTangentRoots.lean) and [character counts](../lean/ExactResults/LiouvillianCharacterCount.lean). All module and theorem names are in the JSON inventory.

The [optional separate build](../scripts/liouvillian/README.md) uses Lean 4.34.1, the pinned OpenAI theorem, the audited import split and a reversible namespace conversion followed by version adaptations. The [33 entry points](../scripts/liouvillian/Unconditional.lean) include one assignment to the numerical hypothesis and 32 applications. This larger external replay is separate from the release workflow. The [13 tests](../verification/test_liouvillian.py) check finite examples and inventories using exact arithmetic. Run from the repository root.

```sh
python3 -B verification/test_liouvillian.py -v
python3 -B scripts/check.py
python3 -B scripts/check_lean.py --cache --output build/axioms.json
```

## 中文阅读路径

**先看具体问题。** 第 41 节的插值例把多项式与等比数列放在同一组整数点上。固定至少三个非零节点，取 $1,m,\ldots,m^{N-2}$，再补一个最终为正且不重复的整系数多项式节点。连同零节点一起，充分大的 $m$ 下，次数至多 $N-2$ 的多项式能在所有节点取值 $z^t$，其中 $z\ne0$，当且仅当 $z=1$。这是两族结果之一，未给出有效起点。一般猜想仍保留。

**再看哪些结论独立于数值输入。** 定理 17.1 给单条临界带内未积分计重零点数的最佳余项 $O(R^{q-p})$。推论 40.5 在 $x,y,P,Q$ 模常数有理无关、最高次数 $D\ge2$ 时给出两个指数和方程的单解下界。四元组的代数无关性加强使用数值 Schanuel 不等式。第 41 节竖线一般界也用此输入，三项式的最佳界二则无须该输入。

**回到正切根。** [复核报告](liouvillian/AUDIT.md)逐步处理原证明的分母、负幂、极小支撑、取等塔和全部对数支。混合曲线与塔迁移已有 Henriksson 的直接先例。第 5 节和 Lean 给出正根全族相对独立、可数超越次数等结论。第 41 节进一步允许嵌套普通 Lambert $W$，以每步有理函数约分后的不同有限零极点数刻画更一般的反演上限。

**读结构定理。** 第 1 节小例子中，从同一底域出发，三个方向合在一个系统里求解需要四元或五元，并行宽度同为三。预给底点后，两者的单系统成本都变为二。第 6–9 节解释这种差别怎样由一张有理分块矩阵记录，又怎样构造达到每张允许表的实例。全文所用的强性、底域与孤立系统定义见第 1–2 节。

**核验分层。** 默认 Lean 工程保留数值命题参数。另一个版本锁定的环境直接接入上游证明，核对 838 份公理报告。第 41 节应用和一般几何、解析论证均以论文为准。详见[成果与假设](liouvillian/THEOREMS.md)、[逐条页码](liouvillian/INDEX.md)和[先例矩阵](liouvillian/ORIGINALITY.md)。
