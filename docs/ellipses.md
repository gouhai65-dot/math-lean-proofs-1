# Computing relations among ellipse perimeters

[English paper](../papers/ellipses/en.pdf) · [中文论文](../papers/ellipses/zh.pdf) · [Proof status](../FORMALIZATION.md) · [Reproduction](reproduce.md)

These programs use Python 3.11 or later, with assertions enabled. No additional packages are needed. Run from the repository root. Enter integers or fractions for exact input.

The [follow-up paper](../papers/seven/en.pdf) supplies the rational-shape minimum using a cited external analytic theorem. The output key `conditional_on_H` below remains unchanged for compatibility with the earlier calculators and their larger input domain.

## Two conventions

For rational semiaxes supply `a,b` to the [perimeter calculator](../scripts/ellipses/rational_ideal.py). It sorts each pair and retains the order of the ellipses. For the more general [squared-ratio calculator](../scripts/ellipses/square_ideal.py) supply `a,m` where $a$ is the larger semiaxis and $m=(b/a)^2$. Here $m$ is the square of the axis ratio. The elliptic integral parameter $k^2$ then equals $1-m$.

```sh
python3 -B scripts/ellipses/rational_ideal.py 4,1 5,4 5,3 9,1
python3 -B scripts/ellipses/square_ideal.py 1,80/81 1,16/25 1,1/16
python3 -B scripts/ellipses/square_ideal.py 1,5/32 1,125/128 1,3/128 1,27/32
python3 -B scripts/ellipses/rational_classes.py 1/16 5/32 1/2
```

In the JSON output `P` represents $\pi$, `Xi` the $i$th perimeter and `Yi` its area. A generator maps monomials to coefficients. Each listed polynomial vanishes. The field rank, transcendence basis, rank without areas and claim that the generators give the entire kernel are grouped under `conditional_on_H`. Section 4 of the paper states H. A successful computation gives no evidence for the truth of H. Area factors may use the positive real square root.

The first example returns the four area equations and a monic multiple of $41X_1X_3-25X_2X_3+17X_2X_4-25X_1X_4-576P$. The second returns the perimeter relation $18X_1-35X_2+20X_3=0$ up to rescaling. The third uses the cubic step of Section 6 and gives

$$
11X_1X_3-12X_1X_4-12X_2X_3+9X_2X_4=-30P .
$$

The [class enumerator](../scripts/ellipses/rational_classes.py) starts in the direction of the input. It iterates admissible double and triple steps, using complementation to invert each step. For a reduced squared ratio $m=A/B$ the rational root theorem bounds the denominator of the positive division root by $3B^2$. That root is unique on $(0,1)$ by strict increase and the endpoint signs. Dyadic bisection makes the bracket shorter than the separation between two distinct rationals with those bounded denominators. The nearest bounded-denominator candidate to its midpoint is checked by exact substitution. The fourfold step factors through a rational squared ratio by Lemma 6.1 and its proof in Theorem 6.2.

For rational semiaxes one can use the two Landen differences directly. For squared ratios the program instead transports the column $(4K,4E)$ by the matrices obtained from the two identities in Section 6. The second direction starts at the complement of the first reference. Inverting two measured rows on each side then gives $x=4K,u=4E,y=4K',w=4E'$ and $xw+uy-xy=8P$. These two implementations share grouping code. They are cross-checked on twelve rational inputs.

## Independent checks

```sh
python3 -B scripts/ellipses/check_rational.py
python3 -B -m unittest discover -s verification -p 'test_ellipse*.py' -v
```

[Arithmetic checks](../scripts/ellipses/check_rational.py) include 711 quartets, 355 cubic parameters, both calculations of the cubic transport coefficients, 118 grouping tests and five rational interval comparisons. [Command-line tests](../verification/test_ellipse_calculators.py) also check the ambiguity $u\leftrightarrow(1-u)/(1+u)$ of Corollary 6.3. The input for $t=u^2$ is $m=u^4$.

The [independent measurement tests](../verification/test_ellipses.py) use a second expansion. With $h=((a-b)/(a+b))^2$, averaging the speed cancels the unequal Fourier powers and gives

$$
L/\pi=(a+b)\sum_{j\ge0}\binom{1/2}{j}^2 h^j .
$$

Each successive term ratio is at most $h$, so directed integer rounding and a geometric tail enclose the sum. The Machin formula encloses $\pi$. Six normalized residual intervals contain zero with widths below $10^{-25}$. Reversing any single sign at $(p,q)=(5,2)$ is detected. The midpoint quadrature tests are numerical checks only. The proof of the family formula is in [EllipseFamily.lean](../lean/ExactResults/EllipseFamily.lean).

## 中文输入说明

第一个计算器输入有理半轴 $a,b$，第二个输入半长轴 $a$ 和平方轴比 $m=(b/a)^2$。分类器也用平方轴比。若四元类的形状写成 $t=u^2$，应输入 $u^4$。输出中的 `P` 为圆周率，`Xi` 为周长，`Yi` 为面积。每条生成元都给出真实等式。完整性、超越次数和超越基在 `conditional_on_H` 下单列。有限测试不证明假设 H。
