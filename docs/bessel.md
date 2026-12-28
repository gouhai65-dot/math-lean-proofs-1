# Special points of monomial Riccati equations and ratios of Bessel zeros

[English paper](../papers/bessel/en.pdf) · [中文论文](../papers/bessel/zh.pdf) · [Shared source](../papers/bessel/article.inc) · [Tests](../verification/test_bessel.py) · [Proof coverage](../FORMALIZATION.md)

Sections 1–8 have written proofs independent of the numerical conjecture in Section 9. The last section explains which parts are also checked in Lean.

## Reading the results

For the solution of $f'=x^{d-2}+f^2$ with $f(0)=0$ and integer $d\ge3$, map $x>0$ to the phase $t=2x^{d/2}/d$. Positive poles correspond to positive zeros of $J_{-1/d}$ and positive zeros of the solution to those of $J_{1-1/d}$. Write $S_d$ for the union of the two sets in the original coordinate $x$.

- **No consecutive ratios.** Theorem 6.1 treats all four choices of the two orders, even for the pair $\sigma,\sigma+1$ with $-1/2<\sigma\le0$. Thus $q^2v^d\ne(q+1)^2u^d$ for $u,v\in S_d$ and every integer $q\ge1$. For other rational phase ratios greater than one, Corollary 6.2 bounds the smaller phase explicitly.
- **Fixed algebraic ratios.** Theorem 7.1 applies to rational orders. Its exceptions include equal zero sets at slope one and the sine and cosine grids. For $u,v\in S_d$ and fixed $a>0$ different from one, the phase ratio in $v^d=au^d$ is $\sqrt a$. A rational $a$ gives finiteness. For algebraic $a$, the count through height $H\ge3$ is $O_{a,d}(1+\log\log H)$.
- **Complex curves.** For the data of Theorem 1.2, take the negative Laurent terms of all phases on a common local cover. If their rational rank is smaller than the codimension of the target at every end, only finitely many simultaneous hits occur. Section 4 gives a distance bound for projective targets and a classification for two inputs with commensurable polar parts. Section 5 gives the optimal uniform exponent three for the stated affine comparisons in phase coordinates.
- **Two arithmetic questions.** Theorem 8.2 computes the transcendence degree of values at algebraic arguments by grouping the arguments into rotation orbits. Theorem 9.1 concerns the arguments themselves. For algebraic initial data, a transcendental $x$ is special if it is a pole or if $f(x)$ is algebraic over $\overline{\mathbb Q}(x)$. Fix $d$ and assume the numerical Bessel bound in Section 9. Then the transcendence degree of any finite family of special arguments over $k_{\exp}(\pi)$ equals the number of distinct $d$th powers in that family. Here $k_{\exp}$ is generated over the algebraic numbers by exponentials of algebraic numbers. The curve theorem alone allows isolated coincidences.

## Eight exact tests

Use Python 3.11 or later at the repository root. Only the standard library is required.

~~~sh
python3 -B verification/test_bessel.py -v
~~~

1. Generate both fundamental columns for $3\le d\le19$. Check their rotation supports and the Wronskian through degree $6d$.
2. Recover projective values by the cross-ratio for 16 determinant-one matrices, each with eleven input points.
3. Test the cancellation of a pair of character weights for $1\le p,q\le5$.
4. Evaluate the three-determinant identity on every triple from each of four rational samples of thirteen points.
5. Verify the binary norm identity for three quadratic polynomials, with $1\le a\le13$ and $1\le b\le24$.
6. Test the constants of the phase inequalities for $3\le d\le123$ and $1\le q\le1000$.
7. Reconstruct the first and third inverse-phase corrections from Hankel coefficients for even $4\le d\le200$ and $e=d^2-2$. Check the alignment of the leading grids for the first fifty indices of the example $d=4,e=14$.
8. Verify eight open intervals of width $10^{-16}$ for positive roots of $J_{-1/4}$ and $J_{-1/14}$. For the four pairs $(\alpha,\beta)$ the interval bounds for $\alpha^3(\beta-8\alpha/7)$ are disjoint, increasing and strictly between $0.012$ and $45/3584$.

### Why the brackets certify signs

At a positive rational endpoint $N/D$, remove the positive factor preceding the hypergeometric series for $J_{-1/d}$. The initial term is one. Term $k$ is the previous term multiplied by $-A/B_k$, where

$$
A=dN^2,\qquad B_k=4D^2 k(dk-1).
$$

The code multiplies through by the positive product $B_1\cdots B_k$. Once $B_{k+1}>A$, the tail alternates with strictly decreasing magnitudes. If the partial sums through $k-1$ and $k$ have the same strict sign, they trap the sum on that side of zero. Opposite signs at the two endpoints imply a root inside. Positivity of the lower bound on $\beta-8\alpha/7$ permits the product bounds in the test. No root numbering or uniqueness in a bracket is needed. The limit $45/3584$ follows from the proof of Theorem 5.1, independently of these finite checks.

## 中文复核指引

取正实相位 $t=2x^{d/2}/d$。先读定理 1.1，再看第 6 节如何区分同阶、异阶和相位误差的正负。第 7 节把 $d$ 次幂之比为正有理数的问题化到有理或二次无理相位比。第 1 至 4 节的复曲线论证及第 8 节代数点处的次数公式均不需要第 9 节的猜想。定理 9.1 考察的是横坐标本身。对代数初值，若超越数 $x$ 是极点，或 $f(x)$ 代数于 $\overline{\mathbb Q}(x)$，就称 $x$ 为特殊横坐标。固定 $d$ 并假设第 9 节的贝塞尔数值下界，则有限组特殊横坐标在 $k_{\exp}(\pi)$ 上的超越次数等于其中不同 $d$ 次幂的个数。这里 $k_{\exp}$ 是在代数数域上添入所有代数数的指数值所得的域。

运行上面的命令即可核查八项测试。最后一项只用整数和有理数，在每个端点用两次相邻截断夹住级数，再按异号判定区间内存在正根。它不指定根的序号。第 5 节用渐近展开独立证明了三次分离的最优性。[形式化说明](../FORMALIZATION.md)列出四个 Lean 模块的 48 项声明及各项所需的解析输入。
