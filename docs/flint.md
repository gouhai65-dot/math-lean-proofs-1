# Checking the two-digit continued fraction

[English paper](../papers/flint/en.pdf) · [中文论文](../papers/flint/zh.pdf) · [Sign certificate](../certificates/flint.json) · [Proof status](../FORMALIZATION.md)

## The integer rule

Section 5 defines a specific infinite continued fraction. The [digit program](../scripts/binary_cf.py) implements register instructions and constructs the next word using only integers. A loop count is read once at entry. Consecutive repetitions of an assignment to a different register leave the result of one assignment. Consecutive increments of the same register add the repetition count.

```sh
python3 -B scripts/binary_cf.py 120
```

The first 120 digits have twos exactly at positions 6, 42 and 110, counting from one. The two rational endpoints in the output are consecutive Farey neighbours. Their difference is less than $10^{-51}$. The program computes a prefix of the argument. It does not estimate a series value from those digits. Large invocations may be very expensive because the enumeration includes every bounded-loop program.

## The change at a convergent

Write $\varphi=(1+\sqrt 5)/2$, $\beta=\varphi-1$, $W=\sqrt 5$. Lemma 5.1 compares two choices of the next digit after a long run of ones. The goal is a strictly positive lower bound on the limit of $\pi^2 q(F(x_{\varphi+1})-F(x_\varphi))$. For $u=m+b\beta$ the uncombined difference of the scaled kernel terms is

$$
u^{-3}\left[\left(\frac{u}{W+1}-b\right)^{-2}
                -\left(\frac{u}{W}-b\right)^{-2}\right].
$$

The [generator](../scripts/generate_flint.py) works in $\mathbb Q(\sqrt 5)$ in the basis $(1,\varphi)$. It uses the norm expression in (5.5). The rational pair stored for each entry gives the two coordinates of its field element. The [independent checker](../verification/flint.py) evaluates the two kernels displayed above separately. It brackets $\sqrt 5$ by rationals using integer square root, derives integer coordinates for the unit powers and tests strict inequalities by interval endpoints. It does not import the generator.

```sh
python3 -B scripts/generate_flint.py --check
python3 -B verification/flint.py
python3 -B -m unittest discover -s verification -p 'test_flint.py' -v
```

For the nine unit powers the lower bounds sum to $2.19$. For five additional nonunits they sum to $3.22$. The omitted negative part on the unit orbit is less than $3.38$. On other orbits the negative part is bounded by $17$ times a sum of inverse powers of absolute norms. For this sum the proof and generator use the integral bound starting at 4. The checker sums the bounding terms from 4 to 31 explicitly, then integrates from 31. Both bounds are below $0.086$. Thus the normalized limit exceeds $71/125$. The reduction from the infinite series to these inequalities, including the order of limits and uniform control for all allowed completions, is proved in the paper.

The tests include deliberately inflated entries, repeated terms and altered tail bounds. The two code paths verify finite calculations. Neither supplies a formal proof of Lemma 5.1 or of Theorem 1.3.

## 中文复验提示

先运行数字递推。下标从一开始，前 120 位恰在第 6、42、110 位为二。程序同时输出包含该实数的有理区间。再运行证书再生与独立核算命令。前者用二次域精确运算，后者在化为范数公式之前分别包围两个核，并采用不同分割点核对无穷负尾界。两个程序都不使用浮点数。由格点极限到有限表的论证、递推的普遍性以及代数无关性推论均见论文第 5 节。
