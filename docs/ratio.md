# Two ratios from three zeros of a Riesz kernel

[Paper in English](../papers/directions/en.pdf) · [中文论文](../papers/directions/zh.pdf) · [Certificate](../certificates/ratio.json) · [Generator](../scripts/generate_ratio.py) · [Verifier](../verification/ratio.py)

Let $\psi(t)=\int_0^1 u\sqrt{1-u}\sin(2\pi tu)\,du$ and $K(t)=t^{3/2}\psi(t)$ for $t>0$. Section 7 of the paper proves that the first two negative components are $(a_0,b_0)$ and $(a_1,b_1)$ and that the first has strictly largest endpoint ratio. The proof of the ratio thresholds uses analytic inequalities alone. This calculation supplies their decimal values.

| Quantity | Strict lower bound | Strict upper bound |
|---|---:|---:|
| $A=b_0/a_0$ | 1.58606025506084615057901 | 1.58606025506084615057902 |
| $C=a_1/b_0$ | 1.38755934116526759392797 | 1.38755934116526759392799 |
| $1-1/A$ | 0.36950692963323961251305 | 0.36950692963323961251306 |

The last row expresses the upper ratio as a relative gap. In $[x/R,x]$ the width is $(1-1/R)x$. The universal guarantee requires $R<A$. At $R=A$ it suffices that some fixed $c>C$ bound all sufficiently late ratios from below. Merely exceeding $C$ at each step permits ratios tending down to $C$ on a subsequence. A rounded central value should never be substituted for an exact threshold.

## Reproduction

From the repository root, with Python 3.11 or later and the standard library, run

```sh
python -B scripts/generate_ratio.py --check
python -B verification/ratio.py
python -B -m unittest discover -s verification -p test_ratio.py -v
```

To work on a separate file use `python -B scripts/generate_ratio.py --output new.json` and `python -B verification/ratio.py new.json`. Output creation is exclusive. No network connection, external tables or floating-point calculations are used. The generator makes fewer than 300 evaluations on a single CPU. Allow a minute and 128 MiB of memory. The verifier checks only six endpoints. The SHA-256 of the distributed ASCII file with LF line endings is `23476a907525ebb6f3bbd03f2b03e1b0f8b00fc662e07dd1de73a322d778d4a4`.

## How to read the certificate

The format is `kernel-ratios-v1`. For the three roots the starting intervals are $(3/4,7/8)$, $(5/4,11/8)$ and $(7/4,15/8)$. Each has exactly one root by the analytic lemma. For each record under `roots`, the two `points` are consecutive integers representing the endpoints in units of $10^{-24}$. Each corresponding `integral` pair encloses $\psi$ at that endpoint in units of $10^{-30}$. The signs in order are $+,-$ for each $a$ and $-,+$ for $b_0$. The ratio arrays use units of $10^{-23}$. Bounds on quotients of positive numbers use opposite endpoints, then round outwards. The upper bound for the relative gap uses the lower bound of $a_0$ and the upper bound of $b_0$.

The file carries no claim about zeros outside the starting intervals. These are exact computer-assisted inequalities checked twice, with no Lean verification of the numerical certificate.

## Generator

Use $\pi=16\arctan(1/5)-4\arctan(1/239)$, obtained by the tangent addition rule. The partial sums of $\arctan(1/d)$ through indices 38 and 39 bound the value from above and below, numbering the first term zero. Check that the resulting bounds lie in $[P,P+10^{-48})$ for the same rational floor $P$. At each trial $t$ put $z=2Pt$. Replacing $\pi$ costs at most $32t\,10^{-48}/105$ since $\int_0^1u^2\sqrt{1-u}\,du=16/105$ and sine is 1-Lipschitz.

The integrated sine terms satisfy

$$
 w_0=\frac{16z}{105},\qquad
 w_{j+1}=-w_j z^2\frac{4(2j+4)}{(2j+2)(4j+9)(4j+11)}.
$$

This follows by integration by parts in the moments of $u^{2j+2}\sqrt{1-u}$ and the two extra factorial factors. On the nonnegative half-line the sine polynomials ending in degrees $4k+1$ and $4k+3$ bound sine from above and below. Start with $\cos x\le1$ and integrate repeatedly to obtain alternating bounds. Stop at degrees 109 and 111, add the error for $P$ outwards, and bisect on the integer lattice. An undecidable sign stops the calculation. The regeneration test compares all bytes.

## Independent verifier

The verifier imports no generator code. It uses $\arctan(1/2)+\arctan(1/3)=\pi/4$ and the first 96 and 97 terms to form lower and upper bounds $p_-,p_+$ for $\pi$, rounded outwards at 50 decimal places. For $z=(p_-+p_+)t$ integrate the Taylor polynomial through degree 104. Taylor's theorem and the Lipschitz bound give total error at most

$$
 \frac{z^{105}}{105!}+(p_+-p_-)t .
$$

Here the moments come independently from $u=1-v^2$ and the binomial theorem,

$$
 \int_0^1u^n\sqrt{1-u}\,du
 =2\sum_{k=0}^n\frac{(-1)^k\binom nk}{2k+3}.
$$

The verifier requires a strict sign change in the prescribed direction and recomputes each outward integer pair. It rejects duplicate fields, fractional numbers, extra data and type changes. Tests move each root bracket by one step, alter a margin, shrink a ratio interval and exercise the input checks.

## 中文摘要

论文第七节用解析估计证明零点位置、最大负分支的唯一性和两个取样阈值。这里用有理数给出十进制包围。先从仓库根目录运行上列三条命令，依次再生证书、独立核验、执行篡改检测测试。两套计算分别采用不同的反正切恒等式、矩公式和 Taylor 余项估计。证书中根的坐标单位为 $10^{-24}$，端点积分单位为 $10^{-30}$，比值单位为 $10^{-23}$。只有同时符合起始区间、相邻格点、符号方向和全部整数余量的记录才能通过。两项阈值以零点比定义，不能把近似小数当作临界值。数值证书尚未在 Lean 中核验。
