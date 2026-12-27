# Signs of a dyadic Riesz sum on five closed intervals

**Arithmetic and Fractals** · [中文](signs.zh-CN.md)

Each interval has a long initial run of positive signs in the range certified here. The last fourteen signs include changes of direction. At the last step the negative excursion has a uniform lower bound in magnitude. The sign and size bounds include rational angles and both endpoints. The lengths reach $2^{95850}$, but the largest continued fraction prefix used in the proof has just 19,277 entries.

This is a finite computer-assisted proof. The two programs independently check the integer and rational inequalities below. The analytic arguments are given here. There is no claim of Lean verification, external peer review, an optimal starting time, or a result about limiting growth. AI systems assisted with mathematical development, writing, translation and verification.

## Reproduce the certificate

Use Python 3.11 or later with the standard library. From the repository root run

```sh
python -B scripts/generate_signs.py --check
python -B verification/verify_signs.py
python -B -m unittest discover -s verification -p test_signs.py -v
```

The first command compares bytes with [`signs.json`](../certificates/signs.json). To create and check a fresh file, run `python -B scripts/generate_signs.py --output fresh.json` followed by `python -B verification/verify_signs.py fresh.json`. The generator refuses to overwrite files. The verifier computes its own answer without importing the generator. It compares every field and rejects duplicate keys, extra fields, floating-point inputs and type changes. The tests include corrupted claims, altered witnesses, zero-phase boundaries, strict equality and insufficient margins.

The SHA-256 of [`signs.json`](../certificates/signs.json) in ASCII with LF line endings is `6fd8c19db88a82c8dc828d06fba34e2ed421d8f28324472bc592d633f950a216`. See [`SHA256SUMS`](../SHA256SUMS) for the other files. Hashes identify data. All numerical checks are redone. Each calculation runs on one CPU without a network connection. On CPython 3.14.6 the computations took a few seconds each and peaked below 3 MiB of traced Python allocations, excluding the interpreter. Allow 128 MiB for the process.

## Statement and inputs

For real $\alpha$ and positive integer $N$, define

$$
 S_\alpha(N)=N^{-1/2}\sum_{1\le j<N} j\sqrt{1-j/N}\,
 \left(\sum_{d\mid j,\ d>0}d^{-2}\right)\sin(2\pi j\alpha).
$$

Take $n=1278$, $q=2^{1279}-1$, $p=\lfloor(\sqrt5-1)q/2\rfloor$ and $a=5/7$. Both programs check $\gcd(p,q)=1$. We do not assume that $q$ is prime. For each row choose $L\ge0$ by $(2^{L+1}-1)M<U<(2^{L+2}-1)M$. Set

$$
\begin{aligned}
 K&=Un,\qquad k_0=Mn,\qquad
 k_i=2k_{i-1}+k_0+35i\quad(1\le i\le L),\\
 \beta_i&=\sum_{0\le j<i}2^{-k_j},\qquad
 C_i=p/q+a\beta_i\quad(0\le i\le L+1),\\
 \theta_0&=9/8-\{a2^{K-k_L}\},\qquad
 \alpha=C_{L+1}+\theta 2^{-K},\qquad
 \theta_0+1/256\le\theta\le\theta_0+1/128 .
\end{aligned}
$$

Braces denote fractional part and $35=\lfloor\sqrt n\rfloor$. The width in $\alpha$ is $2^{-K-8}$. For **every real angle** in each of these intervals, $S_\alpha(2^\ell)>0$ at every integer $\ell$ from $\ell_0$ through $K-14$. The last column gives the signs from $K-13$ through $K$ in that order, with 1 positive and 0 negative. The first negative index counted from $\ell_0$ is $\ell_-$. The common prefix length $D$ includes the integer part.

| $M$ | $U$ | $D$ | $\ell_0$ | $k_0$ | $K$ | $\ell_-$ | Last 14 |
|---:|---:|---:|---:|---:|---:|---:|:---|
| 3 | 6 | 2047 | 3075 | 3834 | 7668 | 7664 | `11111111101100` |
| 3 | 15 | 4307 | 3075 | 3834 | 19170 | 19165 | `11111111011000` |
| 3 | 30 | 7959 | 3075 | 3834 | 38340 | 38335 | `11111111011000` |
| 3 | 75 | 19277 | 3075 | 3834 | 95850 | 95847 | `11111111110110` |
| 4 | 42 | 8614 | 3586 | 5112 | 53676 | 53671 | `11111111011000` |

For each $0\le i\le L$ the point $C_i$ occurs among the convergents of this common prefix, with a known next digit $d_i$. Define $A_i=\lfloor\sqrt{d_i^3}\rfloor$. In the final fourteen steps we have

$$
 |S_\alpha(2^\ell)|/\zeta(3)>A_L/2000,\qquad
 S_\alpha(2^K)/\zeta(3)<-11A_L/200 .
$$

## From the sum to rational centres

We work first at irrational $\alpha$. The proof applies separately to each finite range in the table. Put

$$
\psi(t)=\int_0^1 x\sqrt{1-x}\sin(2\pi tx)\,dx,\quad
g(t)=t^{3/2}\psi(t)\quad(t>0),\quad c=\frac{1}{4\pi\sqrt2}.
$$

Write $z=2\pi t$ and $\phi=z-3\pi/4$. The following bound keeps the sign of the remainder.

$$
 g(t)/c=\sin\phi+\frac{3}{2z}\cos\phi+R(z),\qquad
 0<R(z)\le\frac{2}{\sqrt\pi\,z^{3/2}} .
$$

Indeed, integrate $x\sqrt{1-x}e^{izx}$ on a rectangle above $[0,1]$ with the principal square root. The horizontal top integral decays exponentially and the small arc at 1 vanishes. The downward ray at 1 gives $e^{i\phi}\Gamma(3/2)z^{-3/2}(1+3i/(2z))$. The upward ray at 0 gives $-\int_0^\infty y\sqrt{1-iy}e^{-zy}dy$. Its imaginary integrand is positive and at most $y^2e^{-zy}/2$ by squaring the imaginary part of the square root. Taking imaginary parts and multiplying by $t^{3/2}$ proves the formula.

For $t\ge1/2$, bound the two trigonometric terms together by $\sqrt{1+9/(4z^2)}$. In this range $|g(t)|<(\sqrt5/2+2/9)/(12\sqrt2)<19/200$. For smaller $t$ use $\int_0^1 x\sqrt{1-x}\,dx=4/15$. Using also $|\sin u|\le |u|$, $3<\pi<22/7$ and $\int_0^1 x^2\sqrt{1-x}\,dx=16/105$ gives

$$
 c>1/18,\qquad
 |g(t)|\le\min\{(4/15)t^{3/2},(32\pi/105)t^{5/2},19/200\}.
$$

For a reduced $r/v$ with $v>0$, set $\delta=\alpha-r/v$, $D_{r/v}=|\delta|$ and $W=(v^2D_{r/v})^{-3/2}$, so $W$ is the weight attached to this fraction. We have the absolutely convergent formula

$$
 S_\alpha(N)/\zeta(3)=
 \sum_{r/v}\operatorname{sgn}(\delta)\,Wg(ND_{r/v}).
$$

To verify it, $\psi$ is odd with decay $O((1+|t|)^{-3/2})$. With the Fourier transform kernel $e^{-2\pi i t\xi}$ its transform is $\xi\sqrt{\max(1-|\xi|,0)}/(2i)$ by Fourier inversion. For any positive integer $v$, periodize $\psi(N\alpha)$ at spacing $1/v$ by summing over all integers $r$. The sum of absolute values is $O(1+v/N)$ by the decay. Its Fourier coefficient at $j$ on a unit period is $(v/N)\widehat\psi(j/N)$ if $v$ divides $j$, and zero otherwise, by integrating over one period and translating. Multiply by $N^{3/2}/v^3$ and sum over $v$. Combining frequencies $j$ and $-j$ gives exactly $S_\alpha(N)$. Grouping the rational centres by reduction gives a factor $\sum_{h\ge1}h^{-3}=\zeta(3)$.

## A uniform error budget

A nonconvergent satisfies $B=1/(v^2D_{r/v})\le2$. For $v>1$, use the two finite regular expansions of $r/v$. Extending each by a real complete quotient greater than 1 sweeps one side of the fraction. If the preceding denominator is $s$, that side has length $1/(v(v+s))>1/(2v^2)$, and the two sides are opposite by parity. For $v=1$ the nearest integer within distance $1/2$ is a convergent. This proves the assertion directly.

In a band $u\le D_{r/v}<2u$, fractions with $B\le2$ have $v>1/(2\sqrt u)$. Split their denominators into $H\le v<2H$, $H=2^{j-1}/\sqrt u$, $j\ge0$. Spacing at least $1/(4H^2)$ allows at most $2+8uH^2$ points in the two intervals. Hence the sum of $W$ in the band is at most

$$
 \sum_{j\ge0}(2+8uH^2)H^{-3}u^{-3/2}
 =\sum_{j\ge0}(16\cdot2^{-3j}+16\cdot2^{-j})<51 .
$$

For $N=2^\ell$, $\ell\ge0$, there are $\ell$ dyadic bands between $1/N$ and 1. For $D_{r/v}\ge1$ use at most $v$ centres in each half-open unit interval on each side to get total weight at most $2\zeta(2)\zeta(3/2)<24$. For $D_{r/v}<1/N$, the absolute contribution is at most $(4/15)51\sum_{j\ge0}2^{-3j/2}<110$. Thus the error from all nonconvergents is bounded by

$$
 110+\frac{19}{200}(51\ell+24).
$$

For a convergent with denominator $v$ and known next digit $d$, the next complete quotient $\xi$ lies in $(d,d+1)$. If the preceding denominator is $s$ (zero at the initial convergent), the determinant formula gives $B=\xi+s/v$, hence $d<B<d+2$. When the last denominator $v_*$ of the common prefix is reached, the next digit is unknown. Starting **at** $v_*$, the denominators double at least every two steps. Thus the remaining absolute contribution is at most

$$
 \frac4{15}\frac{2}{1-2^{-3}}\frac{2^{3\ell/2}}{v_*^3}
 <\frac{2^{3\ell/2}}{v_*^3}.
$$

## Checking a whole interval

The generator expands the right endpoint until the cylinder width $1/(v(v+s))$ is smaller than $2^{-K-8}$, where $s$ is the preceding denominator. It then undoes the recurrence until the left endpoint lies inside. For adjacent convergents $r/v,b/s$ the open cylinder has endpoints $r/v,(r+b)/(v+s)$. The program tests both endpoints strictly, and the discarded cylinder immediately below the retained one misses the left endpoint. The verifier instead writes both endpoints over $1792q\,2^K$ and runs two simultaneous Euclidean algorithms. They disagree at the first digit after the common prefix, with nonzero remainders. Hence every irrational point in the closed interval has this prefix, and the reported length is maximal.

Keep the designated convergents $C_i$, $0\le i\le L$, separate. The generator groups every other known term by the largest $i$ such that $v^2\ge 2^{k_i}$. The verifier uses $2\lfloor\log_2v\rfloor\ge k_i$, which can move terms across a boundary. Each program checks all its own bounds. The following integer lower and upper weights enclose $W$.

$$
\begin{array}{c|cc}
 &\text{lower}&\text{upper}\\\hline
 1&\lfloor\sqrt{d^3}\rfloor &1+\lfloor\sqrt{(d+2)^3}\rfloor\\
 2&d\lfloor\sqrt d\rfloor &(d+2)(1+\lfloor\sqrt{d+2}\rfloor)
\end{array}
$$

Let $L_i,U_i$ denote the bounds used for $C_i$. Both methods ensure $L_i\ge999A_i/1000$. Write $H_i$ for the sum of upper weights in group $i$ apart from $C_i$, and $E$ for the ungrouped upper weight. The programs verify

$$
\begin{aligned}
 &H_i\le L_i/1000,\qquad v_*^2>2^{k_0},\\
 P_i&=110+\frac{19}{200}\left(51K+24+E+\sum_{j<i}(U_j+H_j)\right)
     +\frac{2^{3K/2}}{v_*^3}<2^{-46}L_i,\qquad
 P_L+\frac{19}{200}H_L<L_L/10000 .
\end{aligned}
$$

The verifier rounds the tail upward using integer division plus one. No rounding toward zero is used for upper bounds.

### The initial positive segment

Put $y=2^{\ell-k_i}$ and $t=2^\ell(\alpha-C_i)$. Endpoint checks give $5y/7\le t\le3y/4$. For the other terms of that group, $D_{r/v}<v^{-2}\le2^{-k_i}$, so the absolute kernel value is at most $y^{5/2}$. At the designated point use $\sin u\ge u-u^3/6$ for $u\ge0$. The ratio of the fourth and second moments with weight $\sqrt{1-x}$ on $[0,1]$ is $16/33$. Thus

$$
 g(t)\ge \frac{32\pi}{105}t^{5/2}
 \left(1-\frac{8}{99}(2\pi t)^2\right).
$$

For $y\le1/2$ this exceeds $0.21y^{5/2}$, and for $y\le1/8$ it exceeds $0.38y^{5/2}$. Use $3<\pi<22/7$ and square the positive bounds. Subtract the contribution of the other terms of the group to get $0.209L_i y^{5/2}$ or $0.379L_i y^{5/2}$, respectively, as lower bounds.

For $\ell_0\le\ell<k_0-14$ every group is in the second range. Keep group zero and bound the remaining error by $C=111+(19/200)(51k_0+24+E)$, since the tail costs less than 1. Both programs verify the strict comparison

$$
 2^{5(k_0-\ell_0)}C^2 < (379L_0/1000)^2.
$$

The generator finds the largest admissible integer $h=k_0-\ell_0$ by first subtracting one from the numerator of the squared rational ratio, dividing by the denominator with downward rounding, then taking the integer base-two logarithm and dividing by five with downward rounding. The verifier raises $h$ one unit at a time using cross multiplication. Their gains agree at 759 or 1526 steps.

### From one designated term to the next

For $k_0-14\le\ell\le K-14$, take the largest $i$ with $y\ge2^{-14}$. Later groups have positive net contribution. If $y\le1/2$, the current group contributes at least $0.209\cdot 2^{-35}L_i>2^{-38}L_i$.

Otherwise $y$ is an integral power of two at least 1. The programs verify $0\le t-5y/7\le e=2^{-14}$ at the last possible time for the group, hence at every earlier time when it is selected. The last time is $k_{i+1}-15$ for $i<L$ and $K-14$ for $i=L$. The fractional part of $5y/7$ cycles through $5/7,3/7,6/7$. For the first two, use the sine chord with slope 4 in turns from the closest zero. For the third, the distance to $7/8$ is at least $1/56-e$, so use $r=6(1/56-e)$ and $\sin r\ge r-r^3/6$. In the three cases the lower bounds on $g(t)/c$, allowing the negative cosine term $-3/(4\pi t)$, are

$$
 4(7/8-5/7-e)-7/20,\quad
 4(3/7-3/8)-7/40,\quad
 r-r^3/6-7/80 .
$$

Each exceeds $0.018$, giving $g(t)>0.001$. The rest of the group costs at most $(19/200)H_i$. Thus in both ranges the group exceeds $2^{-38}L_i$. Subtract $P_i$ to obtain $S_\alpha(2^\ell)/\zeta(3)>2^{-39}A_i$.

### Last fourteen steps and endpoints

Here only $C_L$ is retained. Its argument is $t=2^\ell(\alpha-C_L)>2^{20}$. The formula for $g$ gives $|g(t)/c-\sin(2\pi t-3\pi/4)|<1/t$. Both programs check that the whole argument interval lies strictly between adjacent zeros $3/8+j/2$ and $3/8+(j+1)/2$. An even $j$ gives a positive sign. Let $\Delta$ be the minimum distance to either boundary in turns. Use $B_\ell=4\Delta$ as a lower bound on the absolute sine. At $\ell=K$ the fractional part of $t$ lies in $1/8+[1/256,1/128]$. The sine is negative and its magnitude is at least $\cos(\pi/64)>499/500$, so use $B_K=499/500$.

The magnitude divided by $\zeta(3)$ is at least

$$
 \left(\frac{B_\ell-2^{-20}}{18}-\frac1{10000}\right)L_L.
$$

The verifier checks that multiplying the factor by $999/1000$ still gives more than $1/2000$ throughout and more than $11/200$ at the last step. The positive margins force the indicated signs. All the margins used above are independent of the irrational angle for each fixed row and step. The finite sine sum is continuous. Approximating a rational angle or an endpoint by irrationals inside the interval preserves the same positive margins. This proves the full assertion.

## Folded fractions and certificate fields

The following check explains several very large unprescribed digits. It is separate from the sign bound, which includes the weights of all those terms.

Use the finite regular expansion of $\beta_{L+1}$ whose last index is even, starting at index zero. The generator uses Euclidean division, replacing a final digit $b$ by $b-1,1$ if needed. The verifier starts from $\beta_1=[0;2^{k_0}-1,1]$. Given $\beta_i=[0;b_1,\dots,b_l]$ with even $l$, it appends

$$
 T-1,\ 1,\ b_l-1,\ b_{l-1},\ldots,b_1,\qquad T=2^{k_i-2k_{i-1}}.
$$

Merge $1,0,b_{l-1}$ into $1+b_{l-1}$ if needed. In fact the appended complete quotient is $T-[0;b_l,\ldots,b_1]$. The reversed fraction equals the ratio of the preceding denominator to the current one, which is $v=2^{k_{i-1}}$ by oddness of the numerator. The determinant identity for even $l$ gives the increment $1/(Tv^2)=2^{-k_i}$. The verifier evaluates the new prefixes backwards. For every convergent $f$ of this finite word, both programs check that the point $2^K a(f-\beta_{L+1})$ is outside the closed $\theta$ interval. The minimum distances, rounded down to thousandths, are $0.295,0.700,0.700,0.271,0.700$.

The JSON document uses `format` equal to `dyadic-signs-v1` and one entry of `windows` per row. All indices start at zero. Integer bit lengths exclude leading zeros.

- `parameters`, `levels`, `K`, `theta_over_1792` and `n` give $(M,U)$, the $k_i$, the final exponent, the numerators of both offsets over 1792 and the common input $n$.
- `prefix_length` is $D$. For `digits_sha256` use each common digit in lowercase hexadecimal with no prefix or padding, followed by one LF, including the last digit. `cutoff_bits` is the bit length of $v_*$. `anchor_indices` and `anchor_lower_bits` give the positions of $C_i$ and bit lengths of $A_i$.
- `fold_length` counts all entries including the initial zero. `fold_clearance_per_mille` gives the floor of 1000 times the minimum distance above. For each undesignated convergent $r/v$ with **known** next digit $d\ge 2^{100}$, `large` lists its position, the bit lengths of $v,d$ and the index of $f=(r/v-p/q)/a$ in the folded list. Both programs also check $q\mid v$. For $(M,U)=(3,75)$ the eight indices of $f$ are $3,6,7,9,12,14,15,17$.
- `positive_from`, `first_negative` and `last14` record $\ell_0,\ell_-$ and the sign word. `phase_gaps` gives $\Delta$ multiplied by `gap_scale` $=1792\cdot 2^{13}$, an exact integer at each step. The verifier works in these integer units after reduction modulo seven. The generator uses the full rational arguments.

## Sources and scope

The mathematical setup follows Arithmetic and Fractals, [*Signed growth of half-order divisor sums on dyadic and irregular samples*](../papers/directions/en.pdf), sections 2–4 and the appendix on kernel estimates. The parameters and all data for these finite examples are specified here. No asymptotic existence theorem or external numerical table is used. For the general folding identity of Mendès France see Alfred J. van der Poorten, [*Symmetry and folding of continued fractions*, Proposition 3, p. 604](https://doi.org/10.5802/jtnb.377), Journal de Théorie des Nombres de Bordeaux **14** (2002), 603–611. The calculation above includes the special case it needs.
