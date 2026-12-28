# Palindromic Dirichlet series and recovery of digit couplings

[English paper](../papers/palindromes/en.pdf) · [中文论文](../papers/palindromes/zh.pdf) · [Source](../papers/palindromes/article.inc) · [Tests](../verification/test_palindromes.py) · [Lean](../lean/ExactResults/Palindrome.lean)

The [Lean coverage guide](../FORMALIZATION.md#palindromic-dirichlet-series) lists the hypotheses for the finite recovery, second moment and local pole order proofs. Sections 3 and 5 give two written proofs of continuation.

## What to compare

Fix an integer base $b\ge2$ and a doubly stochastic table $P$. For a word of length $n$, pair the first digit with the last, the second with the penultimate, and so on. In each pair the probability of $(a,y)$ is $P_{ay}/b$. The pairs are independent and an unpaired centre is independent and uniform. Delete the words with leading zero. In the Dirichlet series a retained word has weight equal to the product of the $P_{ay}$ over its pairs.

- With the identity table this is precisely the series over positive base-$b$ palindromes. Section 2 recalls the known prefix formula and its elementary consequences. Section 7 derives the limiting distribution of zeros counted with multiplicity.
- For doubly stochastic tables the two marginals carry no information about their dependence. Theorem 1.1 uses ordinary residues on the lines with real parts $1/2-q$ for integers $1\le q\le b-1$. If the sum of absolute residue differences over $|k|\le K$ is $o(K^{2q})$ on each of these lines, the two tables coincide. When the right digit is a permutation of the left digit, the first line suffices. The result uses infinite data. No error bound for reconstruction from a finite frequency cutoff is claimed.
- Theorem 5.1 distinguishes higher correlations even when covariance vanishes. In base nine, the permutation with images $(1,2,7,6,4,8,5,0,3)$ first has double poles at real part $-7/2$. In Theorem 6.1, copy left to right and interchange zero and one in the copy only at pairs $2,4,8,\ldots$ counted from the outside. The count differs from the palindrome count by at most one, but the line $\Re s=-1/2$ is a natural boundary.

## Finite tests

Run the following at the repository root with standard Python 3.11 or later.

~~~sh
python3 -B verification/test_palindromes.py -v
~~~

1. Compare prefix counts with direct reversal for every positive integer through 4096 in bases 2, 3, 4, 5, 7, 10, 16, 23 and 37.
2. For the same bases and both parities, compute the even moments through degree twelve of the centred padded integers. For moment $2r$ apply a product of shift differences to remove the other exponential modes and recover the leading polynomial coefficient. The calculation uses exact integers and rational numbers.
3. Evaluate the rational generating functions of padded sums at the first two special arguments. Section 8 explains why this specialisation is legitimate.
4. For $2\le b\le9$ check all tested depths by perturbing the flat table along a product of finite differences. Verify positivity, the two marginals and the mixed moments through the first change.
5. Recover the four diagonal mixed cumulants in the base-nine example by differentiating the log of the moment generating function.

## External inputs and limits

The growth and recovery arguments use no conjectural independence input. Individual transcendence of the highest coefficients uses the classical Lindemann and Gelfond–Schneider theorems. The final joint transcendence-degree statements use [the separate logarithm independence input](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean#L15-L25). This project does not import that proof. The arithmetic of the decimal reciprocal sum remains open here.

## 中文说明

定理 1.1 研究各镜像对独立同分布、两侧边缘均匀的模型，中心位若存在则独立均匀。普通留数在前 $b-1$ 条指定竖线上满足上述误差条件即可唯一确定配对表。若右侧数字由左侧数字通过置换得到，第一条线就够了。这是无限频率数据的唯一性结论，有限截断下的稳定恢复仍未解决。

第 3、5 节分别给出延拓证明。第 6 节只在从外向内数的第 $2,4,8,\ldots$ 对复制时交换零和一，得到计数相差至多一而有自然边界的例子。第 7 节讨论零点分布。

[Lean 验证范围](../FORMALIZATION.md#palindromic-dirichlet-series)包括由端点方程恢复配对表、二阶矩、首项系数非零及给定极限下的极点阶数。从留数推出端点方程的论证见正文。第 8 节的联合超越次数结论引用上列外部对数独立性定理，单个最高阶系数的超越性不依赖这项输入。十进制回文倒数和的无理性仍未解决。
