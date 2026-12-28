# Palindromic Dirichlet series and recovery of digit couplings

[English paper](../papers/palindromes/en.pdf) · [中文论文](../papers/palindromes/zh.pdf) · [Source](../papers/palindromes/article.inc) · [Tests](../verification/test_palindromes.py) · [Lean](../lean/ExactResults/Palindrome.lean)

**Status in v0.13.0 — paused.** The mathematical results in this preprint have written proofs. The selected formal proofs and their hypotheses are listed in the [coverage guide](../FORMALIZATION.md). The pause concerns this research topic only.

## What to compare

For a word of length $n$, pair the first digit with the last, the second with the penultimate, and so on. In each pair the probability of $(a,y)$ is $P_{ay}/b$. The pairs are independent and an unpaired centre is uniform. Delete the words with leading zero. In the Dirichlet series a retained word has weight equal to the product of the $P_{ay}$ over its pairs.

- With the identity table this is precisely the series over positive base-$b$ palindromes. Section 2 recalls the known prefix formula and its elementary consequences. Sections 3 and 5 give separate continuation proofs. Section 7 derives the limiting distribution of zeros counted with multiplicity.
- For doubly stochastic tables the two marginals carry no information about their dependence. Theorem 1.1 uses ordinary residues on the lines with real parts $1/2-q$ for integers $1\le q\le b-1$. On each line the sum of absolute residue differences up to frequency $K$ may be $o(K^{2q})$. This proves uniqueness from infinite data. No error bound for reconstruction from a finite frequency cutoff is claimed.
- Theorem 5.1 distinguishes higher correlations even when covariance vanishes. In base nine, the permutation with images $(1,2,7,6,4,8,5,0,3)$ first has double poles at real part $-7/2$. Theorem 6.1 changes the rule at a sparse set of positions and produces a natural boundary.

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

**本专题已暂停。** 两种全平面延拓证明、留数反演、最优列数、混合累积量判据、自然边界和零点分布均见双语正文。Lean 只覆盖状态表列出的步骤。没有从有限频率数据推出数值稳定恢复，也没有解决十进制回文倒数和的无理性。
