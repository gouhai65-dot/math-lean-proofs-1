# Exact checks for translated divisor sums

[English paper](../papers/tents/en.pdf) · [中文论文](../papers/tents/zh.pdf) · [Certificate](../certificates/tents.json) · [Lean status](../FORMALIZATION.md)

The certificate supplies finite facts for the root brackets in Theorem 1.3, the success band in Theorem 8.1 and the return construction in Lemmas 8.2–8.3. The analytic estimates and the projection theorem needed for the final conclusion are in the papers.

## Run without a network connection

Use CPython 3.11 or later at the repository root. Neither program needs a package installation, a numeric table or a compiled extension beyond the standard library.

```sh
python3 -B scripts/generate_tents.py --check
python3 -B verification/tents.py
python3 -B -m unittest discover -s verification -p test_tents.py -v
```

To regenerate into a new file use `python3 -B scripts/generate_tents.py --output build/tents-new.json`. The generator refuses to overwrite an existing file. Verify it with `python3 -B verification/tents.py build/tents-new.json`. Without an output option or check flag the generator prints JSON.

The canonical file has SHA-256 `815246e8ee25af43106f50fdfbee0bcbacac53b7d8d7e26926577ef23e2ab82c`. The regeneration check compares bytes, while the separate verifier checks the mathematical data. For example, a different valid subdivision could verify without matching the released byte sequence. See [SHA256SUMS](../SHA256SUMS) for source and test file hashes.

The two programs run serially on one CPU. A CPython 3.12 run used about 57 MiB for generation and 100 MiB for verification in peak working set. Allow 256 MiB for each and several seconds to a minute depending on the machine. The verifier uses a grid of side 512 and only the return component in the 800-step recurrence. It never enumerates all the return words.

## Format and meaning

The top-level JSON object has format `tent-v1`. Inputs come from equations (7.1), (8.6) and (8.7) of the paper. The two implementations use separate trigonometric routines and independent representations of the graph. Integers and fractions are exact. Finite decimals in the article are rationals.

| Data | Meaning and required checks |
| --- | --- |
| `root_scale`, `left_numerators` | Divide each given numerator and its successor by $10^{15}$. The signs of $4\sin(2\pi\cdot5t/4)-3\sin(2\pi t)-\sin(4\pi t)$ are $+,-$ in the first bracket and $-,+$ in the second. Section 7 proves these isolate the intended roots. |
| `subdivision` | Preorder traversal. Start with $[7/4,89/20]\times[0.076,0.088]$. Each H or u bisects that variable at the exact midpoint and visits the lower half first. A dot certifies a leaf. The parser rejects missing children and trailing data. |
| `walks` | Cell side count 512, starting cell $(364,32)$, strict margin $1/1000$, retained count, cell checksum, component size, internal edge count and seven exact return counts. Decimal strings hold the return counts. |
| `walks.cells_sha256` | For each retained pair $(i,j)$ in lexicographic order encode $512i+j$ as a three-byte unsigned big-endian integer. Hash the concatenation with SHA-256. The verifier recomputes every cell decision. |

## Why the checks work

1. [Generation](../scripts/generate_tents.py) rounds a rational number of turns to the nearest multiple of $2^{-64}$, ties to even. The sine error is at most $\pi 2^{-64}<4\cdot2^{-64}$. For a grid angle, use complementary angles, symmetries and $\cos x=\sqrt{(1+\cos(2x))/2}$ on the first quadrant. Repeated doubling ends at an axis. On scale $2^{240}$ the integer square root rounded down gives a lower endpoint and adding one to the downward upper evaluation gives a safe upper endpoint.
2. [Verification](../verification/tents.py) uses Machin's formula and alternating bounds to obtain $\lfloor 10^{32}\pi\rfloor$. Reducing the phase to half a turn on either side of zero bounds the input error by two units of $10^{-32}$. The degree 49 sine recurrence uses signed floor division. Each error after the first is multiplied by less than one half before a new loss of less than one unit. The total error from rounding, input and the Taylor tail is below 52 units. Section 9 gives the inequality for each contribution.
3. At each of the 62 leaves, add $22s_H/21+42s_u$ to the upper endpoint at the centre, with full side lengths $s_H,s_u$. These constants are half the upper bounds on the absolute partial derivatives. The largest result is below $-0.0107195$. The verifier also checks the rational margins used to start the even levels at 16 and 18, respectively.
4. For each closed cell take the minimum vertical sine and the two horizontal maxima separately, including the middle mesh point in the doubled horizontal phase. All critical phases inside each interval are covered. Verify that each enclosure lies strictly on one side of the cutoff. Failure of this sufficient test leaves the true cell minimum undecided. There are 129848 retained cells.
5. The generator appends a bit to each coordinate modulo 512. The verifier enumerates the four possible predecessors of each target. Intersect the forward and backward reachable sets of the initial cell, leaving 3430 vertices and 7725 internal directed edges. No return walk can leave this component. The generator counts by adding a final edge. The verifier sums over first steps towards the fixed endpoint. Both count walks with repetitions and no identification under rotation.
6. At lengths 16, 32, 64, 128, 256, 512 and 800 the exact counts must agree. The 800-step count has 923 binary digits. Reading the first bit pair of each visited cell recovers distinct planar blocks. The fixed terminal cell completes the last windows. Arbitrary concatenations give the cell inequalities at every doubling time, including points with two possible binary expansions.

## Trust boundary

The file, checksums and negative tests make the computation reproducible. Correctness still depends on the displayed analytic arguments, the checker and Python integer arithmetic. The Lean modules prove general counting, coding and transfer statements. The specific cell table and the 800-step total are checked outside Lean. The positive-measure conclusion also uses the every-centre theorem in [the companion paper](../papers/projections/en.pdf).

## 中文说明

在仓库根目录依次运行顶部三条命令，分别逐字节再生、独立核算并执行测试。生成器用二进角半角公式和正向递推，验证器用 Machin 公式、整数泰勒界、逐格前驱和反向递推。两个程序都只用标准库。正文第 9 节给出舍入证明。方格分离极值判据是充分条件，未通过的格子仍可能处处满足所需不等式。Lean 已验证通用组合和传递原理。具体数表、首段接入和投影切片的证明范围见[验证说明](../FORMALIZATION.md)。
