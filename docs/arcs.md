# Check closed-cell counts

[English paper](../papers/arcs/en.pdf) · [中文论文](../papers/arcs/zh.pdf) · [Proof status](../FORMALIZATION.md)

Use Python 3.11 or later at the repository root. These programs use only the standard library and exact integers. They run offline.

```sh
python3 -B scripts/generate_arcs.py --example 6 2
python3 -B scripts/generate_arcs.py --check
python3 -B verification/arcs.py
python3 -B verification/arc_search.py
python3 -B -m unittest discover -s verification -p test_arcs.py -v
```

## Data and conventions

The [certificate](../certificates/arcs.json) has a format number and two tables. The small table covers every positive length up to 18 and every nonnegative budget below that length. Each record contains a length, a budget, a claimed maximum, an array of starts and an array of prices. The common list of starts is in chronological order. Each start uses units of the finest grid, so at time $i$ the local period is $P_i=2^{L-i}$ and the closed interval runs from the given start to that start plus $P_i/2$, modulo $P_i$. The prices are supplied in the order the verifier uses them, from step $L$ down to step two of the tree.

For six tests and two allowed failures, starts `[0,4,6,0,0,0]` give 58 hits. The missed cells have left endpoints 33, 34, 53, 54, 61 and 62 in grid units. Increasing the first width from 32 to 33 only adds cell 33. The prices `[1,1,2,3,6]` certify the upper bound 58. See Example 8.2.

## Three checks

1. The [generator](../scripts/generate_arcs.py) updates multiplicities and chooses even centers, keeping a witness for widening. It computes prices by marginal differences. The command with `--check` requires identical bytes. Using `--write` regenerates the JSON file in place.
2. The [independent verifier](../verification/arcs.py) counts failures by adding the open complement of each interval on the integer vertices. For a cell with left endpoint $k$ it takes the lower cost at $k$ and $k+1$. All boundaries are integral, so each test passed strictly inside a cell is passed at both endpoints. The verifier also checks the first width increase by a single cell. For the upper bound it applies the larger of the ordinary reward and the doubled reward minus the supplied price. It adds two prices per level. No knowledge of how the prices were chosen is needed. The 99 larger rows are triples of length, budget and optimum. They use the separate binomial formula and stage recurrence, without expanding any witnesses.
3. The [finite search](../verification/arc_search.py) enumerates all representative lists in Proposition 8.1 through length six. Each bit encodes one grid vertex in one closed cell. Over a list of arcs the program tracks, for each budget, the vertices whose cumulative number of failures is low enough. It then takes the union over vertices within each cell. There are 1,966,080 lists at length six.

No floating-point tolerances, private inputs or downloaded data are used. The endpoint pass takes memory proportional to the number of vertices, at most 262,144 for this file. The finite search processes one branch at a time. The [negative tests](../verification/test_arcs.py) include malformed prices and witnesses, missing data and indexing at the seam. The file digest is in [SHA256SUMS](../SHA256SUMS). The general proof in Lean is independent of these finite runs.

## 中文说明

小表共 171 行，覆盖一步至十八步、预算小于步数的所有组合。每格以左端点编号，接缝两侧均可用零点作见证。先由起点逐顶点统计失误，再用价格独立核算上界，同时检查首弧放宽一格的结果。较大的 99 行用二项式公式和阶段递推复核。连续参数搜索只穷尽到六步。所有计算都使用整数，验证器不导入生成器。上述程序的实现没有纳入 Lean 内核证明。
