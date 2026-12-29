# Reproduce the edition

These instructions start at the root of an anonymous clone. Python 3.11 or later is required. The commands below use a POSIX shell. In PowerShell use `python` for the interpreter and `.venv/Scripts/python.exe` for the virtual environment.

```sh
git clone --branch v0.15.0 https://github.com/gouhai65-dot/math-lean-proofs-1.git
cd math-lean-proofs-1
python3 -B scripts/check.py
python3 -B scripts/generate_tents.py --check
python3 -B verification/tents.py
python3 -B scripts/generate_arcs.py --check
python3 -B verification/arcs.py
python3 -B verification/arc_search.py
python3 -B scripts/generate_flint.py --check
python3 -B verification/flint.py
python3 -B scripts/generate_ratio.py --check
python3 -B verification/ratio.py
python3 -B scripts/generate_signs.py --check
python3 -B verification/verify_signs.py
python3 -B -m unittest discover -s verification -v
```

The manifest covers every tracked file except itself. It detects accidental changes. A checksum supplied with the files is not a signature. Compare against a trusted Git commit or tag before running code. For the source archive run `python3 -B scripts/check.py --no-git`. In an archive, a path is verified against the content manifest but there is no Git index to compare with.

The [tent certificate guide](tents.md) explains the independent root, subdivision and return-walk checks. The verifier does not import the generator. The [arc certificate guide](arcs.md) explains the endpoint, dual price and exhaustive checks. The [Flint–Hills guide](flint.md) describes the continued fraction, exact quadratic arithmetic and independent rational intervals. The [two ratio bounds](ratio.md) use three root brackets, and [five sign patterns](signs.md) have a separate [Chinese proof](signs.zh-CN.md). The test discovery step runs both generators and both independent checkers for these new data sets, including in CI. All generators, verifiers and tests run offline.

## Liouvillian closure and exponential systems

Run `python3 -B verification/test_liouvillian.py -v` for 13 tests on polynomial identities, minors, schedules, multiplicities and inventories. The [guide](liouvillian.md) links the two papers and the source positions. The ordinary build below checks 804 named declarations in 82 modules for this paper. To supply the numerical theorem in a second environment, follow the [pinned external replay](../scripts/liouvillian/README.md) separately with Lean 4.34.1. It requires its own source checkout, build space and dependencies. The main workflow runs the 4.37.1 edition.

## Riccati equations and Bessel zeros

Run `python3 -B verification/test_bessel.py -v` for eight standard-library tests. The [guide](bessel.md) gives the interval method and the scope of the Lean proofs.

## Palindromic series

Run `python3 -B verification/test_palindromes.py -v` for five exact tests. The [guide](palindromes.md) lists the ranges and the limits of the evidence.

## Seven perimeters

Run `python3 -B -m unittest discover -s verification -p 'test_seven.py' -v` for the four new tests. See the [external evidence guide](seven.md) for the optional offline comparison against the original Lean sources and two independent build records.

## Ellipse checks

The [ellipse guide](ellipses.md) explains the two input conventions and the scope of each check. Run `python3 -B -m unittest discover -s verification -p 'test_ellipse*.py' -v` to isolate the independent measurement tests and calculator checks. The full discovery command above runs both groups as well.

## Cylinder checks

Run `python3 -B verification/test_cylinders.py -v` to isolate the four cylinder tests. They are also included in discovery above. For 21 small triples the program constructs undirected adjacency sets and searches by increasing weight through the integer bound, stopping at the first feasible weight. It also tests the four-layer family and deliberately invalid labelings. The unrestricted classification and optimal constants are proved in [Lean](../lean/ExactResults/Cylinders.lean).

## Lean

Install [elan](https://github.com/leanprover/elan) and a Git client with HTTPS support. Have at least 12 GB of free disk for a fresh toolchain, dependencies and build products. Initial duration depends strongly on network speed. A checkout with the toolchain and dependencies already present can omit the cache flag.

```sh
python3 -B scripts/check_lean.py --cache --output build/axioms.json
```

The Python wrapper calls Lean inside [lean](../lean), where elan reads the toolchain file. It checks the exact Git revisions and tracked changes of each dependency. It builds the selected proof modules from source and compares axiom reports against the source inventory. No lockfile update is required. For a manual repeat after these dependencies are present, run the following commands.

```sh
cd lean
lake build
lake env lean Audit.lean
cd ..
```

The [formalization table](../FORMALIZATION.md) describes what a successful audit verifies.

## Typesetting and PDF audit

Use the English and Chinese entry points for [Riccati equations](../papers/bessel), [palindromic series](../papers/palindromes), [seven perimeters](../papers/seven), [ellipses](../papers/ellipses), [cylinders](../papers/cylinders), [signed growth](../papers/directions), [Flint–Hills series](../papers/flint), [projections](../papers/projections), [translated sums](../papers/tents), [radial returns](../papers/radial), [moving semicircles](../papers/arcs), [prescribed exponents](../papers/exponents), [three rotating phases](../papers/sector) and [moving quadratic targets](../papers/quadratic). Each pair of `en.tex` and `zh.tex` files reads one bilingual source. A language switch selects the corresponding prose around common mathematical expressions. Bibliographic entries are typeset in that source. Each paper also has a BibTeX database. The compilation script stages the shared layout and the chosen files in a fresh temporary directory. Direct compilation from the article directory alone lacks these staged inputs.

For Debian or Ubuntu install the TeX packages below. Create the environment in `build` or another ignored directory. Each paper is compiled in both languages. XeLaTeX runs three times with shell escape disabled.

```sh
sudo apt-get install texlive-xetex texlive-fonts-recommended lmodern python3-venv
python3 -m venv build/pdf-env
build/pdf-env/bin/python -m pip install -r scripts/pdf-requirements.txt
build/pdf-env/bin/python -B scripts/pdf_audit.py
python3 -B scripts/papers.py --logs build/logs
build/pdf-env/bin/python -B scripts/pdf_audit.py --pdf-dir build/papers
```

For the first Chinese build the script fetches two original Noto Serif CJK SC font files and their licence at a pinned revision, about 50 MB in total. The script verifies three SHA-256 digests. To work offline, put the same files in a chosen directory and pass `--font-dir DIR --offline` to the script. With a complete local TeX installation no network is then required. An English-only build takes `--lang en`.

The deposited PDFs were built with Tectonic 0.17.0, using a cached TeX bundle with identifier `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`. Tectonic can be selected with `--engine tectonic` and an optional `--bundle DIR`. An offline Tectonic run needs a populated bundle. For a fixed build date use `SOURCE_DATE_EPOCH=1798243200` and UTC.

Different engines and TeX releases may produce different bytes, page breaks and font subset identifiers. Check the source and stored PDF digests, the log for unresolved references or missing glyphs, and the paired PDF anchors. The PDF checker checks object types, embedded fonts, A4 geometry, searchable pages, numbered destinations, bibliography anchors and URI targets. It cannot verify translation quality or prove equivalence of prose.

## Version archives

```sh
python3 -B scripts/package.py --version v0.15.0
```

The output directory must be empty. The package command uses the manifest, verifies the archive members by reading them back and creates a SHA-256 list for the named PDFs and source ZIP. Zip entries use a fixed timestamp, fixed Unix permissions and the stored method so that different compression libraries do not change the bytes. Auxiliary files and third-party checkouts are excluded.

## 中文复验提示

[Liouvillian 闭包专题](liouvillian.md)列出 13 项测试与 82 个模块的 804 条核验声明。默认构建把数值 Schanuel 不等式作为显式参数。[独立重放](../scripts/liouvillian/README.md)在 Lean 4.34.1 下接入上游证明。

[贝塞尔零点指南](bessel.md)说明八项精确测试及有理区间的构造。[回文数指南](palindromes.md)列出五项精确检验与形式化边界。在仓库根目录按顺序检查清单、再生并独立核算三角权、移动半圆、Flint–Hills、核零点与五区间符号证书、运行测试、构建 Lean 并打印公理。[椭圆计算说明](ellipses.md) 区分半轴与平方轴比输入，并列明条件结论。圆柱图的独立测试用邻接表枚举 21 组小参数，另检验四层构造和非法标号。全参数分类与最优系数由 Lean 证明。选用中文 PDF 时，构建器按锁定版本获取字体并校验哈希。已具备全部字体和本地 TeX 环境时可加 `--offline`。中英文正文共享数学公式，但页数可不同。PDF 审查比较引用和定位点，数学证明的审查范围另见[状态表](../FORMALIZATION.md)。
