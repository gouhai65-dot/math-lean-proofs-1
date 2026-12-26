# 数论与分形

[English](README.md) · [定理与边界](RESULTS.md) · [Lean 验证范围](FORMALIZATION.md) · [复现说明](docs/reproduce.md)

## 一个固定的观察点能看见什么？

把每个坐标写成三进制展开，每一位独立等概率地取 0 或 2。沿有理斜率作线性投影，所得测度有一列不衰减的傅里叶系数。若从任意给定点观察它的方向，角度分布却是绝对连续的。即使观察点就在康托乘积上，去掉这个零质量的点也足够了。区别在于视线的方向会随样本点变化。

[**平面数字测度的非线性像与切片**](papers/projections/zh.pdf) · [英文论文](papers/projections/en.pdf) · [双语源码](papers/projections/article.inc) · [文献库](papers/projections/references.bib)

论文处理平面伯努利数字测度及可用不同整数底数的两个一维数字测度的乘积。同一位的两个坐标可以相关。熵维数大于一时，每个固定中心的距离分布也绝对连续，几乎每个相应条件测度的维数恰好减少一。非等权时，集合切片结论须用典型编码的像，整支集可能给出不同答案。

对 [Yu 猜想 1.3](https://arxiv.org/abs/2309.01298v1) 的平面情形，绝对连续性成立，三个更强的正则性断言一般不成立。量词、反例和外部定理见[结果说明](RESULTS.md)。论文为预印稿，未经过外部同行评议，未主张首创。高维正面断言仍在本文范围之外。

## 复验

从仓库根目录执行。前两条只需 Python 3.11 或更高版本的标准库，第三条还要有 [elan](https://github.com/leanprover/elan)、Git 和公开依赖的网络访问。Windows 可将 `python3` 换成 `python`。

```sh
python3 -B scripts/check.py
python3 -B -m unittest discover -s verification -v
python3 -B scripts/check_lean.py --cache
```

[复现说明](docs/reproduce.md) 给出 PDF 构建、离线输入、文件校验和发行包的操作方法。[持续集成](.github/workflows/verify.yml) 重新构建证明和中英文论文。

主投影与切片定理有书面证明，采用 Shmerkin 已发表的两条维数定理。部分反例论证有独立 Lean 证明，逐项范围见[形式化说明](FORMALIZATION.md)。正面投影定理不依赖数值实验。

本文以 Arithmetic and Fractals 为项目署名。人工智能参与了数学推导、写作和核验。另见[引用元数据](CITATION.cff)、[版本记录](CHANGELOG.md)及[权利说明](NOTICE.md)。
