# 根的位置、打包与删除如何改变彩虹图配额阈值？

[Zenodo collection v1.0.0](https://doi.org/10.5281/zenodo.25149212) · [All versions](https://doi.org/10.5281/zenodo.25149211)

**Rainbow quota thresholds for rooted graphs: attachments, packings and deletion**

QingCaiA · 2026-12-13 · v1.0.0 · Lean 4.19.0

给定 $k$ 种颜色及每种颜色必须涂的边数，总和等于完全图 $K_n$ 的边数。我们要找一个最小起点，从此每个阶数、每份合法配额都能找到一个精确实现，同时避开指定的彩虹图。副本可以有额外边，目标上的边必须全局异色。基础问题见 [Wu 与 Yan 的定义 1.3 和问题 1.5](https://arxiv.org/abs/2309.05606)。

## 一个能看出差别的例子

取第 110 项中的双深根型目标。每个中心伸出两条由三角形串成的臂，父子中心间由两条边相连，沿树向下深度严格递减。取根深分别为 $r,r,j$ 的三棵树，$1\le j<r$，加两条直边，将第一根分别接到另外两根。固定整个目标后令颜色数增长。

| 在精确实现配额后允许的操作 | 阈值增长阶 | 取 $r=2$ |
|---|---|---|
| 不再改动 | $\Theta_H(k^{1+1/(2r+1)})$ | $k^{6/5}$ 阶 |
| 自选至多一种颜色，忽略该色的全部边 | $\Theta_H(k^{1+1/(2r+2)})$ | $k^{7/6}$ 阶 |

第二行除以第一行趋于零。删除发生在满足配额之后。若事先把颜色数从 $k$ 改成 $k-1$，问题的量词就变了。

## 两条阅读路线

1. **先看接合位置。** 第 106 项在指定点挂最长双臂、额外路径内点私有且长度至少五等条件下，证明保留的直边图含环时阈值为线性阶。直边至多一条和直边构成至少两条边的森林时，分别得到上表两种幂次。第 111 项再问单臂接在何处会改变幂次，并给出非单位分子的必要条件。第 109 项换用在森林上挂私有环的模型，将根处三角形数截断为 0、1、至少 2，刻画文中定义的替换等价。它没有给出任意仙人掌图的完整分类。
2. **再看哪些根可以一起用。** 第 107 项在指定窗口中区分可用根、共根双臂打包以及桥接双中心打包。各份之间也要求颜色互异。第 110 项沿用其中的 28 个数学模块，将共同打包和删除预算纳入同一个起点估计，得到上表的转折。

一般固定图能否实现 $k^{13/11}$ 阶仍未解决。下列编号用于追溯工作，模块、声明及各项结果有复用，不能把声明数相加当作独立发现数。

## 证明入口 · Proof map

| 编号 | 项目 · Project | Lean 主声明 | 证据 | 模块 / 声明 |
|---:|---|---|---|---:|
| 106 | [长路与直边的阈值三分](https://github.com/QingCaiA/rainbow-mixed-bridges/blob/6b377d902145ffa98484a7a21f4ac5b4c17529c8/PAPER.md) · [Direct edges and long paths](https://github.com/QingCaiA/rainbow-mixed-bridges/blob/6b377d902145ffa98484a7a21f4ac5b4c17529c8/README.md) | [Rainbow.Crossing.trichotomy](https://github.com/QingCaiA/rainbow-mixed-bridges/blob/6b377d902145ffa98484a7a21f4ac5b4c17529c8/CLAIMS.md) | [核验](https://github.com/QingCaiA/rainbow-mixed-bridges/blob/6b377d902145ffa98484a7a21f4ac5b4c17529c8/verification/check.txt) · [查新](https://github.com/QingCaiA/rainbow-mixed-bridges/blob/6b377d902145ffa98484a7a21f4ac5b4c17529c8/PRIORITY.md) | 174 / 3406 |
| 107 | [可用根与联合异色打包](https://github.com/QingCaiA/rainbow-root-packing/blob/566d6d830c4a95ada55a07c448e81c5221b05529/PAPER.md) · [Roots and globally rainbow packings](https://github.com/QingCaiA/rainbow-root-packing/blob/566d6d830c4a95ada55a07c448e81c5221b05529/README.md) | [Rainbow.Packing.separation](https://github.com/QingCaiA/rainbow-root-packing/blob/566d6d830c4a95ada55a07c448e81c5221b05529/CLAIMS.md) | [核验](https://github.com/QingCaiA/rainbow-root-packing/blob/566d6d830c4a95ada55a07c448e81c5221b05529/verification/check.txt) · [查新](https://github.com/QingCaiA/rainbow-root-packing/blob/566d6d830c4a95ada55a07c448e81c5221b05529/PRIORITY.md) | 31 / 1708 |
| 109 | [私有环的三个带根状态](https://github.com/QingCaiA/rainbow-cactus-ports/blob/5f1b7befd8760656eb33ff6870fff1766d54c076/PAPER.md) · [Three root states for private cycles](https://github.com/QingCaiA/rainbow-cactus-ports/blob/5f1b7befd8760656eb33ff6870fff1766d54c076/README.md) | [Rainbow.Ports.equivalence](https://github.com/QingCaiA/rainbow-cactus-ports/blob/5f1b7befd8760656eb33ff6870fff1766d54c076/CLAIMS.md) | [核验](https://github.com/QingCaiA/rainbow-cactus-ports/blob/5f1b7befd8760656eb33ff6870fff1766d54c076/verification/check.txt) · [查新](https://github.com/QingCaiA/rainbow-cactus-ports/blob/5f1b7befd8760656eb33ff6870fff1766d54c076/PRIORITY.md) | 139 / 2444 |
| 110 | [降深双臂树的混合删除与指数跳变](https://github.com/QingCaiA/rainbow-quota-atlas/blob/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-root-directions/PAPER.md) · [Mixed deletion on rooted trees](https://github.com/QingCaiA/rainbow-quota-atlas/blob/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-root-directions/README.md) | [Rainbow.Directions.jump](https://github.com/QingCaiA/rainbow-quota-atlas/blob/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-root-directions/CLAIMS.md) | [核验](https://github.com/QingCaiA/rainbow-quota-atlas/blob/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-root-directions/verification/check.txt) · [查新](https://github.com/QingCaiA/rainbow-quota-atlas/blob/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-root-directions/PRIORITY.md) | 47 / 2104 |
| 111 | [单臂接合分类与非单位分子的必要条件](https://github.com/QingCaiA/rainbow-quota-atlas/blob/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-arm-closure/PAPER.md) · [Single-arm attachments and necessary conditions](https://github.com/QingCaiA/rainbow-quota-atlas/blob/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-arm-closure/README.md) | [Rainbow.ArmClosure.necessary](https://github.com/QingCaiA/rainbow-quota-atlas/blob/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-arm-closure/CLAIMS.md) | [核验](https://github.com/QingCaiA/rainbow-quota-atlas/blob/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-arm-closure/verification/check.txt) · [查新](https://github.com/QingCaiA/rainbow-quota-atlas/blob/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-arm-closure/PRIORITY.md) | 193 / 3966 |

## 固定源码 · Pinned sources

第 110、111 项首次以总库子目录公开。文中“本地”指最初验收时的状态。下表保留原提交及文件树标识，公开链接指向相同内容。

The first public copies of 110 and 111 are subdirectories of the atlas. Their original notices describe the earlier local review. The Git tree hashes identify the exact source snapshots.

| Project | Source commit at acceptance | Git tree |
|---|---|---|
| [rainbow-mixed-bridges](https://github.com/QingCaiA/rainbow-mixed-bridges/tree/6b377d902145ffa98484a7a21f4ac5b4c17529c8) | 6b377d902145ffa98484a7a21f4ac5b4c17529c8 | b4ddc5411e915cdad955bfa91ecbda45dbf6a14d |
| [rainbow-root-packing](https://github.com/QingCaiA/rainbow-root-packing/tree/566d6d830c4a95ada55a07c448e81c5221b05529) | 566d6d830c4a95ada55a07c448e81c5221b05529 | 53e6446fbef87a37e3988165964343407ea0fd25 |
| [rainbow-cactus-ports](https://github.com/QingCaiA/rainbow-cactus-ports/tree/5f1b7befd8760656eb33ff6870fff1766d54c076) | 5f1b7befd8760656eb33ff6870fff1766d54c076 | 0065dedbe09117319ca8c624e75ade4aa788e4be |
| [rainbow-root-directions](https://github.com/QingCaiA/rainbow-quota-atlas/tree/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-root-directions) | eee6ae686ea90c1f8b9d43e343dcbbf5f7965585 | ea37eac81b5831281936780c703c73d55d8a2ce5 |
| [rainbow-arm-closure](https://github.com/QingCaiA/rainbow-quota-atlas/tree/199daa9dc6c08e5b51baea7d88a07627e73b2c36/studies/rainbow-arm-closure) | 0dcb0ca1b72942da7df558f1759cdf551af1b40e | 94910b0844e24f615696af7b8ee5ff1c2e5ee38d |

## English guide

Fix the target before taking the number of colours to infinity. The ordinary threshold requires a suitable colouring for **every** sufficiently large host order and **every** ordered vector of exact edge counts. A copy is non-induced and every target edge must have a distinct colour, including across components.

For the two-deep-root family in study 110, first realize every prescribed count, then optionally remove the edges of one chosen colour. At depth two this changes the order from $k^{6/5}$ to $k^{7/6}$. Study 107 explains the underlying distinction between an abundance of individually usable roots and what can be packed simultaneously. For attachment rules, start with 106, then compare 111 on single arms and 109 on private cycles. The equivalence in 109 is relative to its stated tests. The necessary conditions in 111 leave the general $13/11$ problem open.

## 复验与引用 · Reproduction and attribution

每个目录都是独立的 Lean 工程。不要合并各自的 Rainbow 命名空间。先读对应 README，按锁定工具链与依赖在独立目录执行核验。使用干净副本可保留随附日志。引用单项时给出项目名、固定版本与主声明。

Run each project separately in a clean copy with the pinned Lean toolchain, Git and Python. In its directory, follow its README for dependencies. A typical sequence is

~~~sh
lake exe cache get
python verify.py
~~~

Check the recorded statements and axioms against the claim map. The logs report compilation, a transitive axiom audit and kernel replay. Shared modules are counted within each project. Statements about prior work are limited to the searches documented in each PRIORITY.md.

QingCaiA · 原创代码 MIT，原创论文与说明 CC BY 4.0。各子目录保留来源、许可及修改说明。OpenAI Codex 参与数学论证、Lean 形式化、检验、查新、写作和专题整理。未经过外部同行评审，未确认全球首创。

Original code is under MIT. Original papers, figures and documentation are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Retain the notices in each project. Third-party material keeps its own terms. OpenAI Codex contributed to the mathematics, Lean proofs, checks, literature searches, writing and integration. No independent peer review or worldwide priority is claimed.
