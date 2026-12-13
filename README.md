# 彩虹图的逐色配额阈值

[专题包 v1.0.0](https://doi.org/10.5281/zenodo.25149212) · [跨版本 DOI](https://doi.org/10.5281/zenodo.25149211)

[专题导读：根的位置、打包与删除](studies/README.md) · [混合删除的指数跳变](studies/rainbow-root-directions/PAPER.md) · [单臂接合与分子障碍](studies/rainbow-arm-closure/PAPER.md)

**Rainbow quota thresholds**　·　QingCaiA　·　Lean 4

[论文与主定理](THEOREMS.md)　·　[证明依赖](DEPENDENCIES.md)　·　[固定版本与 DOI](ARCHIVE.md)　·　[复核与引用](CITATION.md)　·　[English](ENGLISH.md)

> **实验定位与 AI 分工置顶说明（Important Scope & Human–AI Disclosure）：**  
> 本总库汇总的是 **2026 年 12 月 12–13 日**一次由研究者（**QingCaiA / Qiaoyi Huang**）发起、由 **OpenAI Codex（GPT-6.3 Astra）** 执行完成的探索性 AI 自动化数学研究实验归档。所链各轮项目的数学论证、Lean 4 形式化源码、核验脚本及文字说明均由 Codex 生成，**发起人尚未对底层数学证明作个人独立核验**。此处汇总的 58 个已公开版本与对应 Zenodo DOI 均为可复核的实验记录与数据集，**不应视为 58 篇或 97 篇独立同行评审人类论文**；全部结果均未经外部同行评审，亦不据此主张全球优先权。完整人机分工、交互证据与实证审计见主审计仓库：[QingCaiA/codex-math-research-audit](https://github.com/QingCaiA/codex-math-research-audit)。

预先指定每种颜色必须涂多少条边。完全图大到什么程度，才能对**每一份**合法配额都找到一个染色，避开指定的彩虹图？

## 从两条松链看无穷多个增长阶

把三角形依次串起，相邻两片只共一个顶点，其他片不相交，各个连接点互不相同。固定片数后再增加色数 $k$。四片和五片同阶，六片和七片同阶，但后一对的阈值除以前一对的阈值趋于零。

| 松链片数 | 4、5 | 6、7 | 8、9 | $2r$、$2r+1$，固定 $r\ge2$ |
|---|---|---|---|---|
| 阈值量级 | $k^{6/5}$ | $k^{8/7}$ | $k^{10/9}$ | $k^{1+1/(2r+1)}$ |

[松链成对阶与无穷谱](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/PAPER.md)　·　[Lean 成对阶](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/Rainbow/Law92.lean#L69)　·　[无穷性](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/Rainbow/Results92.lean#L64)　·　[10.5281/zenodo.25142833](https://doi.org/10.5281/zenodo.25142833)

## 五个阅读入口

| 问题 | 从哪里读起 | 结论的范围 |
|---|---|---|
| 什么结构决定增长阶？ | [2-树分类](https://github.com/QingCaiA/rainbow-two-tree-orders/blob/50e6d74f98c8a4d3db984a2d5ae6671891903315/PAPER.md) | 至少五点的固定 2-树恰有三种增长阶。一般退化度二图可有无穷多种 |
| 为什么松链成对降阶？ | [递归上界](https://github.com/QingCaiA/rainbow-chain-recursion/blob/8c1704040448424f5b90110119cc6fc97934f4d6/PAPER.md)、[松链成对阶与无穷谱](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/PAPER.md) | 上界适用于所有足够大的宿主。下界找到使所有实现都含目标的配额 |
| 哪些指数能够实现？ | [整数分母的实现](https://github.com/QingCaiA/rainbow-quota-spectrum/blob/084253e8b56743a79bafb16fb6e4661e3f1553e7/PAPER.md)、[带根替换](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/PAPER.md) | 每个整数 $d\ge4$ 都能实现 $1+1/d$。受限的桥替换只改变分母 |
| 把同样的臂接到不同根，结果相同吗？ | [三角仙人掌反例](https://github.com/QingCaiA/rainbow-triangle-cacti/blob/64713c7310af5c224dc0f004bb38c34ccc3f6161/PAPER.md)、[局部同构的两根](https://github.com/QingCaiA/rainbow-rooted-forests/blob/5b49129f5ec26d570023dbf14532559660ad52d3/PAPER.md) | 相同删叶过程或任意给定半径的局部同构，都不足以在一般情形下保证同阶 |
| 删掉一些点还能恢复原阶吗？ | [删点代价](https://github.com/QingCaiA/rainbow-chain-powers/blob/d378cb33c6f7399b12588b2a2a6b40470295a789/PAPER.md)、[保阶预算与反例](https://github.com/QingCaiA/rainbow-deletion-inversion/blob/cd3d1197bad95beb6f2733912936491b671ff49d/PAPER.md) | 对所有固定松链都保阶的预算由三片链决定，每条链的常数可各自不同 |

## 问题的精确定义

固定有限简单图 $H$。对正整数 $k$，$g(H,k)$ 是满足下列条件的最小起点 $N$。对每个 $n\ge N$ 以及每个满足 $\sum_i e_i=\binom n2$ 的有序非负整数向量 $(e_1,\ldots,e_k)$，都存在一个完全图 $K_n$ 的边染色，颜色 $i$ 恰好使用 $e_i$ 次，且没有彩虹 $H$。若不存在起点则记为无穷。副本允许额外边，目标的全部无向边必须两两异色，包括不同分量上的边。

原问题见 [Wu 与 Yan 的定义 1.3 和问题 1.5](https://arxiv.org/pdf/2309.05606v1#page=2)。这里汇集 58 个已公开的研究版本。历史编号仅用于对应原证明。共用依赖、短推论和补充核验不计为彼此独立的研究突破。

## 尚未解决

- 本系列尚未给出固定图真实阈值为 $\Theta(k^{13/11})$ 的证明，也未排除所有这类图。$2-1/\alpha$ 把 $1+p/q$ 变成 $1+p/(p+q)$，保持既约增量分子。
- 尚无适用于任意粘合或一般退化度二图的完备判据。特定底树的选根法则依赖明确的挂臂条件。
- 对数修正、删点和禁色存在不同的量词。受限配额或目标随色数增长的结论不能直接替代固定图的原始阈值。

本索引及所链各轮项目的数学论证、Lean 4 形式化与说明文稿均由 OpenAI Codex（GPT-6.3 Astra）在 QingCaiA 发起与高层治理下执行生成，发起人尚未对底层数学证明作个人独立核验。完整人机分工与交互审计见 [codex-math-research-audit](https://github.com/QingCaiA/codex-math-research-audit)。这里提供可复核的版本记录，未据此认定全球优先权、同行评审或期刊录用。原成果的许可、来源和复核范围见[引用说明](CITATION.md)。
