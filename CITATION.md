# 复核和引用建议

[专题导读：根的位置、打包与删除](studies/README.md) · [混合删除的指数跳变](studies/rainbow-root-directions/PAPER.md) · [单臂接合与分子障碍](studies/rainbow-arm-closure/PAPER.md)

## 引用五项研究的专题包

> QingCaiA (2026). *Rainbow quota thresholds for rooted graphs: attachments, packings and deletion*. Version 1.0.0. Zenodo. [10.5281/zenodo.25149212](https://doi.org/10.5281/zenodo.25149212)

若引用某一项结果，请同时注明对应的项目名与 Lean 声明。第 106、107、109、110、111 项共用此归档。[跨版本 DOI](https://doi.org/10.5281/zenodo.25149211) 用于引用整个专题系列。

[总览](README.md) · [版本档案](ARCHIVE.md) · [机器可读清单](versions.csv)

## 引用一个结果

选用直接证明该结论的版本。复现时同时给出版本 DOI、Git 提交和主声明。跨版本 DOI 适合指向整个作品。若未列出 DOI，请引用完整提交链接。不要用目录更新时间代替论文、上传或优先权日期。

例如，引用三角形松链的成对增长阶可写为

> QingCaiA. 三角形松链的成对增长定律与无穷多种严格分离的增长阶. Zenodo. [10.5281/zenodo.25142833](https://doi.org/10.5281/zenodo.25142833). Lean 4, [paired_order](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/Rainbow/Law92.lean#L69) · [ba405479f99763a5127a010591df27fe6e59de1a](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a).

若讨论原始定义及问题背景，请另引 [Wu 与 Yan 的论文](https://arxiv.org/abs/2309.05606)。不同图族、额外预算与约束是各自作品里的具体研究问题。

## 核验一个结果

1. 从版本档案选取固定提交或对应版本 DOI，阅读论文和 CLAIMS.md 中对应的假设。留意固定图、色数趋向和允许额外边等量词。
2. 对照该版本的 lean-toolchain、依赖锁定文件和 README。使用其记录的构建和重放步骤。不同版本的程序入口可能不同。
3. 核对主声明、传递公理、编译范围、输入摘要和独立内核重放。审计某个例子的计算结果无法替代检查量化命题。
4. 查阅 PRIORITY.md 中的先例及检索限制。Lean 核验针对正式陈述的可推导性。语义对应、优先权和独立评审仍需分别判断。

## 署名与许可

本目录由 QingCaiA 借助 OpenAI Codex 整理。Codex 参与了所列研究的推导、代码、验证和文稿准备。具体贡献及第三方来源以各固定版本的说明为准。

本目录的原创文字、图表和编排采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。所链接项目的原创代码采用 MIT，原创论文及说明采用 CC BY 4.0，第三方内容保留其原许可。请核对各包内的 LICENSE、NOTICE 或相应许可说明。
