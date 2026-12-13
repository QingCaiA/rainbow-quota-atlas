# 逐项查新和归属

查核日期为 2026 年 12 月 13 日。先核对问题来源和既有结论，再按证明实际使用的假设、输出图及关键方法检索。查核中能确定的范围如下。

## 公开时间与原问题

1. [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 于 2019-03-11 提交三角形对应的 Gallai 染色配额问题。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 于 2019-10-30 提交改进。[Yan 的单作者稿](https://arxiv.org/abs/2303.10748) 于 2023-03-19 提交，2023-09-12 撤回并入合著稿。
2. [Yan 的 Warwick 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf) 署期 2023-05-19，已介绍一般图方向及退化度二的上下界。署期不能确定首次上线日。[Wu 与 Yan 合著稿](https://arxiv.org/abs/2309.05606) 的可核实首次提交时间是 2023-09-11。作者的[公开论文目录](https://warwick.ac.uk/fac/sci/maths/people/staff/wu/)也列有该稿。
3. 对照[原稿第 2 页](https://arxiv.org/pdf/2309.05606v1#page=2)，定义 1.3 是所有足够大阶数、所有总数正确的非负配额都存在逐色精确的规避实现。引理 1.4 已有子图单调性。问题 1.5 询问有限性和阶。定理 1.7 至 1.9 给出森林、高退化度及退化度二图的一般结果。未在此文看到单列的增量分子问题、两份偏心松链的运算或本次双向游走检验。这些是对母题的后续细分。没有据此确定任何细分问题的最早提出日期。

## 对照至固定版本

同系列固定版本按本机 Git 对象和源码、声明或核验记录核对。第 92 轮还核对了公开 HEAD，第 96 轮另核对了 GitHub 官方提交接口。第 92、96、100、102、105、106、107 轮共核对 1,001 个已记录的输入摘要。此次从源码重建的是本包实际导入闭包。相同源文件的多次重放不计作不同的数学证明。

| 本次项目 | 最接近先例 | 差异与边界 |
|---|---|---|
| 双向路径条件及两档上界 | [91 轮](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6)、[92 轮](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a) 的 Live、Peels、HubCore 和奇档实现。[96 轮](https://github.com/QingCaiA/rainbow-quota-spectrum/tree/084253e8b56743a79bafb16fb6e4661e3f1553e7) 的方块实现与 Deep。[100 轮](https://github.com/QingCaiA/rainbow-rooted-substitution/tree/ef21fa4acf104af2971e6cb53047b683b9976345) 的 OrderedSquare、level 和 ripple | 沿一个不立即折返的方向，把传递先后和跨层计分分开。奇档也使用高位置的顺序。可先走普通边再使用单个三角形方向。原来的双长臂、最高点法、分层配额支付和单链上界均已存在。未主张新条件严格涵盖一切旧检验。 |
| 有限扫描 | 92 轮的边删叶及 100 轮的闭包递归。非折返游走本身早已常见，参见 [Non-backtracking cycles, 2019](https://doi.org/10.1007/s41109-019-0147-y) | 真正使用的是有向前驱、允许零分的普通边和三角形边的计分。有限表稳定及归纳是标准方法。本包证明其与本次 Guard 定义等价。 |
| 夹逼、非单位分子的必要条件 | Wu–Yan 引理 1.4，100 轮的 Exact.unique、excluded 与 [106 轮](https://github.com/QingCaiA/rainbow-mixed-bridges/tree/6b377d902145ffa98484a7a21f4ac5b4c17529c8) 的 Units.numerator、oddVector、fiveVector | 把任意目标的上界检验与可包含它的挂臂网络下界分离，在相邻整数分母处给出不同方向的排除。推理中的单调性、互素约分和实幂比较均为已有或初等输入。没有得到一个非单位分子。 |
| 任意支撑子森林、连通点集内的满臂集中、长路网络 | 100 轮的 Frame、blockade，[105 轮](https://github.com/QingCaiA/rainbow-rooted-forests/tree/5b49129f5ec26d570023dbf14532559660ad52d3) 的 separated，106 轮的 evenLong、trichotomy | 原有 evenLong 在有 Conflict 时已经很强。这里直接允许叶点各一条满臂加一条任意正长臂。两不相邻满臂所在的连通集合可先剪去其他叶点。借用 106 轮同层连接下界，裸路长度限制保持原样。 |
| 单臂串、同位满臂对的反例 | 105 轮的 Eligible、Handle、plug、prediction、anyRadius | 旧 plug 每次添一对，Eligible 排除了无远端满臂对但有远端满臂的情形。这里按每一条臂更新，还允许初态只有两个分处不同位置的满臂。先前的近远分离、单入口矩形、布尔更新的形式并非首次出现。 |
| 单份偏心链两端相接的两个公式 | 92 轮的 paired_order、100 轮的 Ports100、successor 及 [98 轮](https://github.com/QingCaiA/rainbow-triangle-spiders/tree/678653d24612ed3ae6846d688324ea251b1e14f8) 的共中心松链 | 100 轮路径例在两端各用两份相同带根输入。这里各端只有一份，允许全图没有任何满臂对。公式是这一图族精确阶的代数重述。一般图指数变换、自映射闭包或新分母存在性均不由此推出。 |
| 底环及加弦 | 106 轮同环案例，[102 轮](https://github.com/QingCaiA/rainbow-triangle-cacti/tree/64713c7310af5c224dc0f004bb38c34ccc3f6161) 的局部三角形重数 | 已知双满臂同环和环核线性上界。改用每处仅一条满臂检验奇偶切换。补弦的线性部分是既有环核方法的应用。 |
| 其他路线 | [94 轮](https://github.com/QingCaiA/rainbow-chain-powers/tree/d378cb33c6f7399b12588b2a2a6b40470295a789)、[99 轮](https://github.com/QingCaiA/rainbow-peak-law/tree/facb23e99710fc2aec32c8742d71292f1a81d137)、[103 轮](https://github.com/QingCaiA/rainbow-deletion-inversion/tree/cd3d1197bad95beb6f2733912936491b671ff49d)、[107 轮](https://github.com/QingCaiA/rainbow-root-packing/tree/566d6d830c4a95ada55a07c448e81c5221b05529) | 这些结果分别涉及删点、集中度、预算起点和联合打包。这里的图、操作次数均固定，不把预算或分量数随 $k$ 增长产生的指数计为原问题的增长阶。 |
| 同期独立模块 | [109 轮 rainbow-cactus-ports](https://github.com/QingCaiA/rainbow-cactus-ports/tree/5f1b7befd8760656eb33ff6870fff1766d54c076)，Rule109.classify 和 substitute，核验日志 139 模块。 | 该结果的前提是森林挂私有环的 Model，与逐点挂具有内部割点的长松链不同，明确使用了 Covered。这里没有导入其证明，也没有把本地提交当作公开时间的证据。 |

## 外部近邻及检索范围

[Böttcher、Kohayakawa、Procacci，2010-07-21](https://arxiv.org/abs/1007.3767) 考虑局部或全局色重受限下的嵌入。[Montgomery、Pokrovskiy、Sudakov，2018](https://arxiv.org/abs/1803.03316) 考虑局部有界染色下的大彩虹树。这些结果有助于辨认嵌入技术的来源。要用于这里还需逐色恰好配额的规避构造或能迫使全部实现含目标的合法向量，不能把某个局部受限假设直接施加到原问题。

核查过预印本原文、作者讲义、作者网页、论文检索和不同措辞的全文索引。关键词含 distribution of colours in rainbow H-free colourings、2309.05606、Gallai colour distribution sequence、prescribed color class sizes、rainbow subgraphs、loose chains of triangles、weighted diameter、non-backtracking walks、cactus、bridges、degeneracy、彩虹子图和颜色分布序列。另查相邻的反拉姆齐数、Gallai–Ramsey 数及彩虹嵌入。所查材料中没找到同时满足原配额量词又直接覆盖上述一般判据或偏心链单份接合的外部定理。

* [OpenAlex 原条目](https://api.openalex.org/works/W4386655748) 及[前向引文查询](https://api.openalex.org/works?filter=cites:W4386655748) 当次均为零。Semantic Scholar 对 arXiv:2309.05606 返回 429。原稿引文、合著版与单作者稿及标题变体另用题名搜索。这些结果不足以证明不存在引用或在先成果。
* GitHub 公开仓库搜索中，rainbow quota 加 Lean 语言筛选返回 25 项，精确短语 rainbow H-free 限 README 返回一项，均为同账号已有材料。仓库搜索不包含所有代码全文。公开网页的固定目录未能直接读取时，用只读 Git 查询和本机固定对象核对。未全面覆盖非公开代码、近期未索引成果、会议稿、学位论文或订阅数据库。
* **结论**　分开看数学结果、证明技术和形式化。现有证据支持把本次方向引理、相应分类和验证程序作为同一专题的增量。不能确认数学首证、方法优先权或首次形式化，未做外部同行评审。
