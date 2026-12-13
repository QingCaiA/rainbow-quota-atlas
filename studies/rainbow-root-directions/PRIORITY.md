# 来源、相邻结果与优先权边界

核对日期为 2026 年 12 月 13 日。检索分成三类问题。第一类是逐色配额的原始最小起点，第二类是同一配额中的根选择与路径连接，第三类是实现之后的点色删除与分量数。下列日期指可核实的公开版本日期或期刊年份。没有为本轮具体递归图和混合预算变体找到单独的早期问题编号。

## 公开问题与相关论文

* Gyárfás、Pálvölgyi、Patkós、Wales 于 2019-03-11 公开 [Distribution of colors in Gallai colorings](https://arxiv.org/abs/1903.04380)，研究给定各色边数时能否避开彩虹三角形。Feffer、Fu、Yan 于 2019-10-30 公开 [Remarks on the distribution of colors in Gallai colorings](https://arxiv.org/abs/1910.13623)，改进上下界。将小色类作为障碍有明确先例。
* Yan 于 2023-03-19 上传的[单作者稿](https://arxiv.org/abs/2303.10748)已在 2023-09-12 撤回。另有 [Warwick 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf)。撤稿和讲义不单独作为一般问题的优先权依据。
* Wu、Yan 于 2023-09-11 公开 [Distribution of colours in rainbow H-free colourings](https://arxiv.org/abs/2309.05606)，直接核对 [v1 第 1–2 页](https://arxiv.org/pdf/2309.05606v1#page=2)。定义 1.3 固定图和色数，对从起点开始的所有宿主和每一个总量正确的有序非负整数向量分别要求存在一个规避实现。未要求诱导，目标所有边全局异色。问题 1.5 问存在性和量级。引理 1.4 给子图单调性。定理 1.2 给三角形的对数修正。定理 1.7、1.8、1.9 分别处理森林、退化度至少三及退化度二的一般界。母题有明确先例，本轮加预算的阈值属于派生问题。
* Montgomery、Pokrovskiy、Sudakov 的 [Embedding rainbow trees with applications to graph labelling and decomposition](https://ems.press/journals/jems/articles/17009)，JEMS 2020，假定宿主局部每色重数受控，研究近最优规模的树嵌入。这里不假定每行均有局部上界，先构造总配额，再处理其任意实现。目标还带三角形。
* Wu、Zhang、Li、Xiao 于 2022-01-10 公开 [Anti-Ramsey numbers for vertex-disjoint triangles](https://arxiv.org/abs/2201.03424)。其极值参数是可用的不同颜色总数。Chen、Li 于 2026-12-01 公开 [Vertex-disjoint rainbow odd cycles of prescribed lengths](https://arxiv.org/abs/2612.12595)，区分各分量分别异色和整组全局异色，假设最小色度。二者都提示应核对分量间撞色，条件不能直接代入本题。

## 同系列最接近的固定成果

[上游核对表](verification/upstream.tsv) 记录 14 个固定版本的完整 Git 提交与树号、重算的输入摘要数和原重放记录。通过 GitHub 官方公开接口按哈希核对了提交和树号。表内其他轮的重放数字属于原项目。另读的第 49 轮只作方法比较。

| 项目 | 已有内容 | 本轮区别 |
|---|---|---|
| [49　分量转移](https://github.com/QingCaiA/rainbow-union-transfer/tree/ee0198f28d267d4bea0c6c1b47c874f969a0beb7) | 固定类图的共同坏配额和删点、删色处理 | 共同配额及避损的思路已有先例 |
| [83　删除预算](https://github.com/QingCaiA/rainbow-deletion-budgets/tree/b486c076d764ee1b247e1371da622056bca16b5c) | RobustOrder 对其他目标容许多种同时损失。Colour.cycle_reserve_iff 对事先给定禁色集按质量给出无彩虹环实现。Limits 有增长分量数的双参数转折 | 本文在给定实现里选至多 $f$ 色，并取所有后续阶数的最小起点，兼有 $m$ 和 $t$。预给禁集与事后选取有量词区别 |
| [91　递归](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6)、[92　成对阶](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a) | 一般上界、成对的松链阶和无穷谱。Law92.paired_order 只要求固定 $r\ge2$ | 本文不重新主张谱的存在性。单点种子 $A_r$ 的普通阶已经确定 |
| [94　奇偶删点](https://github.com/QingCaiA/rainbow-chain-powers/tree/d378cb33c6f7399b12588b2a2a6b40470295a789)、[103　删点反演](https://github.com/QingCaiA/rainbow-deletion-inversion/tree/cd3d1197bad95beb6f2733912936491b671ff49d) | 特定窗口的逐阶删点代价和松链的正预算最小起点 | 对只剩偶链的特例，本轮的点预算项已有先例。两项取较小尺度的反演也有先例 |
| [96　整数分母谱](https://github.com/QingCaiA/rainbow-quota-spectrum/tree/084253e8b56743a79bafb16fb6e4661e3f1553e7)、[100　带根替换](https://github.com/QingCaiA/rainbow-rooted-substitution/tree/ef21fa4acf104af2971e6cb53047b683b9976345) | 有桥森林和全部整数分母 $d\ge4$。Frame 要求指定点集由分量组成且每个指定点有正臂对，另有支撑与锚点条件 | 本文每个亲子中点都不挂臂，允许任意多分支和严格降深递归。分母取值本身未增加 |
| [98　共心臂](https://github.com/QingCaiA/rainbow-triangle-spiders/tree/678653d24612ed3ae6846d688324ea251b1e14f8)、[102　仙人掌](https://github.com/QingCaiA/rainbow-triangle-cacti/tree/64713c7310af5c224dc0f004bb38c34ccc3f6161) | 共心多臂、分挂和同挂的反例 | 不把双臂数量当成一般根的充分统计量。本轮还要求能继续到下一层 |
| [99　峰值](https://github.com/QingCaiA/rainbow-peak-law/tree/facb23e99710fc2aec32c8742d71292f1a81d137) | 质量集中的受限输入和临界单色上界 | 本轮对所有合法配额。混合预算作用在选定实现上。峰值及颜色合并技术保留原归属 |
| [105　挂臂底树](https://github.com/QingCaiA/rainbow-rooted-forests/tree/5b49129f5ec26d570023dbf14532559660ad52d3) | Rectangle105.crossing 无公共禁色时得到两个深点和一个浅点的异色转折。Grow105.extend 的尾部从指定浅层延伸 | 本文新增两种质量上限下容许非空公共禁色的转折，三个根选定后还能分别接带分支的降深树。无禁色的转折本身不算新增 |
| [106　长路](https://github.com/QingCaiA/rainbow-mixed-bridges/tree/6b377d902145ffa98484a7a21f4ac5b4c17529c8) | 长至少五的私有路径，森林条件下至少三。Residual106 与 Transport106 已把剩余色组质量和强根的度数联系起来 | 本文限定亲子相差至少一层，路径恰长二，下一根可后选。没有给两个预指定的同层根提供任意两步连接。按损失质量删点的方法有明确先例 |
| [107　根与打包](https://github.com/QingCaiA/rainbow-root-packing/tree/566d6d830c4a95ada55a07c448e81c5221b05529) | 共同禁集下逐层独立臂、双臂与桥接双中心的打包、嵌套删点及按目标调色，$m$ 增长时的普通阈值和对数例子 | 最接近的上下界与主要代码来源。对既有单种子和桥接核心，删一色的现象可由覆盖和打包界推出。新增部分在降深递归后保留相同数量级，并把混合损失放进同一段一致区间 |
| [109　仙人掌端点](https://github.com/QingCaiA/rainbow-cactus-ports/tree/5f1b7befd8760656eb33ff6870fff1766d54c076) | Response109.equivalence 对私有环背景保持最高阶判别，在 Covered 范围保持完整阶。三角形数截到二 | 本文的松链臂有多个割点，不将其当作单个私有环。这里不扩大该等价关系的适用域 |

## 逐项判断与检索局限

1. **最值得复用的是根资格归纳。** 小色组失败点的逐行上界、用两轮低色度删除控制异常点数、两界乘起来吸收第一组损失，合起来证明递归根仍在原数量级。有限计数的各个基本操作都有常见先例。最接近的方法比较为 106 的按组压力和 107 的非递归根。
2. **转折与反例。** 对称色矩阵上的两项质量条件足以得到可避色转折。显式染色只说明删去内方块和指定外侧的限制。未推出该反例来自强制递归根的配额。共同邻点的稠密性论证属于初等计数。
3. **删点与删色。** 份数加预算、从覆盖中取子集和两边取整都可由已有想法预见。新增的目标范围、两个方向的递归延伸及统一量词是评价重点。对数和双对数是代入预算的推论，固定图普通阈值没有得到新慢变修正。
4. **形式化。** 复用部分逐字节列于 [inherited.sha256](verification/inherited.sha256)。新文件名带 110，部分实现改写旧网格、整数取整和实数估计。未确认同一定理的全球首次证明或首次 Lean 形式化。

检索覆盖论文标题、作者、arXiv 版本、普通网页及 GitHub 索引。组合使用 colour/color distribution sequence、prescribed colour class sizes、rainbow H-free、Gallai realization、globally rainbow packing、rainbow tree embedding、two-edge paths、deletion、anti-Ramsey disjoint copies 及项目名。OpenAlex 的 [W4386655748](https://openalex.org/W4386655748) 当次返回 10 条参考文献计数、0 条被引计数。Semantic Scholar 有请求遇到 HTTP 429，Crossref 的标题近似查询未返回可匹配的一般题期刊版本。网页工具无法直接打开部分固定 GitHub 树，改用 GitHub 官方提交接口和本地固定文件。搜索引擎、引用索引和公开代码的覆盖均有限，尤其无法据此断言无引用、无其他证明或无更强结果。没有外部同行评审。
