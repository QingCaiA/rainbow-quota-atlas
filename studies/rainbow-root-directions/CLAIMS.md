# 中文证明与 Lean 对应表

命名空间为 `Rainbow.Directions`，另列继承输入。不带 110 后缀的模块由第 107 轮固定版本直接导入。[完整新增定理行号](verification/index.tsv) · [定义和声明](verification/statements.txt) · [原始核验输出](verification/check.txt)

| 正文 | 形式化内容 | 源码定位 |
|---|---|---|
| §1 | 对称矩阵、成对计数、原松链、非诱导全局异色 | [Matches](Rainbow/LongCore0.lean#L824)、[Run](Rainbow/LongCore1.lean#L16)、[Twin](Rainbow/Pieces.lean#L11) |
| §1 | 递归树和复制。每次新中间点都在旧树之外。根深度与合法挂接 | [Shape、Legal、Tree](Rainbow/Trees110.lean#L10)、[Valid、Copy](Rainbow/Shapes110.lean#L9)、[Copies](Rainbow/Packing110.lean#L12) |
| §1 | 原始最小起点、混合操作次序和存在性、零预算一致性 | [Works](Rainbow/Law110.lean#L10)、[Possible](Rainbow/Erasure110.lean#L7)、[existsStart](Rainbow/Starts110.lean#L21)、[starts、zero](Rainbow/Critical110.lean#L14) |
| 定理 1 | 有界预算的共同质量与整数临界窗口 | [weight、defeats](Rainbow/Erasure110.lean#L63)、[splitScale](Rainbow/Critical110.lean#L31)、[affordable](Rainbow/Critical110.lean#L49)、[critical](Rainbow/Critical110.lean#L101)、[envelope](Rainbow/Scales110.lean#L24) |
| 推论 2 | 色预算与份数共用一个参数，单色跳变及阶不相容 | [coloursOnly](Rainbow/Scales110.lean#L44)、[fixedErasure、jump](Rainbow/Scales110.lean#L59) |
| 推论 3 | 普通起点对份数一致的整数幂界，最简分子与排除测试 | [powerLaw](Rainbow/Law110.lean#L104)、[Order、compareOrder](Rainbow/Spectrum110.lean#L7)、[fixed、numerator、excluded](Rainbow/Spectrum110.lean#L30) |
| 推论 3 | 实数自然对数、迭代对数与预算向下取整 | [slow、logs、iterated](Rainbow/Slow110.lean#L13) |
| 定理 4 | 共同禁集、临时名单和后继层递归根 | [Fresh](Rainbow/Mask.lean#L11)、[Hop、Tower、pool](Rainbow/Pruning110.lean#L10)、[Shared、shared](Rainbow/Universal110.lean#L50) |
| 定理 4 | 一份实现的嵌套点集，上界同时覆盖全部合法目标 | [shields](Rainbow/Scales110.lean#L78)、[nestedCuts](Rainbow/Shields.lean#L105) |
| §4.1 | 失败路径对小色组度数的限制 | [Reach、blocked](Rainbow/Directions110.lean#L12)、[debit](Rainbow/Directions110.lean#L55) |
| §4.2 | 截短、一步可达点数、两次筛选、合并色还原 | [peel、prune、unmerge](Rainbow/Pruning110.lean#L61) |
| §4.3 | 层间恒等式、按色组扣损和归纳 | [badCost、dropCost、down](Rainbow/Pressure110.lean#L45)、[expense、levels](Rainbow/Levels110.lean#L9) |
| §4.3 | 已有独立臂输入 | [oneRoot](Rainbow/RootCriterion.lean#L169)、[matched](Rainbow/LongCore2.lean#L451)、[rowBound](Rainbow/LongCore2.lean#L547) |
| §5 | 一份配额在各层的质量。临时名单长度独立于深度 | [supply](Rainbow/Finance110.lean#L12)、[fund](Rainbow/Finance110.lean#L88)、[board、Board.rates](Rainbow/Finance110.lean#L130) |
| §6 | 可重叠根集的有禁色转折、方块量级反例 | [frontier](Rainbow/Turn110.lean#L17)、[turnSupply](Rainbow/Universal110.lean#L21)、[boundary](Rainbow/Boundary110.lean#L13) |
| §7 | 树的嵌入、三根组装、多份联合打包 | [truncateTower、grow](Rainbow/Trees110.lean#L73)、[assemble](Rainbow/Shapes110.lean#L78)、[greedy、batch](Rainbow/Packing110.lean#L57) |
| §8 | 从每份目标抽出必经部分，色覆盖与删点覆盖 | [Copy.core](Rainbow/Shapes110.lean#L53)、[Copies.hit](Rainbow/Packing110.lean#L28)、[colours、vertices](Rainbow/Erasure110.lean#L20) |

## 读声明时的约定

* `p.double=false` 时目标只使用 `p.main`。另两棵树仍影响所选显式常数，可一律设为单层种子。`p.double=true` 时，主树与同伴根等深，第三根严格较浅。
* `Order g b a` 用正整数幂不等式表达 $g(k)=\Theta(k^{b/a})$，在本次应用中分母为正。`power p s` 表示增量的分母。`critical` 和 `envelope` 采用离散不等式，正文以等价的量级记号便于阅读。
* 递归副本是本包直接使用的固定图语义。`Tree.trunk`、`Tree.lift`、`Copy.core`、`Copy.lift` 分别核对保留的主双臂、扩大宿主和必经子结构。没有宣称对任意给定的抽象图求分解的算法。
* `boundary` 不带深浅资格。`frontier` 允许两个候选集重叠。`Hop` 中间点可以取自整个保留集。不能把三条性质互换。
