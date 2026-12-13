# 定理与证明对照

所有 111 文件均在 Rainbow.ArmClosure 命名空间。行链接指本包源码，另有 [107 项逐声明定位](verification/declarations.tsv)、[原始类型和传递公理摘录](verification/statements.txt) 及 [全量原始记录](verification/check.txt)。其中既有一般结论，也有工具引理和例子。

| 中文证明 | 声明与源码 | 核验重点 |
|---|---|---|
| 原问题 | [Graph.Copy、Graph.Universal](Rainbow/Graph.lean#L16)，[Start、start、Start.eq](Rainbow/Law92.lean)，[Exact](Rainbow/Frame100.lean)，[HasPower](Rainbow/Exponent100.lean#L13) | 上界对每份合法配额及所有后继阶数。下界对选定配额的全部实现。Exact 和 HasPower 另证所有正色数的最小起点，排除 start 的无起点回退值。 |
| 定理 1 的检验 | [Ray、Guard、Obstruction](Rainbow/Rays111.lean#L15)，[finiteRay、exactScan](Rainbow/Scan111.lean#L68) | 前驱不同于后继。Guard 检查两个方向，计分边须属于三角形。有限稳定上界只针对给定分数的扫描。 |
| 定理 1 的推导 | [climbBound、forced、collision](Rainbow/Rays111.lean#L60)，[outer、visible](Rainbow/Layout111.lean#L13) | 假设副本后提取 Scene，位置相等只在有截点计数时排除。见证游走允许重叠。 |
| 定理 1 的真实起点 | [oddDeny、evenDeny](Rainbow/Layout111.lean#L70)，[ofDeny、oddUpper、evenUpper](Rainbow/Bounds111.lean#L14) | 奇档只锁三角形边，偶档能锁普通边。前者 $r\ge2$，后者 $r\ge1$。 |
| 定理 2 的下界 | [Inside.restrict、Forced.subgraph、Forced.lower、finish](Rainbow/Forcing111.lean#L16)，[Network、forceOdd、forceEven](Rainbow/Forcing111.lean#L64) | 向普通子图传递。网络允许长五路，完整森林时允许长三路。不给单个宿主阶的可行性加单调假设。 |
| 定理 2 的分子条件 | [Cut、Cover、interval、sandwich](Rainbow/Gap111.lean#L42)，[bracket、necessary](Rainbow/Gap111.lean#L77) | 任意对称无环邻接。若 $1<a\le b$ 互素，则两个相反方向的见证都必须缺失。只给必要性。 |
| 定理 3 | [alongArm、fromArm](Rainbow/Supports111.lean#L25)，[relay、carried、twoEdges](Rainbow/Supports111.lean#L62)，[backbone](Rainbow/Law111.lean#L20) | 普通支撑边上传递同一个分数。只需子森林，允许其他未配对或没有满臂的点。 |
| 定理 3 的结构推论 | [prune、hull、twoOfApart、apart、concentration](Rainbow/Hull111.lean#L11) | 保护两个满臂位置后剪去轻叶。结论仅对可由挂两条正臂的点连通的区域适用。 |
| 定理 4 | [jointGuard、adjacent、Trigger](Rainbow/Bounds111.lean#L54)，[oddLaw、evenLaw、loopLaw、classify、numerator](Rainbow/Law111.lean#L9) | 有单直边时无需满臂对。没有直边时保留 Trigger 前提。含环时 LinearAll 含正色数起点。 |
| 定理 5 | [Input、near、far、handleLaw](Rainbow/Handle111.lean#L56)，[tailLower](Rainbow/Handle111.lean#L42) | 0 处只有一条满臂也可，但全图至少两条。保留 [Handle](Rainbow/Tree105.lean#L16) 的单入口条件。 |
| 实际图操作 | [attachment、Input.addOne、farAdd](Rainbow/Words111.lean#L19)，[Apply、Apply.append、Apply.fold、wordLaw、wordBarrier](Rainbow/Words111.lean#L77) | 每步确实增加单臂，根合法，长度不超过固定 $r$。量化任意合法有限序列和最终图。 |
| 同一满臂对信息的反例 | [pairs、counter、test](Rainbow/Switch111.lean#L34) | 操作后臂数、长度函数、满臂对位置均相同。比较不同位置添加单臂后的最小阈值比。 |
| 两端各一份松链 | [path、singleMax、pathLaw、contrast](Rainbow/Path111.lean#L11)，[intersections、chainIn、armBack](Rainbow/Operator111.lean#L38) | 两份根链的顶点单射、根坐标和臂边的正反向对应。$t<r$ 时任何位置均无满臂对。 |
| 两个分母公式 | [chainRate、double、operation](Rainbow/Operator111.lean#L85) | 输入取根在编号 $4s$ 的 $T_{2s+1}$，$s\ge2$。只把指定图族的实际结果写作分式。 |
| 事前预测与有环样例 | [cycleLaw、closedCycle、predictions](Rainbow/Examples111.lean#L37) | 保留无挂臂长弧。前两项路径分别取 $(r,t)=(4,1),(3,1)$。记录见 [预测](PREDICTION.md)。 |

### 边界检查

* $r=2$ 时奇档方向所需分数为零，偶档仍要一分。$r=1$ 仅使用偶档及已有线性引理，未作奇档推广。
* [同层五步互连](Rainbow/Odd106.lean) 与 [整体森林内的三步选择](Rainbow/Law106.lean) 是不同的已有输入。任意指定深根的两个直达出口不在结论中。
* Cover 搜索的宿主挂臂图可以比目标大。exactScan 只计算 Guard。没有宣称由它判定所有 Cover 或给出所有图的充要分类。
