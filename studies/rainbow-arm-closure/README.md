# 彩虹图逐色配额阈值　双向游走与单臂运算

[中文证明](PAPER.md) · [声明对照](CLAIMS.md) · [查新](PRIORITY.md) · [完整核验](VERIFICATION.md) · [来源与许可](NOTICE.md)

**主要结论**　若一个固定图的真实阈值有纯幂阶 $k^{1+a/b}$，$1<a\le b$ 且互素，令 $d=\lfloor b/a\rfloor$。则该图既不能有分母 $d+1$ 的双向游走障碍，也不能嵌入本包分母 $d$ 的强迫网络。[necessary](Rainbow/Gap111.lean#L99) 证明这一必要条件。上界障碍有有限扫描，下界网络需要给出具体表示。由此尚不能决定非单位分子能否实现。

**一组固定的对照输入**　取三点路径，每点挂两个三角形，把 0 处两条臂都延长至 $r\ge2$ 片。再添一条 $r$ 片臂，加在 1 或 2 得到相同的臂长列表和相同的满臂对位置。前者阈值分母为 $2r+1$，后者为 $2r+2$，后者与前者之比趋于零。[counter](Rainbow/Switch111.lean#L49) 给出推广。该例区分只记录满臂对和记录远端单条满臂的两种规则。

| 要找的结果 | 入口 |
|---|---|
| 一般图上的有限检验、上下界相合 | [exactScan](Rainbow/Scan111.lean#L89)、[sandwich](Rainbow/Gap111.lean#L71) |
| 不相邻的两条满臂足以触发偶档的条件 | [apart、concentration](Rainbow/Hull111.lean#L65) |
| 允许有环的长路径网络及直边三分 | [classify](Rainbow/Law111.lean#L73) |
| 固定底树上任意有限次单臂添加 | [handleLaw](Rainbow/Handle111.lean#L96)、[wordLaw、wordBarrier](Rainbow/Words111.lean#L108) |
| 两份偏心松链经指定接合实现 $d\mapsto2d-1,2d$，奇数 $d\ge5$ | [operation](Rainbow/Operator111.lean#L109) |
| 内部事前检验 | [原记录](PREDICTION.md)、[predictions](Rainbow/Examples111.lean#L95) |
| 直接复核量词及公理 | [新增声明](verification/statements.txt)、[完整日志](verification/check.txt) |

这里分母 $d$ 表示 $1+1/d$ 次幂。各项范围见中文证明。固定图和操作串先于色数选定，起点约束其后的每个阶数和每份合法配额。分母变换只针对指定松链和根，图操作闭包另有明确的底树前提。没有把一般图的必要条件写成充要分类。
