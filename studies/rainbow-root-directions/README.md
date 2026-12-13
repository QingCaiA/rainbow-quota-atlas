# 两步连接的带根树与彩虹配额的删色转折

[中文证明](PAPER.md) · [定理对应表](CLAIMS.md) · [查新报告](PRIORITY.md) · [Lean 主声明](verification/statements.txt) · [原始核验日志](verification/check.txt) · [核验说明](VERIFICATION.md)

**允许删掉一个颜色就能改变某些固定图的临界指数。** 下面的双深根型目标，不删色时的逐色配额起点为 $k^{1+1/(2r+1)}$ 阶。若先精确实现，再允许忽略一个自选颜色的全部边，起点降至 $k^{1+1/(2r+2)}$ 阶。两者严格不同，见 [jump](Rainbow/Scales110.lean#L67)。

## 图怎样构造

一个深度为 $d$ 的中心有两条私有的 $d$ 片三角形松链臂。按一棵有限有根树放置中心。每条亲子边插入一个私有中间点，子深度为正且比父深度小。一个根允许带任意多个分支。主根深度 $r\ge2$。

* 单树型取一棵这样的树。
* 双深根型取三棵树，根深度依次为 $r,r,j$，其中 $1\le j<r$。在第一根与第二根之间、第一根与第三根之间各加一条直边。

先固定整个目标 $H$。完全图上指定有序的逐色边数，必须精确实现。每个目标是非诱导副本，各个分量内外的全部目标边全局异色。

## 一条公式同时处理三种参数

要避免 $m$ 份点不交且联合异色的 $H$，先选实现，之后允许删去 $t$ 点、忽略 $f$ 色。设 $s=m+f$。双深根型且 $s\ge2$ 时取 $a=2r+2$，其余取 $a=2r+1$。最小起点从该处起要覆盖所有阶数、每份配额。对充分大 $k$，在 $1\le m,\ \max(t+1,s)\le k/U_H$ 内一致有

$$
 G_H(m,k;t,f)=\Theta_H\!\left(k\min\{(k/(t+1))^{1/r},(k/s)^{1/a}\}\right).
$$

[critical](Rainbow/Critical110.lean#L101) 给整数窗口和显式常数，[envelope](Rainbow/Scales110.lean#L24) 给等价幂界。$G_H(m,k;0,0)=g(mH,k)$，见 [zero](Rainbow/Critical110.lean#L18)。设 $m=1,t=0$，令 $f+1$ 为 $\lfloor\ln k\rfloor$ 或 $\lfloor\ln\ln k\rfloor$，分别得到对数与双对数修正，见 [Slow110](Rainbow/Slow110.lean)。这两项来自预算变化。

## 关键的根信息

在 $n$ 与 $kx$ 可比的指定窗口，一份配额对每个实现、所有深度、允许范围内任意公共禁集，都提供 $k/x^d$ 阶的递归根。选根后还能避开新的短名单，经两条异色边到下一层，继续同样的选择。[debit](Rainbow/Directions110.lean#L55) 用小色组上的度数控制失败点的损失，[levels](Rainbow/Levels110.lean#L54) 将这种能力传过所有层。[frontier](Rainbow/Turn110.lean#L17) 说明何时能从一根选出两条避色直边。[boundary](Rainbow/Boundary110.lean#L13) 说明单有矩形容量不够。

本研究沿用 [Wu 与 Yan 的定义 1.3、问题 1.5](https://arxiv.org/pdf/2309.05606v1#page=2)。普通固定图的增长指数在这一族仍为单位分数增量。[excluded](Rainbow/Spectrum110.lean#L48) 在这一范围排除 $13/11$。没有解决一般同深两步连接、任意纯浅端点选择、全体退化度二图的分类或固定图原阈值的新慢变因子。

## 复验

使用 Lean 4.19.0 和清单固定的九个包。已具备对应包及其编译产物时，在本目录运行

~~~sh
python verify.py --packages PATH --record
python check_records.py
python experiments.py
~~~

PATH 是九个包的共同父目录。脚本使用单线程和临时空目录，重放全部项目声明。没有上传要求。版本、复验范围与小规模测试见 [VERIFICATION.md](VERIFICATION.md)。

QingCaiA，2026 年 12 月 13 日。OpenAI Codex 参与研究、证明、形式化、核验和写作。新代码 [MIT](LICENSE)，论文与说明 [CC BY 4.0](NOTICE.md)。未经过独立同行评审，未确认全球优先权。
