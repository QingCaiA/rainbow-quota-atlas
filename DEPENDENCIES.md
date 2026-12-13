# 核心证明如何衔接

[专题导读：根的位置、打包与删除](studies/README.md) · [混合删除的指数跳变](studies/rainbow-root-directions/PAPER.md) · [单臂接合与分子障碍](studies/rainbow-arm-closure/PAPER.md)

[总览](README.md) · [主定理](THEOREMS.md) · [版本与 DOI](ARCHIVE.md)

下图标出阅读主线。边上的文字区分方法来源、上界、推论和相互对照。每个结果是否能独立推出另一个结果，须回到对应声明及假设检查。

~~~mermaid
flowchart TD
    P["四片松链 · 78"] -->|扩展层数| Q["五片与六片 · 86"]
    Q -->|递归上界| U["任意深度上界 · 91"]
    U -->|上界与强迫下界相配| S["成对增长律与无穷谱 · 92"]
    S -->|结合底图| H["所有整数分母 d ≥ 4 · 96"]
    S -->|不等臂| T["共心分支 · 98"]
    H -->|特定森林的替换| R["根位置与桥 · 100"]
    T -->|更强的同参反例| B["局部重数 · 102"]
    R -->|成对接臂| F["根等价与有限半径 · 105"]
    S -.->|对照零预算| D["奇偶链删点代价 · 94"]
    D -->|正预算反演| A["三片保阶检验 · 103"]
    C["配额集中度 · 99"] -->|带参数的估计| A
~~~

## 三处核查要点

1. **无穷性依赖真实起点。** [递归上界](https://github.com/QingCaiA/rainbow-chain-recursion/blob/8c1704040448424f5b90110119cc6fc97934f4d6/PAPER.md)与[强迫及最小性](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/PAPER.md)分别回答不同方向。比较两种染色构造所用的顶点数无法代替阈值比值的极限。
2. **带根替换有限制。** [底图判据](https://github.com/QingCaiA/rainbow-quota-spectrum/blob/084253e8b56743a79bafb16fb6e4661e3f1553e7/PAPER.md)和[森林的指定分量条件](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/PAPER.md)存在交集。后者要求各指定点有两条正长臂，不能直接覆盖前者所有叶点。[接臂分类](https://github.com/QingCaiA/rainbow-rooted-forests/blob/5b49129f5ec26d570023dbf14532559660ad52d3/PAPER.md)还固定了底树和允许的操作。
3. **稳定性需要量词。** [同阶松链](https://github.com/QingCaiA/rainbow-chain-powers/blob/d378cb33c6f7399b12588b2a2a6b40470295a789/PAPER.md)的删点成本可分离。[正预算](https://github.com/QingCaiA/rainbow-deletion-inversion/blob/cd3d1197bad95beb6f2733912936491b671ff49d/PAPER.md)的某段起点同阶也可能掩盖不同的原始幂次。删点之前已选好精确实现。

## 可重复检查的文件复用

下表对两个固定版本中路径相同的 `Rainbow/**/*.lean` 文件逐份比较原始字节的 SHA-256。文件重合能识别复用的代码，不能单独证明某条定理在逻辑上必需。以主声明和导入关系确定实际依赖。

| 较早版本 | 较晚版本 | 同路径文件数 | 其中逐字节相同 |
|---|---|---:|---:|
| [78](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c) | [86](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be) | 95 | 95 |
| [86](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be) | [91](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6) | 120 | 120 |
| [91](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6) | [92](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a) | 98 | 97 |
| [92](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a) | [96](https://github.com/QingCaiA/rainbow-quota-spectrum/tree/084253e8b56743a79bafb16fb6e4661e3f1553e7) | 128 | 128 |
| [92](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a) | [98](https://github.com/QingCaiA/rainbow-triangle-spiders/tree/678653d24612ed3ae6846d688324ea251b1e14f8) | 129 | 129 |
| [96](https://github.com/QingCaiA/rainbow-quota-spectrum/tree/084253e8b56743a79bafb16fb6e4661e3f1553e7) | [100](https://github.com/QingCaiA/rainbow-rooted-substitution/tree/ef21fa4acf104af2971e6cb53047b683b9976345) | 139 | 139 |
| [98](https://github.com/QingCaiA/rainbow-triangle-spiders/tree/678653d24612ed3ae6846d688324ea251b1e14f8) | [102](https://github.com/QingCaiA/rainbow-triangle-cacti/tree/64713c7310af5c224dc0f004bb38c34ccc3f6161) | 142 | 142 |
| [100](https://github.com/QingCaiA/rainbow-rooted-substitution/tree/ef21fa4acf104af2971e6cb53047b683b9976345) | [105](https://github.com/QingCaiA/rainbow-rooted-forests/tree/5b49129f5ec26d570023dbf14532559660ad52d3) | 148 | 148 |
| [94](https://github.com/QingCaiA/rainbow-chain-powers/tree/d378cb33c6f7399b12588b2a2a6b40470295a789) | [103](https://github.com/QingCaiA/rainbow-deletion-inversion/tree/cd3d1197bad95beb6f2733912936491b671ff49d) | 5 | 0 |
| [99](https://github.com/QingCaiA/rainbow-peak-law/tree/facb23e99710fc2aec32c8742d71292f1a81d137) | [103](https://github.com/QingCaiA/rainbow-deletion-inversion/tree/cd3d1197bad95beb6f2733912936491b671ff49d) | 29 | 27 |
| [100](https://github.com/QingCaiA/rainbow-rooted-substitution/tree/ef21fa4acf104af2971e6cb53047b683b9976345) | [106](https://github.com/QingCaiA/rainbow-mixed-bridges/tree/6b377d902145ffa98484a7a21f4ac5b4c17529c8) | 151 | 151 |
| [103](https://github.com/QingCaiA/rainbow-deletion-inversion/tree/cd3d1197bad95beb6f2733912936491b671ff49d) | [107](https://github.com/QingCaiA/rainbow-root-packing/tree/566d6d830c4a95ada55a07c448e81c5221b05529) | 15 | 15 |
| [77](https://github.com/QingCaiA/rainbow-forest-bouquets/tree/67d3158b77b7236a5d989c8b11f91f9ab91c8431) | [109](https://github.com/QingCaiA/rainbow-cactus-ports/tree/5f1b7befd8760656eb33ff6870fff1766d54c076) | 78 | 78 |
