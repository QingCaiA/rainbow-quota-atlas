# 来源、许可与署名

QingCaiA，2026 年 12 月 13 日。OpenAI Codex 参与选题分析、猜想、证明、Lean 形式化、实验、核验与写作。未经外部同行评审。

代码、核验工具及配置采用 [MIT 许可](LICENSE)。中文论文、预测、说明和索引采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)，再使用请注明 QingCaiA、本文题名、所用版本、许可和更改。没有随包分发编译器、外部软件包、构建缓存或外部文献全文。

## 代码谱系

* [rainbow-mixed-bridges，6b377d902145ffa98484a7a21f4ac5b4c17529c8](https://github.com/QingCaiA/rainbow-mixed-bridges/tree/6b377d902145ffa98484a7a21f4ac5b4c17529c8) 的 173 个 Rainbow 子模块与 7 份配置、重放工具及许可原样保留，逐文件 Git 对象和 SHA-256 在 [upstream.tsv](verification/upstream.tsv)。[该版本说明](https://github.com/QingCaiA/rainbow-mixed-bridges/blob/6b377d902145ffa98484a7a21f4ac5b4c17529c8/NOTICE.md) 追溯第 100、96、92 轮及 [rainbow-path-transfer，34757c4](https://github.com/QingCaiA/rainbow-path-transfer/tree/34757c4be5f19607a01bd9df0a77bd94a26bc66a) 的 MIT 来源。
* [rainbow-rooted-forests，5b49129f5ec26d570023dbf14532559660ad52d3](https://github.com/QingCaiA/rainbow-rooted-forests/tree/5b49129f5ec26d570023dbf14532559660ad52d3) 的 Rectangle105、Tree105、Start105、Grow105 原样保留，见 [stem.tsv](verification/stem.tsv)。两直接来源的 LICENSE 逐字节一致，作者同为 QingCaiA。
* 本轮新模块的文件名以 111 结尾。Layout111 和 Bounds111 复用 Upper92、Convex100 的实现与取整框架，Forcing111 和 Law111 重组 Law106、Odd106、Classification106，Handle111 分离 Grow105 的尾部下界，参照 Criterion105 的问题设置。Words111 参照 Glue105 的臂编号方法。Operator111 改写 Ports100 的链坐标，Examples111 改写 Ring106 的画路证书。工具 verify.py、Audit.lean、入口文件从第 106 轮调整。具体新增结果见 [声明表](CLAIMS.md)。模块和声明计数均不代表独立原创命题的数量。
* 预先记录的 [预测](PREDICTION.md) 在本包首个本地提交 0bde4fbf0a2d7fbd8bbccde3907efb73dc6779e7 中，时间仅由本机 Git 记录。未将同时期未验收项目编入证明依赖。

## 外部工具和锁定版本许可

| Dependency | License at the version used |
|---|---|
| Lean 4.19.0 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) |
| mathlib | [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache 2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache 2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache 2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache 2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache 2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache 2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache 2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
