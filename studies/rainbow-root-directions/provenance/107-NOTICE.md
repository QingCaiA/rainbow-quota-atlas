# Attribution and licences

QingCaiA, *From extendible roots to globally rainbow packings*, 13 December 2026. OpenAI Codex contributed to the research, arguments, Lean implementation, verification, experiments, literature checks and writing. This is an unrefereed research release.

* Code, scripts and configuration are © 2026 QingCaiA under the [MIT licence](LICENSE). The original copyright and permission notice are retained.
* The paper and explanatory documents are © 2026 QingCaiA under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Please credit QingCaiA, link the [source](https://github.com/QingCaiA/rainbow-root-packing) and licence and indicate changes. The discussion builds on the sources below and adds new exposition of the common forbidden sets, multilevel estimates and packing laws.

## Direct sources

The following projects are by QingCaiA, with MIT code and CC BY 4.0 exposition. Their upstream notices give earlier sources and changes.

1. [Deletion inversion cd3d119](https://github.com/QingCaiA/rainbow-deletion-inversion/tree/cd3d1197bad95beb6f2733912936491b671ff49d) and [notice](https://github.com/QingCaiA/rainbow-deletion-inversion/blob/cd3d1197bad95beb6f2733912936491b671ff49d/NOTICE.md). Fifteen pinned Lean inputs through Clearing and DeepUpper, the licence, Lake files, Lean version, Replay and ancillary configuration are reused. The verification driver uses a different frozen prefix. Audit uses the current inventory. RootCriterion adapts parts of LongCore2, Scales and HierarchyAll. Grid adapts WindowLaw and the quota construction. Bands107 separates the reflection size from the central prepayment of Mirror and ExchangeBank. Design and Shields adapt the geometric construction and pruning arguments in DeepUpper and Clearing. LogCount uses a growth comparison as in ScaleLaw.
2. [Rooted substitution ef21fa4](https://github.com/QingCaiA/rainbow-rooted-substitution/tree/ef21fa4acf104af2971e6cb53047b683b9976345) and [notice](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/NOTICE.md). Bands107 and Shields adapt Capacity100 for nonzero central width, extraction of actual centres and common vertex cuts. The quota tail argument uses the idea of Supply100 with a varying scale and a merged blacklist.
3. Earlier inputs inherited through item 1 include [peak classes facb23e](https://github.com/QingCaiA/rainbow-peak-law/tree/facb23e99710fc2aec32c8742d71292f1a81d137), [vertex deletion d378cb3](https://github.com/QingCaiA/rainbow-chain-powers/tree/d378cb33c6f7399b12588b2a2a6b40470295a789) and [ranks ba40547](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a). Further comparisons and the original [Wu and Yan problem](https://arxiv.org/abs/2309.05606) are listed in [PRIORITY.md](PRIORITY.md).

## External dependencies

[Lean 4.19.0](https://github.com/leanprover/lean4/tree/v4.19.0) and the [nine Lake packages](lake-manifest.json) remain external. Lean, [mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), plausible, LeanSearchClient, importGraph, ProofWidgets4, aesop, Qq and batteries use Apache 2.0 project licences. [Lean CLI](https://github.com/leanprover/lean4-cli/tree/02dbd02bc00ec4916e99b04b2245b30200e200d0) is MIT, © 2021 mhuisi. Their original notices and licences remain in force. No external package trees or binaries are bundled.
