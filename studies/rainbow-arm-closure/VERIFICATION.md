# 编译、审计、重放和实验

## 复现

使用 Lean 4.19.0，编译器提交前缀 6caaee842e94，Python 3.12.14 和 Git。工具链见 [lean-toolchain](lean-toolchain)，九项外部包的地址与提交见 [lake-manifest.json](lake-manifest.json)。mathlib 版本为 c44e0c8ee63ca166450922a373c7409c5d26b00b。以下命令在本包根目录执行。若已有与清单匹配的预构建依赖，直接指定含九个包的目录。

~~~sh
python verify.py --packages /path/to/packages
python check_records.py
python examples.py
python examples.py --input example.json
~~~

没有缓存的独立检出可先按所列工具链安装依赖，运行 lake exe cache get，随后运行 python verify.py。开关 --record 只在全部检查成功后写入 verification/check.txt。check_records.py --extract 从该文件更新新增源码的声明摘录与行索引。离线核对既有记录不能替代重新运行 verify.py。

## 实际记录

1. [小规模测试](verification/probe.txt) 使用独立的 [非计算定义和定理](verification/probe/Rainbow.lean)、[公理检查](verification/probe/Audit.lean) 及同一 [Replay.lean](Replay.lean)。该测试仅检测工具行为。开发阶段另有隔离的对象目录，使用上游对象文件的只读副本加速试编。正式验收从空临时目录开始。
2. [verify.py](verify.py) 核查依赖的 HEAD 和已跟踪文件，限制一个 Lean 线程。模块搜索路径只含本次临时构建目录和这九个外部包的构建路径。使用 -j1 -DwarningAsError=true。正式进程通过 --await-final 先编译已固定的 173 项前置模块，检查它们及配置的摘要未变化，再编译另 4 个第 105 轮模块、15 个本轮模块和总入口。整个过程使用同一个原先为空的临时目录。普通复验无需等待选项。工具链和外部依赖使用已有匹配构建，没有从源码重造编译器和完整 mathlib。
3. [Audit.lean](Audit.lean) 打印原问题和新增定义，逐项打印 882 条公开具名定理、引理的类型与公理。还对所有模块的全部不同声明，包括自动生成的辅助项，收集传递公理并拒绝白名单外的任何项目。公理并集为 propext、Quot.sound、Classical.choice。库源码扫描拒绝证明占位、自设公理、未经核验的计算捷径等。单独审计脚本的元命令服务于检查，不作为库证明。
4. 独立进程先收集所有本库模块的声明。基础环境只装入外部依赖，检查不存在本库模块和待重放名称。拒绝不安全、部分及公理声明。对重复名称仅在同为定理且宇宙参数、类型、值和互递归名称表完全相同时合并。由同版 Lean 内核重放，逐项确认已存在。193 个模块，共 3,970 项记录，3,966 个不同声明，其中 3,218 个定理声明。相同的重复项为 Rainbow.links.eq_1、Rainbow.verts.eq_1、Rainbow.Cuts.spend.eq_1、Rainbow.Spectrum.Profile.Twin.eq_1。
5. [完整原始日志](verification/check.txt) 的 SHA-256 为 7fb026938c38097caee94a064ed2f2968f948b3edfffe7893cf12cef8cf84911。包含 199 个验收输入的 SHA-256。离线工具另查 184 份原样上游文件的 Git 对象与 SHA-256、全部打印名及 [107 个本轮具名结果](verification/statements.txt)。[索引](verification/declarations.tsv) 含文件、行号和命名空间。工具的检查结论限于给定形式陈述。

## 可重复的结构实验

[examples.py](examples.py) 从底边和各点的臂长列表展开普通无向图，找出枢纽，再用前驱、当前位置和分数做闭包。对每张图记录奇、偶两档通过两端检验的边。编号从零开始，先放全部底点，再按挂臂次序逐片新增两点。[输入示例](example.json) 中 direct 指全部底边，路径内点也要显式列出，arms 每行对应一个底点。自定义输入只输出两档的边，不从缺少见证反推阶。

[405 组有限图记录](verification/examples.json) 包括两端各一份链、移位添加单臂、同环挂臂与补弦。theorem_index 取自定理，对非线性档检查上界证书与预期相符，补弦的线性判定由 closedCycle 证明。固定测试可用 examples.py --record 重新生成。它们没有估算有限 $k$ 的最小起点，不是 Lean 内核的证明输入。
