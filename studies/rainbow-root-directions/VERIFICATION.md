# 如何核对本模块

## 结果

| 证据 | 结果 |
|---|---|
| [小规模日志](verification/smoke.txt) | 独立的非可计算最小值定义及取值定理，共 2 项声明，公理检查与重放均通过 |
| [全程日志](verification/check.txt) | 空目录编译 47 个模块，420 条具名定理与引理逐项打印，53 项核验输入记录 SHA-256 |
| [公理审计](Audit.lean) | 收集全部 2,104 项声明的传递公理。并集恰为 propext、Quot.sound、Classical.choice |
| [重放程序](Replay.lean) | 2,104 项不同声明，其中 1,685 项为定理声明。没有重复项。基环境只装外部模块，没有项目模块或同名项目声明 |
| [主声明](verification/statements.txt) | 从完整输出抽出定义与新增的 83 条具名定理及引理签名，[索引](verification/index.tsv) 给出文件和行号 |
| [上游](verification/upstream.tsv) | 14 个公开提交，核对本地 Git 树、跟踪文件状态、1,660 项原核验输入摘要和通过标志，并与官方 GitHub 提交接口的提交号、树号核对 |
| [计算诊断](verification/experiments.txt) | 三组有序质量算例与 [126 行尺度表](verification/scales.tsv)。不作为证明依据 |

核验以 Lean 4.19.0 的发行构建 6caaee842e94 为准。[lake-manifest.json](lake-manifest.json) 固定 mathlib 和八个传递包。外部包复用已编译的同版本依赖，核对版本与跟踪文件状态。没有从头重编外部九个包。旧项目的原重放次数不计入本模块。

## 程序做了哪些检查

[verify.py](verify.py) 以一个新建的临时目录作为全部项目产物的唯一来源，设置单线程和警告作错误。先重编 Joint 的 27 个模块，确认该部分输入摘要不变，继续在同一目录编译其余 20 个模块。本次运行在两段之间使用了开发等待参数，在继续前锁定完整输入。普通复验无需该参数。最后重新计算全部核验输入的摘要，不允许运行期间变更。所有源模块须从根模块可达。

审计脚本逐项打印声明和公理，另以全部项目常量为起点收集传递依赖。重放拒绝项目公理、unsafe 与 partial 声明，通过外部导入重新建立环境，调用 Lean 的内核重放并逐名检查所有声明存在。主声明采用非可计算数学定义。开发预检曾遇到自动生成的运行时辅助声明，最终对递归谓词显式使用 Nat.rec 与 Shape.rec，保留了原来的拒绝检查。最终日志只记录完整通过的源码版本。项目证明不调用数值诊断脚本。

## 独立复验

1. 检出本模块，安装匹配 [lean-toolchain](lean-toolchain) 的发行版。在新机器可用 `lake exe cache get` 准备外部包，或直接复用匹配清单的已有包目录。后者可以完全离线复核。
2. 在模块根目录执行 `python verify.py --packages PATH --record`。若包已在默认的 `.lake/packages`，省去 `--packages PATH`。脚本会核对九个 Git 工作区版本并拒绝跟踪文件修改。
3. 可用另一空目录复现小测试。在 `smoke` 子目录中执行相同命令，PATH 传绝对路径。根目录的 `verification/smoke.txt` 保留小测试原始输出。
4. 返回根目录执行 `python check_records.py`，重算核验与继承输入摘要并核对声明索引。此项仅检查记录的一致性。执行 `python experiments.py` 可重写诊断表，脚本只依赖 Python 标准库。

[experiments.py](experiments.py) 的尺度表对 $r=2,3,5$、两类图各取三个不同基数及七类参数。表中 $U$ 归一化为 1，枚举整数比较尺度。三类最有用的对照是零预算、加一个色预算、两项相等。未声称算例满足正式阈值常数。表中对数使用浮点近似，正文对数定理由 Lean 在实数域证明。
