# 有明确范围的公共基础入口

`import S8S10.Foundation` 提供稳定规则、计数接口与已合并 COMM 局部结果的聚合入口。
它不引入新定义、公理或证明，也不替换 `S8S10.lean`。它的构建成功只说明所列模块及其
传递导入通过；**不表示全规格、默认库目标或所有研究命题已经验证**。

## 纳入范围与保留的前提

| 直接导入 | 提供的内容 | 不能据此推出的结论 |
| --- | --- | --- |
| `S8S10.Problem` | 原生规则、编译/读回及 `ReferenceAdequate`、`Implementation`、`Refinement` 等规格接口 | 定义一个义务并不等于给出了满足它的实现或证明 |
| `S8S10.PrefixCostCertificate` | 局部势能支付推出有限段、任意前缀、静默段及线性摊销结论 | 仍需提供 `Certificate`；涉及参考投影和终止成本的结果还保留 `Refinement` 等原假设 |
| `S8S10.CommInstalledPorts` | 从实际 `RefFire` 推导新分配行列、节点标签及内部连线 | 不单独断言源程序可达性或词法绑定含义 |
| `S8S10.CommCopiedBinding` | 源复制的标记/绑定保持，以及两次有衔接负行的 COMM 所产生的标签、绑定和连线 | 不证明这两次源复制构成全程序合法规约，也不证明任意接触都可由完整历史语义解码 |

四个导入是为了公开说明范围；部分依赖重叠是有意的。无需使用者从研究样例聚合入口中
间接获得这些接口。以本文记录的基线计算，仓库内显式导入图（不含 Foundation 自身）为 47 个仓库模块
及外部入口 `Std`，没有 `Lamping.*` 源模块。项目的 Lake 配置仍声明锁定的 `lamping` 包，因此首次
命令可能下载该包；“没有导入其证明模块”不等于“无需准备项目依赖”。

## 未纳入的现有工作

- `S8S10.Checks` 和默认 `S8S10` 库根的广泛研究/回归集合。
- `PortOriginFirst`、`OpenFrontPorts` 的具体首遇历史证书，以及
  `WindowMeetingExamples`、重复/分组规约等后续样例。
- 完整 `PortHistoryMeaning`、`PortHistoryNativeComm` 联合入口及 Lamping 对应、
  全路径/全调度、全局读回和源语义研究结论。

这些排除是依赖边界，不是对命题真假的判断，也不否认已单独验证的证书。
Foundation 不通过导入新的轻量 Core 来宣称旧聚合入口已通过。某个局部模块、生成器、
定向审计或这一新入口成功，均不能替代被排除入口的实际构建结果。

## Lean 4.24.0 冷构建

在一个**已经提交且包含本入口**的检出中执行以下命令。新克隆不复制原检出的 `.lake`，
因此不能意外借用旧项目/依赖产物；已安装的标准 Lean 工具链不属于需要清空的项目缓存。

以下两种方式二选一。每个完整命令块使用子 shell 的 `set -e`：克隆、切换目录、
无缓存检查或后续命令失败，都会立即停止该流程，不会继续在旧检出中构建。
若目标目录已存在且非空，请改用一个新的目标目录，并同步修改 `clone` 与 `cd` 的路径。

使用 Elan：

```sh
(
  set -e
  git clone --no-local . ../s8s10-foundation-cold
  cd ../s8s10-foundation-cold
  test ! -e .lake
  elan run leanprover/lean4:v4.24.0 lean --version
  python3 scripts/verify.py modules S8S10.Foundation --timeout 300

  # 原仓库默认清单，不用替代清单、不改变审计范围。
  python3 scripts/verify.py audit --timeout 300
)
```

不使用 Elan：将 `toolchain_bin` 改为已安装的 Lean 4.24.0 发布版 `bin` 绝对路径。
版本检查直接运行同一目录中的 `lean`，两个验证命令也显式使用该工具链。

```sh
(
  set -e
  toolchain_bin=/absolute/path/to/lean-4.24.0-linux/bin
  git clone --no-local . ../s8s10-foundation-cold
  cd ../s8s10-foundation-cold
  test ! -e .lake
  "$toolchain_bin/lean" --version
  python3 scripts/verify.py modules S8S10.Foundation --timeout 300 --toolchain-bin "$toolchain_bin"
  python3 scripts/verify.py audit --timeout 300 --toolchain-bin "$toolchain_bin"
)
```

脚本核对 `lean-toolchain`，实际模块构建使用 `lake --wfail build`，在
`.lake/verification/<运行标识>/` 留下命令、公理输出和 `result.json`。
`modules` 与 `audit` 成功时，`full_library_passed` 仍为 `false`。
默认审计只覆盖 `scripts/axioms.json` 中的声明；其成功不是对全部导入定理逐一完成了
额外公理策略检查。详见现有 [验证说明](scripts/verification.md)。

上述 300 秒是每条命令的可调整上限，包含首次依赖准备时间，不是完成保证。
`--threads 1` 是脚本默认值，只约束每个进程的 Lean 运行时线程数，不是 Lake 任务并发数
或 RSS 限制。不要在同一工作树并行运行验证。

如要验证原有库根，应另行运行：

```sh
python3 scripts/verify.py full --timeout 1800
```

该命令仍执行原配置目标，不会因为 Foundation 存在而缩小范围。未被库根导入的独立
文件还需分别使用 `modules` 检查。本次公共入口工作不把该命令列为已通过检查。

## 本次实测与证据边界

基线为 `b13406e1379e2c3ec4f2706e6fe1167b413b3424`（2026-12-04）。在新的独立检出中，
启动时 `.lake` 不存在，项目及依赖的 `.olean` 数量均为零；没有复制其他工作树的缓存。
使用 Lean 4.24.0 发布版，编译器提交 `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`。

| 检查 | 观察结果 |
| --- | --- |
| Foundation 冷构建 | 退出 0；脚本总体约 36.144 秒，实际 Lake 构建约 35.934 秒；48 个仓库模块（含入口）从源码构建 |
| 最大子进程 RSS | 692,804 KiB（Linux `RUSAGE_CHILDREN.ru_maxrss`） |
| 采样进程总 RSS | 峰值 828,088 KiB；每 0.05 秒采样，独立进程共享页可能重复计数，不能解释为精确物理占用 |
| 原默认公理审计 | 20 项全部通过；输出仅出现 `propext`、`Classical.choice`、`Quot.sound`，部分声明不依赖公理 |
| 全库标志 | 两次运行的 `full_library_passed` 均为 `false` |

外层测量设有 3,500,000 KiB 采样总 RSS 和 330 秒截止，均未触发。这不是 Lean 内存上限，
也不是今后所有机器上的完成保证。审计是在冷构建成功后复用该检出的产物运行，**不称为
第二次冷构建**。现有默认审计的三个模块都位于本入口闭包中；默认清单未被修改。

本地原始脚本证据目录分别为：

- `.lake/verification/20261204T141357Z-kme887mh/`：冷构建；
- `.lake/verification/20261204T141505Z-8l4viiun/`：原默认审计。

这些日志不作为源码提交的一部分；复跑上述命令会产生新的证据目录。
本次没有运行 `full`，没有重拆重型样例，也没有验证 Draft #7 的旧 `SocketCausality`
聚合入口。该草稿的 `CommCausalColumns` 和 `SocketCausalityCore` 不在此基线的入口中；
不能把其他 Core 的定向结果或这里的成功转述为它们的旧入口已经通过。
