# 可重跑的 Lean 验证

需要 POSIX 系统（Linux/macOS）、Python 3.9+、Git 和 `lean-toolchain` 指定的 Lean。以下命令可从任意目录调用
（脚本会切到自己的仓库）。默认通过 `elan run <lean-toolchain>` 固定工具链，不使用
环境中的任意 `lake`。没有 Elan 时，在命令末尾加
`--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`；脚本会核对 Lean 版本。
首次构建可能下载 `lake-manifest.json` 锁定的依赖。脚本不运行 `lake update`。

```sh
# 只验证指定模块及其依赖；成功不代表全库通过。
python3 scripts/verify.py modules S8S10.PrefixCostCertificate

# 先构建清单中的模块，再检查列出的声明的传递公理依赖。
python3 scripts/verify.py audit

# 显式构建 lakefile.toml 配置的 S8S10 库目标。
python3 scripts/verify.py full --timeout 1800
```

构建使用 `lake --wfail build`。`audit` 使用 `scripts/axioms.json` 中的完整声明名；
新增定理只需向此清单加入模块和声明，或通过 `--manifest path.json` 指定另一份清单。
默认清单始终取自仓库；显式传入的 `--manifest` 和 `--toolchain-bin` 相对路径均相对于
调用命令时的目录解析，随后才切到仓库。审计输出及 `result.json` 的 `manifest_path`
记录实际读取清单的绝对路径。
临时 Lean 文件保留在运行证据目录内。它打印实际公理列表，并调用
`Lean.collectAxioms` 拒绝 `sorryAx`；名称拼写错误也使 Lean 返回失败。
允许的其他公理没有被隐藏或自动认定为无风险，须按项目的证明约定查看日志。
审计只覆盖清单中的声明，不代表所有定理都已审计。

每次运行在 `.lake/verification/<UTC时间>-<唯一后缀>/` 保存：

- `result.json`：Git 基线、脏工作树状态、工具链、范围、命令、耗时和结果；
- `commands.log`：完整构建和公理输出；
- `Audit.lean`：审计范围下可复查的生成文件。

这里的“全库”指 `lake build S8S10` 的配置范围，即库根模块及其传递导入；
独立且未纳入该目标的源文件需另用 `modules` 检查。
只有 `full` 范围的完整构建正常返回，`full_library_passed` 才为 `true`。
`modules` 和 `audit` 即使成功也为 `false`。返回值为 0（成功）、1（失败）、
2（参数错误）、124（超时）或 130（中断）。可捕获的中断会停止 Lake 及其进程组，
保留已完成的缓存；原样重跑同一命令即可利用 Lake 的增量构建。每次写入新证据目录，
不会把旧结果当作此次通过。若进程遭 SIGKILL、系统 OOM 或断电，结果可能停留在
`running`，这表示未完成，不能当作通过。

低内存时先做模块验证和审计，再显式尝试全库；`--timeout` 是每条命令的秒数上限，
包含首次依赖下载时间。默认 `--threads 1` 设置 `LEAN_NUM_THREADS=1` 以减少每个
进程的运行时线程数。**这不是 Lake 构建任务并发数上限，也不是内存上限**；
Lean 4.24 的 `lake build` 没有 `-j` 选项。一个大模块仍可能耗尽内存。脚本不承诺
在低内存机器上完成全库，也不把部分缓存或指定模块的成功升级为全库通过。
不要在同一工作树并发运行多个验证命令；不同工作树使用自己的 `.lake`。
缓存应来自可信的工具链及工作树；如需冷构建，请使用新的独立工作树。

失败边界可用真实入口验证，例如：

```sh
python3 scripts/verify.py modules S8S10.DoesNotExist
python3 scripts/verify.py full --timeout 1
```

前者应非零退出且 `full_library_passed=false`。后者在首次全库构建超过一秒时返回
124；如果该工作树的全库已缓存完成，它也可能正常通过。要验证审计拒绝路径，可将
自定义清单的一项设为已有模块 `S8S10.PrefixCostCertificate` 和声明 `sorryAx`，
执行 `audit --manifest ...`；日志应打印并拒绝该公理。

从外部目录调用的路径回归（实际运行 Lean，复用正常构建缓存）：

```sh
python3 scripts/test_verify_paths.py --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin
```

此检查在临时外部目录创建同名 `scripts/axioms.json`，包含不存在的声明；验证默认
仓库清单仍通过、显式外部相对及绝对路径均失败、显式仓库绝对路径通过，并核对报告中
的清单路径和声明。省略 `--toolchain-bin` 时使用 Elan。
