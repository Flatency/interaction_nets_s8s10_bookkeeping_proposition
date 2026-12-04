# Binder 帧删除：范围与复跑

`S8S10.NativeBetaBinderDelete` 与 `S8S10.NativeBetaBinderDeleteExamples`
保持为独立模块，不修改 `S8S10.lean` 或 Foundation 入口。
它们实际导入 #11 的环境改名及编译见证模块；这不是独立复刻覆盖判据。

## 证明范围

`read_delete_checked` 从旧成功读取
`readAt g fuel (pre ++ removed :: tail) e = some t`，以及旧读取的
`unusedAt ... pre.length = true`，推出同 fuel、同图和同入口在
`pre ++ tail` 中读出 `t.rename (lower pre.length)`。
`lower` 保持较低索引，将较高索引减一；lambda 下提升 cutoff。

`unused_eq` 证明该检查在成功读取上恰好表示未选择被删除的栈位置。
它按实际 first-index 查找判断，允许重复 binder ID，不要求 Nodup。
读取较早的同名帧不会被禁止。它不是所有偶然结果相等情形的必要条件：
删除 `[1,1]` 的首帧可仍读出索引 0；删除唯一被读取帧 `[1]` 则读取失败。
检查本身不保证读取成功，旧成功读取是独立前提。

`retained_delete` 将删除接到实际物理 β 的保留接线：仍需良构网、活动
LAM×APP、旧读取的 `ReadSafe` 支撑，以及存活入口。另一条
`substitute_cut_leaf` 接口以选中删除帧的 first-index 查找确定 owner，
再通过真实 binder 路径、旧实参读取和 #11 的显式 freshness 条件，
推出局部环境下被提升的实参读取；它不以目标读取为假设。

`Examples.compiled_branches` 复用全 APP 编译的两个固定嵌套 β 例子，
接到真实 RefFire `(3,2)`、`(5,4)`：分别证明旧完整环境 `[z,x,y]` 中
外变量 `y: 2 → 1`，以及两条非直连 x 叶子的替换。
实参分别为 y 与 `λq.q y`，后者插入 z 下读作 `λ.(0 2)`。
例子仅分别组合这些叶子与执行轨迹，没有给出新的任意 body/root 定理。

本补丁不闭合任意 body 的替换、编译可达性或共享不变量；物理支撑、
路径和 freshness 仍是通用接线接口的局部前提。
不扩大 `NativeCheckpointCoverage.covered`，不闭合参考义务②。

## Lean 4.24.0 复跑

```sh
python3 scripts/verify.py modules S8S10.NativeBetaBinderDelete S8S10.NativeBetaBinderDeleteExamples
python3 scripts/verify.py audit
```

无 Elan 时均加 `--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`。
默认清单保留原 29 项，仅增加 `read_delete_checked`、`retained_delete` 和
`Examples.compiled_branches` 三项。目标构建和清单审计不代表全库通过。

以下在同一工具链的 `lake` 下对默认清单强制检查传递公理白名单：

```sh
python3 - <<'PY'
import json
from pathlib import Path
entries = json.loads(Path('scripts/axioms.json').read_text())
lines = ['import Lean'] + ['import ' + m for m in sorted({e['module'] for e in entries})]
for e in entries:
    lines += ['run_cmd do', '  for a in (← Lean.collectAxioms ``' + e['declaration'] + ') do',
              '    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do',
              '      throwError "unexpected axiom: {a}"']
Path('.lake/BinderDeleteWhitelist.lean').write_text('\n'.join(lines) + '\n')
PY
lake env lean -DwarningAsError=true .lake/BinderDeleteWhitelist.lean
```
